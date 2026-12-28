// Lean compiler output
// Module: Lean.Util.Profiler
// Imports: public import Lean.Util.Trace import Init.Data.Range.Polymorphic.Iterators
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
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t lean_uint64_dec_lt(uint64_t, uint64_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Json_getObjValD(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Json_getInt_x3f(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_Lean_Json_getNat_x3f(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
lean_object* l_Lean_Float_toJson(double);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Json_mkObj(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_float_beq(double, double);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_JsonNumber_fromNat(lean_object*);
lean_object* l_Float_add___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Float_fromJson_x3f(lean_object*);
lean_object* l_Lean_Json_getStr_x3f(lean_object*);
lean_object* l_Lean_Float_toJson___boxed(lean_object*);
lean_object* l_Lean_Name_fromJson_x3f(lean_object*);
lean_object* l_Lean_JsonNumber_fromInt(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
uint8_t lean_float_decLt(double, double);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint64_t lean_string_hash(lean_object*);
double lean_float_mul(double, double);
lean_object* l_Lean_Json_getBool_x3f(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l_Float_ofScientific___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_trace_profiler_output_pp;
double lean_float_sub(double, double);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_format(lean_object*, lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
lean_object* lean_uint64_to_nat(uint64_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
double lean_uint64_to_float(uint64_t);
double lean_float_add(double, double);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
double lean_float_of_nat(lean_object*);
lean_object* lean_io_mono_nanos_now();
double lean_float_div(double, double);
static lean_once_cell_t l_Lean_Firefox_instInhabitedMilliseconds_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_Firefox_instInhabitedMilliseconds_default___closed__0;
LEAN_EXPORT double l_Lean_Firefox_instInhabitedMilliseconds_default;
LEAN_EXPORT double l_Lean_Firefox_instInhabitedMilliseconds;
LEAN_EXPORT double l_Lean_Firefox_instCoeFloatMilliseconds___lam__0(double);
LEAN_EXPORT lean_object* l_Lean_Firefox_instCoeFloatMilliseconds___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Firefox_instCoeFloatMilliseconds___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instCoeFloatMilliseconds___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instCoeFloatMilliseconds___closed__0 = (const lean_object*)&l_Lean_Firefox_instCoeFloatMilliseconds___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instCoeFloatMilliseconds = (const lean_object*)&l_Lean_Firefox_instCoeFloatMilliseconds___closed__0_value;
static const lean_closure_object l_Lean_Firefox_instOfScientificMilliseconds___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Float_ofScientific___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instOfScientificMilliseconds___closed__0 = (const lean_object*)&l_Lean_Firefox_instOfScientificMilliseconds___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instOfScientificMilliseconds = (const lean_object*)&l_Lean_Firefox_instOfScientificMilliseconds___closed__0_value;
static const lean_closure_object l_Lean_Firefox_instToJsonMilliseconds___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Float_toJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instToJsonMilliseconds___closed__0 = (const lean_object*)&l_Lean_Firefox_instToJsonMilliseconds___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instToJsonMilliseconds = (const lean_object*)&l_Lean_Firefox_instToJsonMilliseconds___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonMilliseconds___lam__0(lean_object*);
static const lean_closure_object l_Lean_Firefox_instFromJsonMilliseconds___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instFromJsonMilliseconds___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instFromJsonMilliseconds___closed__0 = (const lean_object*)&l_Lean_Firefox_instFromJsonMilliseconds___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instFromJsonMilliseconds = (const lean_object*)&l_Lean_Firefox_instFromJsonMilliseconds___closed__0_value;
static const lean_closure_object l_Lean_Firefox_instAddMilliseconds___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Float_add___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instAddMilliseconds___closed__0 = (const lean_object*)&l_Lean_Firefox_instAddMilliseconds___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instAddMilliseconds = (const lean_object*)&l_Lean_Firefox_instAddMilliseconds___closed__0_value;
LEAN_EXPORT double l_Lean_Firefox_instCoeFloatMicroseconds___lam__0(double);
LEAN_EXPORT lean_object* l_Lean_Firefox_instCoeFloatMicroseconds___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Firefox_instCoeFloatMicroseconds___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instCoeFloatMicroseconds___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instCoeFloatMicroseconds___closed__0 = (const lean_object*)&l_Lean_Firefox_instCoeFloatMicroseconds___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instCoeFloatMicroseconds = (const lean_object*)&l_Lean_Firefox_instCoeFloatMicroseconds___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instOfScientificMicroseconds = (const lean_object*)&l_Lean_Firefox_instOfScientificMilliseconds___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instToJsonMicroseconds = (const lean_object*)&l_Lean_Firefox_instToJsonMilliseconds___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instFromJsonMicroseconds = (const lean_object*)&l_Lean_Firefox_instFromJsonMilliseconds___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected JSON array, got '"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0_value;
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "name"};
static const lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0 = (const lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0_value;
static const lean_string_object l_Lean_Firefox_instFromJsonCategory_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson___closed__1 = (const lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__1_value;
static const lean_string_object l_Lean_Firefox_instFromJsonCategory_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Firefox"};
static const lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson___closed__2 = (const lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__2_value;
static const lean_string_object l_Lean_Firefox_instFromJsonCategory_fromJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Category"};
static const lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson___closed__3 = (const lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__3_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonCategory_fromJson___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Firefox_instFromJsonCategory_fromJson___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__4_value_aux_0),((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(1, 221, 142, 98, 103, 73, 209, 133)}};
static const lean_ctor_object l_Lean_Firefox_instFromJsonCategory_fromJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__4_value_aux_1),((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__3_value),LEAN_SCALAR_PTR_LITERAL(218, 120, 30, 24, 139, 24, 153, 254)}};
static const lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson___closed__4 = (const lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__4_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonCategory_fromJson___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson___closed__5;
static const lean_string_object l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6 = (const lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7;
static const lean_ctor_object l_Lean_Firefox_instFromJsonCategory_fromJson___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(84, 246, 234, 130, 97, 205, 144, 82)}};
static const lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson___closed__8 = (const lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__8_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9;
static lean_once_cell_t l_Lean_Firefox_instFromJsonCategory_fromJson___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson___closed__10;
static const lean_string_object l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11 = (const lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonCategory_fromJson___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson___closed__12;
static const lean_string_object l_Lean_Firefox_instFromJsonCategory_fromJson___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "color"};
static const lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson___closed__13 = (const lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__13_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonCategory_fromJson___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__13_value),LEAN_SCALAR_PTR_LITERAL(203, 195, 165, 168, 25, 61, 235, 188)}};
static const lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson___closed__14 = (const lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__14_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonCategory_fromJson___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson___closed__15;
static lean_once_cell_t l_Lean_Firefox_instFromJsonCategory_fromJson___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson___closed__16;
static lean_once_cell_t l_Lean_Firefox_instFromJsonCategory_fromJson___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson___closed__17;
static const lean_string_object l_Lean_Firefox_instFromJsonCategory_fromJson___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "subcategories"};
static const lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson___closed__18 = (const lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__18_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonCategory_fromJson___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__18_value),LEAN_SCALAR_PTR_LITERAL(185, 42, 176, 165, 28, 119, 142, 51)}};
static const lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson___closed__19 = (const lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__19_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonCategory_fromJson___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson___closed__20;
static lean_once_cell_t l_Lean_Firefox_instFromJsonCategory_fromJson___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson___closed__21;
static lean_once_cell_t l_Lean_Firefox_instFromJsonCategory_fromJson___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson___closed__22;
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson(lean_object*);
static const lean_closure_object l_Lean_Firefox_instFromJsonCategory___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instFromJsonCategory_fromJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instFromJsonCategory___closed__0 = (const lean_object*)&l_Lean_Firefox_instFromJsonCategory___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instFromJsonCategory = (const lean_object*)&l_Lean_Firefox_instFromJsonCategory___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonCategory_toJson_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonCategory_toJson_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonCategory_toJson_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(lean_object*, lean_object*);
static const lean_array_object l_Lean_Firefox_instToJsonCategory_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Firefox_instToJsonCategory_toJson___closed__0 = (const lean_object*)&l_Lean_Firefox_instToJsonCategory_toJson___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonCategory_toJson(lean_object*);
static const lean_closure_object l_Lean_Firefox_instToJsonCategory___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instToJsonCategory_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instToJsonCategory___closed__0 = (const lean_object*)&l_Lean_Firefox_instToJsonCategory___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instToJsonCategory = (const lean_object*)&l_Lean_Firefox_instToJsonCategory___closed__0_value;
static const lean_string_object l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "time"};
static const lean_object* l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__0 = (const lean_object*)&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__0_value;
static const lean_string_object l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "SampleUnits"};
static const lean_object* l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__1 = (const lean_object*)&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__1_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__2_value_aux_0),((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(1, 221, 142, 98, 103, 73, 209, 133)}};
static const lean_ctor_object l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__2_value_aux_1),((lean_object*)&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(97, 0, 104, 60, 59, 103, 69, 138)}};
static const lean_object* l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__2 = (const lean_object*)&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__2_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__3;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4;
static const lean_ctor_object l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 112, 168, 204, 144, 87, 251, 76)}};
static const lean_object* l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__5 = (const lean_object*)&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__5_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__6;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__7;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__8;
static const lean_string_object l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "eventDelay"};
static const lean_object* l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__9 = (const lean_object*)&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__9_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__9_value),LEAN_SCALAR_PTR_LITERAL(54, 151, 14, 109, 104, 160, 110, 2)}};
static const lean_object* l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__10 = (const lean_object*)&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__10_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__11;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__12;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__13;
static const lean_string_object l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "threadCPUDelta"};
static const lean_object* l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__14 = (const lean_object*)&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__14_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__14_value),LEAN_SCALAR_PTR_LITERAL(51, 96, 195, 43, 254, 127, 7, 124)}};
static const lean_object* l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__15 = (const lean_object*)&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__15_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__16;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__17;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__18;
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonSampleUnits_fromJson(lean_object*);
static const lean_closure_object l_Lean_Firefox_instFromJsonSampleUnits___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instFromJsonSampleUnits_fromJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instFromJsonSampleUnits___closed__0 = (const lean_object*)&l_Lean_Firefox_instFromJsonSampleUnits___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instFromJsonSampleUnits = (const lean_object*)&l_Lean_Firefox_instFromJsonSampleUnits___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonSampleUnits_toJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonSampleUnits_toJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Firefox_instToJsonSampleUnits___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instToJsonSampleUnits_toJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instToJsonSampleUnits___closed__0 = (const lean_object*)&l_Lean_Firefox_instToJsonSampleUnits___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instToJsonSampleUnits = (const lean_object*)&l_Lean_Firefox_instToJsonSampleUnits___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1_spec__1_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3_spec__4_spec__7(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "interval"};
static const lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__0 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__0_value;
static const lean_string_object l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "ProfileMeta"};
static const lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__1 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__1_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__2_value_aux_0),((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(1, 221, 142, 98, 103, 73, 209, 133)}};
static const lean_ctor_object l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__2_value_aux_1),((lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(148, 18, 28, 145, 40, 39, 105, 36)}};
static const lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__2 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__2_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__3;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4;
static const lean_ctor_object l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(21, 2, 108, 181, 46, 130, 183, 240)}};
static const lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__5 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__5_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__6;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__7;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__8;
static const lean_string_object l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "startTime"};
static const lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__9 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__9_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__9_value),LEAN_SCALAR_PTR_LITERAL(130, 175, 170, 8, 182, 39, 106, 12)}};
static const lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__10 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__10_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__11;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__12;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__13;
static const lean_string_object l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "categories"};
static const lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__14 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__14_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__14_value),LEAN_SCALAR_PTR_LITERAL(193, 246, 48, 243, 86, 12, 99, 82)}};
static const lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__15 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__15_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__16;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__17;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__18;
static const lean_string_object l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "processType"};
static const lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__19 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__19_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__19_value),LEAN_SCALAR_PTR_LITERAL(137, 102, 121, 51, 14, 126, 128, 169)}};
static const lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__20 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__20_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__21;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__22;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__23;
static const lean_string_object l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "product"};
static const lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__24 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__24_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__24_value),LEAN_SCALAR_PTR_LITERAL(237, 49, 235, 171, 3, 189, 139, 77)}};
static const lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__25 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__25_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__26;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__27;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__28;
static const lean_string_object l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "preprocessedProfileVersion"};
static const lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__29 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__29_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__29_value),LEAN_SCALAR_PTR_LITERAL(22, 49, 187, 208, 115, 222, 145, 76)}};
static const lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__30 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__30_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__31;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__32;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__33;
static const lean_string_object l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "markerSchema"};
static const lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__34 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__34_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__34_value),LEAN_SCALAR_PTR_LITERAL(28, 255, 227, 193, 2, 100, 254, 75)}};
static const lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__35 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__35_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__36_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__36;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__37;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__38_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__38;
static const lean_string_object l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "sampleUnits"};
static const lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__39 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__39_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__39_value),LEAN_SCALAR_PTR_LITERAL(7, 111, 95, 112, 159, 182, 115, 44)}};
static const lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__40 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__40_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__41_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__41;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__42_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__42;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__43_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__43;
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson(lean_object*);
static const lean_closure_object l_Lean_Firefox_instFromJsonProfileMeta___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instFromJsonProfileMeta_fromJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instFromJsonProfileMeta___closed__0 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instFromJsonProfileMeta = (const lean_object*)&l_Lean_Firefox_instFromJsonProfileMeta___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonProfileMeta_toJson(lean_object*);
static const lean_closure_object l_Lean_Firefox_instToJsonProfileMeta___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instToJsonProfileMeta_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instToJsonProfileMeta___closed__0 = (const lean_object*)&l_Lean_Firefox_instToJsonProfileMeta___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instToJsonProfileMeta = (const lean_object*)&l_Lean_Firefox_instToJsonProfileMeta___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0_spec__0_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__4___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__4___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__4(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "frame"};
static const lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__0 = (const lean_object*)&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__0_value;
static const lean_string_object l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "StackTable"};
static const lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__1 = (const lean_object*)&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__1_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__2_value_aux_0),((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(1, 221, 142, 98, 103, 73, 209, 133)}};
static const lean_ctor_object l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__2_value_aux_1),((lean_object*)&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(158, 161, 145, 27, 82, 18, 188, 76)}};
static const lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__2 = (const lean_object*)&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__2_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__3;
static lean_once_cell_t l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4;
static const lean_ctor_object l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(106, 118, 70, 30, 4, 236, 86, 167)}};
static const lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__5 = (const lean_object*)&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__5_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__6;
static lean_once_cell_t l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__7;
static lean_once_cell_t l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__8;
static const lean_string_object l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "category"};
static const lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__9 = (const lean_object*)&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__9_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__9_value),LEAN_SCALAR_PTR_LITERAL(76, 206, 219, 5, 172, 192, 191, 198)}};
static const lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__10 = (const lean_object*)&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__10_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__11;
static lean_once_cell_t l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__12;
static lean_once_cell_t l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__13;
static const lean_string_object l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "subcategory"};
static const lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__14 = (const lean_object*)&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__14_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__14_value),LEAN_SCALAR_PTR_LITERAL(19, 41, 37, 173, 49, 225, 74, 139)}};
static const lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__15 = (const lean_object*)&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__15_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__16;
static lean_once_cell_t l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__17;
static lean_once_cell_t l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__18;
static const lean_string_object l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "prefix"};
static const lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__19 = (const lean_object*)&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__19_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__19_value),LEAN_SCALAR_PTR_LITERAL(230, 205, 224, 142, 140, 162, 83, 182)}};
static const lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__20 = (const lean_object*)&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__20_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__21;
static lean_once_cell_t l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__22;
static lean_once_cell_t l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__23;
static const lean_string_object l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "length"};
static const lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24 = (const lean_object*)&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24_value),LEAN_SCALAR_PTR_LITERAL(69, 96, 6, 102, 8, 206, 152, 82)}};
static const lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__25 = (const lean_object*)&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__25_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26;
static lean_once_cell_t l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__27;
static lean_once_cell_t l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__28;
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson(lean_object*);
static const lean_closure_object l_Lean_Firefox_instFromJsonStackTable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instFromJsonStackTable_fromJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instFromJsonStackTable___closed__0 = (const lean_object*)&l_Lean_Firefox_instFromJsonStackTable___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instFromJsonStackTable = (const lean_object*)&l_Lean_Firefox_instFromJsonStackTable___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1_spec__2(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonStackTable_toJson(lean_object*);
static const lean_closure_object l_Lean_Firefox_instToJsonStackTable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instToJsonStackTable_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instToJsonStackTable___closed__0 = (const lean_object*)&l_Lean_Firefox_instToJsonStackTable___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instToJsonStackTable = (const lean_object*)&l_Lean_Firefox_instToJsonStackTable___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0_spec__0_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1_spec__2_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "stack"};
static const lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__0 = (const lean_object*)&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__0_value;
static const lean_string_object l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "SamplesTable"};
static const lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__1 = (const lean_object*)&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__1_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__2_value_aux_0),((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(1, 221, 142, 98, 103, 73, 209, 133)}};
static const lean_ctor_object l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__2_value_aux_1),((lean_object*)&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(215, 187, 138, 176, 228, 207, 154, 117)}};
static const lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__2 = (const lean_object*)&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__2_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__3;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4;
static const lean_ctor_object l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(208, 89, 157, 61, 238, 50, 135, 16)}};
static const lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__5 = (const lean_object*)&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__5_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__6;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__7;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__8;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__9;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__10;
static const lean_string_object l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "weight"};
static const lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__11 = (const lean_object*)&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__11_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__11_value),LEAN_SCALAR_PTR_LITERAL(10, 75, 125, 35, 37, 138, 19, 132)}};
static const lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__12 = (const lean_object*)&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__12_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__13;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__14;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__15;
static const lean_string_object l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "weightType"};
static const lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__16 = (const lean_object*)&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__16_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__16_value),LEAN_SCALAR_PTR_LITERAL(21, 163, 213, 144, 102, 150, 168, 101)}};
static const lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__17 = (const lean_object*)&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__17_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__18;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__19;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__20;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__21;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__22;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__23;
static lean_once_cell_t l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__24;
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson(lean_object*);
static const lean_closure_object l_Lean_Firefox_instFromJsonSamplesTable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instFromJsonSamplesTable_fromJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instFromJsonSamplesTable___closed__0 = (const lean_object*)&l_Lean_Firefox_instFromJsonSamplesTable___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instFromJsonSamplesTable = (const lean_object*)&l_Lean_Firefox_instFromJsonSamplesTable___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__1_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonSamplesTable_toJson(lean_object*);
static const lean_closure_object l_Lean_Firefox_instToJsonSamplesTable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instToJsonSamplesTable_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instToJsonSamplesTable___closed__0 = (const lean_object*)&l_Lean_Firefox_instToJsonSamplesTable___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instToJsonSamplesTable = (const lean_object*)&l_Lean_Firefox_instToJsonSamplesTable___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0_spec__0_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "FuncTable"};
static const lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__0 = (const lean_object*)&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__0_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__1_value_aux_0),((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(1, 221, 142, 98, 103, 73, 209, 133)}};
static const lean_ctor_object l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__1_value_aux_1),((lean_object*)&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 233, 34, 52, 182, 124, 102, 23)}};
static const lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__1 = (const lean_object*)&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__1_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__2;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__4;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__5;
static const lean_string_object l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "isJS"};
static const lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__6 = (const lean_object*)&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__6_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__6_value),LEAN_SCALAR_PTR_LITERAL(130, 83, 250, 199, 244, 244, 102, 159)}};
static const lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__7 = (const lean_object*)&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__7_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__8;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__9;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__10;
static const lean_string_object l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "relevantForJS"};
static const lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__11 = (const lean_object*)&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__11_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__11_value),LEAN_SCALAR_PTR_LITERAL(64, 11, 154, 43, 140, 238, 177, 24)}};
static const lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__12 = (const lean_object*)&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__12_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__13;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__14;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__15;
static const lean_string_object l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "resource"};
static const lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__16 = (const lean_object*)&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__16_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__16_value),LEAN_SCALAR_PTR_LITERAL(162, 161, 163, 104, 166, 98, 163, 194)}};
static const lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__17 = (const lean_object*)&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__17_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__18;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__19;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__20;
static const lean_string_object l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "fileName"};
static const lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__21 = (const lean_object*)&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__21_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__21_value),LEAN_SCALAR_PTR_LITERAL(67, 201, 140, 230, 1, 55, 95, 217)}};
static const lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__22 = (const lean_object*)&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__22_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__23;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__24;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__25;
static const lean_string_object l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "lineNumber"};
static const lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__26 = (const lean_object*)&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__26_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__26_value),LEAN_SCALAR_PTR_LITERAL(183, 13, 154, 50, 174, 163, 169, 40)}};
static const lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__27 = (const lean_object*)&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__27_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__28;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__29;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__30;
static const lean_string_object l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "columnNumber"};
static const lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__31 = (const lean_object*)&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__31_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__31_value),LEAN_SCALAR_PTR_LITERAL(120, 32, 111, 252, 150, 51, 74, 187)}};
static const lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__32 = (const lean_object*)&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__32_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__33;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__34;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__35;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__36_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__36;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__37;
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson(lean_object*);
static const lean_closure_object l_Lean_Firefox_instFromJsonFuncTable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instFromJsonFuncTable_fromJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instFromJsonFuncTable___closed__0 = (const lean_object*)&l_Lean_Firefox_instFromJsonFuncTable___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instFromJsonFuncTable = (const lean_object*)&l_Lean_Firefox_instFromJsonFuncTable___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFuncTable_toJson_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFuncTable_toJson_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonFuncTable_toJson_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonFuncTable_toJson(lean_object*);
static const lean_closure_object l_Lean_Firefox_instToJsonFuncTable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instToJsonFuncTable_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instToJsonFuncTable___closed__0 = (const lean_object*)&l_Lean_Firefox_instToJsonFuncTable___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instToJsonFuncTable = (const lean_object*)&l_Lean_Firefox_instToJsonFuncTable___closed__0_value;
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__1___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "address"};
static const lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__0 = (const lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__0_value;
static const lean_string_object l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "FrameTable"};
static const lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__1 = (const lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__1_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__2_value_aux_0),((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(1, 221, 142, 98, 103, 73, 209, 133)}};
static const lean_ctor_object l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__2_value_aux_1),((lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(65, 156, 69, 76, 30, 113, 79, 38)}};
static const lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__2 = (const lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__2_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__3;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4;
static const lean_ctor_object l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(99, 127, 29, 74, 107, 134, 8, 23)}};
static const lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__5 = (const lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__5_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__6;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__7;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__8;
static const lean_string_object l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "inlineDepth"};
static const lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__9 = (const lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__9_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__9_value),LEAN_SCALAR_PTR_LITERAL(185, 130, 4, 176, 140, 3, 27, 251)}};
static const lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__10 = (const lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__10_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__11;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__12;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__13;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__14;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__15;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__16;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__17;
static const lean_string_object l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "func"};
static const lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__18 = (const lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__18_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__18_value),LEAN_SCALAR_PTR_LITERAL(126, 207, 36, 56, 147, 187, 96, 81)}};
static const lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__19 = (const lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__19_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__20;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__21;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__22;
static const lean_string_object l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "nativeSymbol"};
static const lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__23 = (const lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__23_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__23_value),LEAN_SCALAR_PTR_LITERAL(84, 184, 220, 224, 193, 85, 192, 101)}};
static const lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__24 = (const lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__24_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__25;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__26;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__27;
static const lean_string_object l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "innerWindowID"};
static const lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__28 = (const lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__28_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__28_value),LEAN_SCALAR_PTR_LITERAL(97, 40, 5, 206, 248, 148, 179, 42)}};
static const lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__29 = (const lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__29_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__30;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__31;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__32;
static const lean_string_object l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "implementation"};
static const lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__33 = (const lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__33_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__33_value),LEAN_SCALAR_PTR_LITERAL(186, 135, 102, 9, 143, 52, 86, 15)}};
static const lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__34 = (const lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__34_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__35;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__36_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__36;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__37;
static const lean_string_object l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "line"};
static const lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__38 = (const lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__38_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__38_value),LEAN_SCALAR_PTR_LITERAL(45, 20, 170, 234, 25, 144, 248, 101)}};
static const lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__39 = (const lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__39_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__40_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__40;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__41_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__41;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__42_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__42;
static const lean_string_object l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "column"};
static const lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__43 = (const lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__43_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__43_value),LEAN_SCALAR_PTR_LITERAL(177, 41, 36, 97, 84, 61, 112, 119)}};
static const lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__44 = (const lean_object*)&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__44_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__45_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__45;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__46_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__46;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__47_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__47;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__48_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__48;
static lean_once_cell_t l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__49_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__49;
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson(lean_object*);
static const lean_closure_object l_Lean_Firefox_instFromJsonFrameTable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instFromJsonFrameTable_fromJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instFromJsonFrameTable___closed__0 = (const lean_object*)&l_Lean_Firefox_instFromJsonFrameTable___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instFromJsonFrameTable = (const lean_object*)&l_Lean_Firefox_instFromJsonFrameTable___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonFrameTable_toJson(lean_object*);
static const lean_closure_object l_Lean_Firefox_instToJsonFrameTable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instToJsonFrameTable_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instToJsonFrameTable___closed__0 = (const lean_object*)&l_Lean_Firefox_instToJsonFrameTable___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instToJsonFrameTable = (const lean_object*)&l_Lean_Firefox_instToJsonFrameTable___closed__0_value;
static const lean_array_object l_Lean_Firefox_instInhabitedFrameTable_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Firefox_instInhabitedFrameTable_default___closed__0 = (const lean_object*)&l_Lean_Firefox_instInhabitedFrameTable_default___closed__0_value;
static const lean_ctor_object l_Lean_Firefox_instInhabitedFrameTable_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*11 + 0, .m_other = 11, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Firefox_instInhabitedFrameTable_default___closed__0_value),((lean_object*)&l_Lean_Firefox_instInhabitedFrameTable_default___closed__0_value),((lean_object*)&l_Lean_Firefox_instInhabitedFrameTable_default___closed__0_value),((lean_object*)&l_Lean_Firefox_instInhabitedFrameTable_default___closed__0_value),((lean_object*)&l_Lean_Firefox_instInhabitedFrameTable_default___closed__0_value),((lean_object*)&l_Lean_Firefox_instInhabitedFrameTable_default___closed__0_value),((lean_object*)&l_Lean_Firefox_instInhabitedFrameTable_default___closed__0_value),((lean_object*)&l_Lean_Firefox_instInhabitedFrameTable_default___closed__0_value),((lean_object*)&l_Lean_Firefox_instInhabitedFrameTable_default___closed__0_value),((lean_object*)&l_Lean_Firefox_instInhabitedFrameTable_default___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Firefox_instInhabitedFrameTable_default___closed__1 = (const lean_object*)&l_Lean_Firefox_instInhabitedFrameTable_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instInhabitedFrameTable_default = (const lean_object*)&l_Lean_Firefox_instInhabitedFrameTable_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instInhabitedFrameTable = (const lean_object*)&l_Lean_Firefox_instInhabitedFrameTable_default___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Firefox_FrameTable_push(lean_object*, lean_object*);
static const lean_string_object l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "data"};
static const lean_object* l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__0 = (const lean_object*)&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__0_value;
static const lean_string_object l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "RawMarkerTable"};
static const lean_object* l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__1 = (const lean_object*)&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__1_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__2_value_aux_0),((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(1, 221, 142, 98, 103, 73, 209, 133)}};
static const lean_ctor_object l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__2_value_aux_1),((lean_object*)&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(217, 129, 183, 157, 11, 43, 22, 62)}};
static const lean_object* l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__2 = (const lean_object*)&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__2_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__3;
static lean_once_cell_t l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4;
static const lean_ctor_object l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(157, 185, 242, 82, 251, 25, 14, 198)}};
static const lean_object* l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__5 = (const lean_object*)&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__5_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__6;
static lean_once_cell_t l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__7;
static lean_once_cell_t l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__8;
static lean_once_cell_t l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__9;
static lean_once_cell_t l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__10;
static lean_once_cell_t l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__11;
static lean_once_cell_t l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__12;
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson(lean_object*);
static const lean_closure_object l_Lean_Firefox_instFromJsonRawMarkerTable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instFromJsonRawMarkerTable___closed__0 = (const lean_object*)&l_Lean_Firefox_instFromJsonRawMarkerTable___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instFromJsonRawMarkerTable = (const lean_object*)&l_Lean_Firefox_instFromJsonRawMarkerTable___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonRawMarkerTable_toJson(lean_object*);
static const lean_closure_object l_Lean_Firefox_instToJsonRawMarkerTable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instToJsonRawMarkerTable_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instToJsonRawMarkerTable___closed__0 = (const lean_object*)&l_Lean_Firefox_instToJsonRawMarkerTable___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instToJsonRawMarkerTable = (const lean_object*)&l_Lean_Firefox_instToJsonRawMarkerTable___closed__0_value;
static const lean_string_object l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "type"};
static const lean_object* l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__0 = (const lean_object*)&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__0_value;
static const lean_string_object l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "ResourceTable"};
static const lean_object* l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__1 = (const lean_object*)&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__1_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__2_value_aux_0),((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(1, 221, 142, 98, 103, 73, 209, 133)}};
static const lean_ctor_object l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__2_value_aux_1),((lean_object*)&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(247, 23, 36, 141, 162, 189, 23, 177)}};
static const lean_object* l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__2 = (const lean_object*)&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__2_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__3;
static lean_once_cell_t l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__4;
static const lean_ctor_object l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(112, 109, 54, 158, 248, 169, 165, 159)}};
static const lean_object* l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__5 = (const lean_object*)&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__5_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__6;
static lean_once_cell_t l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__7;
static lean_once_cell_t l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__8;
static lean_once_cell_t l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__9;
static lean_once_cell_t l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__10;
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonResourceTable_fromJson(lean_object*);
static const lean_closure_object l_Lean_Firefox_instFromJsonResourceTable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instFromJsonResourceTable_fromJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instFromJsonResourceTable___closed__0 = (const lean_object*)&l_Lean_Firefox_instFromJsonResourceTable___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instFromJsonResourceTable = (const lean_object*)&l_Lean_Firefox_instFromJsonResourceTable___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonResourceTable_toJson(lean_object*);
static const lean_closure_object l_Lean_Firefox_instToJsonResourceTable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instToJsonResourceTable_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instToJsonResourceTable___closed__0 = (const lean_object*)&l_Lean_Firefox_instToJsonResourceTable___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instToJsonResourceTable = (const lean_object*)&l_Lean_Firefox_instToJsonResourceTable___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__6___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Firefox_instFromJsonThread_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Thread"};
static const lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__0 = (const lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__0_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonThread_fromJson___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Firefox_instFromJsonThread_fromJson___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__1_value_aux_0),((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(1, 221, 142, 98, 103, 73, 209, 133)}};
static const lean_ctor_object l_Lean_Firefox_instFromJsonThread_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__1_value_aux_1),((lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 102, 6, 129, 193, 205, 127, 161)}};
static const lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__1 = (const lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__1_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__2;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__3;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__4;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__5;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__6;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__7;
static const lean_string_object l_Lean_Firefox_instFromJsonThread_fromJson___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "isMainThread"};
static const lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__8 = (const lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__8_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonThread_fromJson___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__8_value),LEAN_SCALAR_PTR_LITERAL(111, 97, 248, 33, 147, 201, 64, 71)}};
static const lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__9 = (const lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__9_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__10;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__11;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__12;
static const lean_string_object l_Lean_Firefox_instFromJsonThread_fromJson___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "samples"};
static const lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__13 = (const lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__13_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonThread_fromJson___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__13_value),LEAN_SCALAR_PTR_LITERAL(126, 40, 150, 76, 5, 209, 190, 90)}};
static const lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__14 = (const lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__14_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__15;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__16;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__17;
static const lean_string_object l_Lean_Firefox_instFromJsonThread_fromJson___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "markers"};
static const lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__18 = (const lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__18_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonThread_fromJson___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__18_value),LEAN_SCALAR_PTR_LITERAL(131, 132, 127, 199, 77, 56, 4, 153)}};
static const lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__19 = (const lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__19_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__20;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__21;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__22;
static const lean_string_object l_Lean_Firefox_instFromJsonThread_fromJson___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "stackTable"};
static const lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__23 = (const lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__23_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonThread_fromJson___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__23_value),LEAN_SCALAR_PTR_LITERAL(43, 131, 212, 86, 108, 53, 35, 9)}};
static const lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__24 = (const lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__24_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__25;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__26;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__27;
static const lean_string_object l_Lean_Firefox_instFromJsonThread_fromJson___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "frameTable"};
static const lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__28 = (const lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__28_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonThread_fromJson___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__28_value),LEAN_SCALAR_PTR_LITERAL(220, 91, 176, 170, 52, 10, 14, 104)}};
static const lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__29 = (const lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__29_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__30;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__31;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__32;
static const lean_string_object l_Lean_Firefox_instFromJsonThread_fromJson___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "resourceTable"};
static const lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__33 = (const lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__33_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonThread_fromJson___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__33_value),LEAN_SCALAR_PTR_LITERAL(254, 105, 116, 50, 84, 52, 124, 155)}};
static const lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__34 = (const lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__34_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__35;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__36_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__36;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__37;
static const lean_string_object l_Lean_Firefox_instFromJsonThread_fromJson___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "nativeSymbols"};
static const lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__38 = (const lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__38_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonThread_fromJson___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__38_value),LEAN_SCALAR_PTR_LITERAL(136, 149, 38, 186, 185, 69, 38, 51)}};
static const lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__39 = (const lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__39_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__40_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__40;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__41_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__41;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__42_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__42;
static const lean_string_object l_Lean_Firefox_instFromJsonThread_fromJson___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "stringArray"};
static const lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__43 = (const lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__43_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonThread_fromJson___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__43_value),LEAN_SCALAR_PTR_LITERAL(148, 127, 137, 97, 195, 143, 28, 68)}};
static const lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__44 = (const lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__44_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__45_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__45;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__46_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__46;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__47_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__47;
static const lean_string_object l_Lean_Firefox_instFromJsonThread_fromJson___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "funcTable"};
static const lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__48 = (const lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__48_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonThread_fromJson___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__48_value),LEAN_SCALAR_PTR_LITERAL(140, 176, 103, 103, 70, 114, 135, 204)}};
static const lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__49 = (const lean_object*)&l_Lean_Firefox_instFromJsonThread_fromJson___closed__49_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__50_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__50;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__51_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__51;
static lean_once_cell_t l_Lean_Firefox_instFromJsonThread_fromJson___closed__52_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___closed__52;
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonThread_fromJson(lean_object*);
static const lean_closure_object l_Lean_Firefox_instFromJsonThread___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instFromJsonThread_fromJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instFromJsonThread___closed__0 = (const lean_object*)&l_Lean_Firefox_instFromJsonThread___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instFromJsonThread = (const lean_object*)&l_Lean_Firefox_instFromJsonThread___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonThread_toJson(lean_object*);
static const lean_closure_object l_Lean_Firefox_instToJsonThread___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instToJsonThread_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instToJsonThread___closed__0 = (const lean_object*)&l_Lean_Firefox_instToJsonThread___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instToJsonThread = (const lean_object*)&l_Lean_Firefox_instToJsonThread___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1_spec__1_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Firefox_instFromJsonProfile_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "meta"};
static const lean_object* l_Lean_Firefox_instFromJsonProfile_fromJson___closed__0 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__0_value;
static const lean_string_object l_Lean_Firefox_instFromJsonProfile_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Profile"};
static const lean_object* l_Lean_Firefox_instFromJsonProfile_fromJson___closed__1 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__1_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonProfile_fromJson___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Firefox_instFromJsonProfile_fromJson___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__2_value_aux_0),((lean_object*)&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(1, 221, 142, 98, 103, 73, 209, 133)}};
static const lean_ctor_object l_Lean_Firefox_instFromJsonProfile_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__2_value_aux_1),((lean_object*)&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(154, 231, 246, 101, 43, 72, 102, 2)}};
static const lean_object* l_Lean_Firefox_instFromJsonProfile_fromJson___closed__2 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__2_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfile_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfile_fromJson___closed__3;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4;
static const lean_ctor_object l_Lean_Firefox_instFromJsonProfile_fromJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 159, 21, 79, 192, 127, 97, 20)}};
static const lean_object* l_Lean_Firefox_instFromJsonProfile_fromJson___closed__5 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__5_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfile_fromJson___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfile_fromJson___closed__6;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfile_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfile_fromJson___closed__7;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfile_fromJson___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfile_fromJson___closed__8;
static const lean_string_object l_Lean_Firefox_instFromJsonProfile_fromJson___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "libs"};
static const lean_object* l_Lean_Firefox_instFromJsonProfile_fromJson___closed__9 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__9_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonProfile_fromJson___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__9_value),LEAN_SCALAR_PTR_LITERAL(49, 117, 173, 12, 162, 111, 95, 96)}};
static const lean_object* l_Lean_Firefox_instFromJsonProfile_fromJson___closed__10 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__10_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfile_fromJson___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfile_fromJson___closed__11;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfile_fromJson___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfile_fromJson___closed__12;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfile_fromJson___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfile_fromJson___closed__13;
static const lean_string_object l_Lean_Firefox_instFromJsonProfile_fromJson___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "threads"};
static const lean_object* l_Lean_Firefox_instFromJsonProfile_fromJson___closed__14 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__14_value;
static const lean_ctor_object l_Lean_Firefox_instFromJsonProfile_fromJson___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__14_value),LEAN_SCALAR_PTR_LITERAL(201, 78, 72, 66, 196, 97, 111, 153)}};
static const lean_object* l_Lean_Firefox_instFromJsonProfile_fromJson___closed__15 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__15_value;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfile_fromJson___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfile_fromJson___closed__16;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfile_fromJson___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfile_fromJson___closed__17;
static lean_once_cell_t l_Lean_Firefox_instFromJsonProfile_fromJson___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_instFromJsonProfile_fromJson___closed__18;
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonProfile_fromJson(lean_object*);
static const lean_closure_object l_Lean_Firefox_instFromJsonProfile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instFromJsonProfile_fromJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instFromJsonProfile___closed__0 = (const lean_object*)&l_Lean_Firefox_instFromJsonProfile___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instFromJsonProfile = (const lean_object*)&l_Lean_Firefox_instFromJsonProfile___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfile_toJson_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfile_toJson_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfile_toJson_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonProfile_toJson(lean_object*);
static const lean_closure_object l_Lean_Firefox_instToJsonProfile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instToJsonProfile_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instToJsonProfile___closed__0 = (const lean_object*)&l_Lean_Firefox_instToJsonProfile___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instToJsonProfile = (const lean_object*)&l_Lean_Firefox_instToJsonProfile___closed__0_value;
static const lean_string_object l_Lean_Firefox_categories___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Other"};
static const lean_object* l_Lean_Firefox_categories___closed__0 = (const lean_object*)&l_Lean_Firefox_categories___closed__0_value;
static const lean_ctor_object l_Lean_Firefox_categories___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_categories___closed__0_value),LEAN_SCALAR_PTR_LITERAL(118, 176, 148, 210, 57, 145, 59, 135)}};
static const lean_object* l_Lean_Firefox_categories___closed__1 = (const lean_object*)&l_Lean_Firefox_categories___closed__1_value;
static const lean_string_object l_Lean_Firefox_categories___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "gray"};
static const lean_object* l_Lean_Firefox_categories___closed__2 = (const lean_object*)&l_Lean_Firefox_categories___closed__2_value;
static const lean_array_object l_Lean_Firefox_categories___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Firefox_categories___closed__3 = (const lean_object*)&l_Lean_Firefox_categories___closed__3_value;
static const lean_ctor_object l_Lean_Firefox_categories___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Firefox_categories___closed__1_value),((lean_object*)&l_Lean_Firefox_categories___closed__2_value),((lean_object*)&l_Lean_Firefox_categories___closed__3_value)}};
static const lean_object* l_Lean_Firefox_categories___closed__4 = (const lean_object*)&l_Lean_Firefox_categories___closed__4_value;
static const lean_string_object l_Lean_Firefox_categories___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_Firefox_categories___closed__5 = (const lean_object*)&l_Lean_Firefox_categories___closed__5_value;
static const lean_string_object l_Lean_Firefox_categories___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "async"};
static const lean_object* l_Lean_Firefox_categories___closed__6 = (const lean_object*)&l_Lean_Firefox_categories___closed__6_value;
static const lean_ctor_object l_Lean_Firefox_categories___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_categories___closed__5_value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_ctor_object l_Lean_Firefox_categories___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Firefox_categories___closed__7_value_aux_0),((lean_object*)&l_Lean_Firefox_categories___closed__6_value),LEAN_SCALAR_PTR_LITERAL(6, 0, 36, 68, 138, 2, 151, 20)}};
static const lean_object* l_Lean_Firefox_categories___closed__7 = (const lean_object*)&l_Lean_Firefox_categories___closed__7_value;
static const lean_ctor_object l_Lean_Firefox_categories___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Firefox_categories___closed__7_value),((lean_object*)&l_Lean_Firefox_categories___closed__2_value),((lean_object*)&l_Lean_Firefox_categories___closed__3_value)}};
static const lean_object* l_Lean_Firefox_categories___closed__8 = (const lean_object*)&l_Lean_Firefox_categories___closed__8_value;
static const lean_string_object l_Lean_Firefox_categories___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "block"};
static const lean_object* l_Lean_Firefox_categories___closed__9 = (const lean_object*)&l_Lean_Firefox_categories___closed__9_value;
static const lean_ctor_object l_Lean_Firefox_categories___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_categories___closed__5_value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_ctor_object l_Lean_Firefox_categories___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Firefox_categories___closed__10_value_aux_0),((lean_object*)&l_Lean_Firefox_categories___closed__9_value),LEAN_SCALAR_PTR_LITERAL(93, 203, 205, 48, 20, 104, 179, 229)}};
static const lean_object* l_Lean_Firefox_categories___closed__10 = (const lean_object*)&l_Lean_Firefox_categories___closed__10_value;
static const lean_string_object l_Lean_Firefox_categories___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "brown"};
static const lean_object* l_Lean_Firefox_categories___closed__11 = (const lean_object*)&l_Lean_Firefox_categories___closed__11_value;
static const lean_ctor_object l_Lean_Firefox_categories___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Firefox_categories___closed__10_value),((lean_object*)&l_Lean_Firefox_categories___closed__11_value),((lean_object*)&l_Lean_Firefox_categories___closed__3_value)}};
static const lean_object* l_Lean_Firefox_categories___closed__12 = (const lean_object*)&l_Lean_Firefox_categories___closed__12_value;
static const lean_ctor_object l_Lean_Firefox_categories___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_categories___closed__5_value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_object* l_Lean_Firefox_categories___closed__13 = (const lean_object*)&l_Lean_Firefox_categories___closed__13_value;
static const lean_string_object l_Lean_Firefox_categories___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "red"};
static const lean_object* l_Lean_Firefox_categories___closed__14 = (const lean_object*)&l_Lean_Firefox_categories___closed__14_value;
static const lean_ctor_object l_Lean_Firefox_categories___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Firefox_categories___closed__13_value),((lean_object*)&l_Lean_Firefox_categories___closed__14_value),((lean_object*)&l_Lean_Firefox_categories___closed__3_value)}};
static const lean_object* l_Lean_Firefox_categories___closed__15 = (const lean_object*)&l_Lean_Firefox_categories___closed__15_value;
static const lean_string_object l_Lean_Firefox_categories___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l_Lean_Firefox_categories___closed__16 = (const lean_object*)&l_Lean_Firefox_categories___closed__16_value;
static const lean_ctor_object l_Lean_Firefox_categories___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_categories___closed__16_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_object* l_Lean_Firefox_categories___closed__17 = (const lean_object*)&l_Lean_Firefox_categories___closed__17_value;
static const lean_string_object l_Lean_Firefox_categories___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "yellow"};
static const lean_object* l_Lean_Firefox_categories___closed__18 = (const lean_object*)&l_Lean_Firefox_categories___closed__18_value;
static const lean_ctor_object l_Lean_Firefox_categories___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Firefox_categories___closed__17_value),((lean_object*)&l_Lean_Firefox_categories___closed__18_value),((lean_object*)&l_Lean_Firefox_categories___closed__3_value)}};
static const lean_object* l_Lean_Firefox_categories___closed__19 = (const lean_object*)&l_Lean_Firefox_categories___closed__19_value;
static const lean_string_object l_Lean_Firefox_categories___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Kernel"};
static const lean_object* l_Lean_Firefox_categories___closed__20 = (const lean_object*)&l_Lean_Firefox_categories___closed__20_value;
static const lean_ctor_object l_Lean_Firefox_categories___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Firefox_categories___closed__20_value),LEAN_SCALAR_PTR_LITERAL(213, 59, 86, 63, 192, 192, 9, 44)}};
static const lean_object* l_Lean_Firefox_categories___closed__21 = (const lean_object*)&l_Lean_Firefox_categories___closed__21_value;
static const lean_string_object l_Lean_Firefox_categories___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "green"};
static const lean_object* l_Lean_Firefox_categories___closed__22 = (const lean_object*)&l_Lean_Firefox_categories___closed__22_value;
static const lean_ctor_object l_Lean_Firefox_categories___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Firefox_categories___closed__21_value),((lean_object*)&l_Lean_Firefox_categories___closed__22_value),((lean_object*)&l_Lean_Firefox_categories___closed__3_value)}};
static const lean_object* l_Lean_Firefox_categories___closed__23 = (const lean_object*)&l_Lean_Firefox_categories___closed__23_value;
static const lean_array_object l_Lean_Firefox_categories___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*6, .m_other = 0, .m_tag = 246}, .m_size = 6, .m_capacity = 6, .m_data = {((lean_object*)&l_Lean_Firefox_categories___closed__4_value),((lean_object*)&l_Lean_Firefox_categories___closed__8_value),((lean_object*)&l_Lean_Firefox_categories___closed__12_value),((lean_object*)&l_Lean_Firefox_categories___closed__15_value),((lean_object*)&l_Lean_Firefox_categories___closed__19_value),((lean_object*)&l_Lean_Firefox_categories___closed__23_value)}};
static const lean_object* l_Lean_Firefox_categories___closed__24 = (const lean_object*)&l_Lean_Firefox_categories___closed__24_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_categories = (const lean_object*)&l_Lean_Firefox_categories___closed__24_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6_spec__12___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__18___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21_spec__24___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13_spec__18___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "tracing-ms"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
LEAN_EXPORT const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___boxed__const__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___boxed__const__1_value;
static lean_once_cell_t l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__0;
static lean_once_cell_t l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__1;
static const lean_array_object l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__2 = (const lean_object*)&l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__18(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6_spec__12(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13_spec__18(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21_spec__24(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Firefox_Thread_new___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "default"};
static const lean_object* l_Lean_Firefox_Thread_new___closed__0 = (const lean_object*)&l_Lean_Firefox_Thread_new___closed__0_value;
static const lean_array_object l_Lean_Firefox_Thread_new___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Firefox_Thread_new___closed__1 = (const lean_object*)&l_Lean_Firefox_Thread_new___closed__1_value;
static const lean_ctor_object l_Lean_Firefox_Thread_new___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*6 + 0, .m_other = 6, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Firefox_Thread_new___closed__1_value),((lean_object*)&l_Lean_Firefox_Thread_new___closed__1_value),((lean_object*)&l_Lean_Firefox_Thread_new___closed__1_value),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___closed__0_value),((lean_object*)&l_Lean_Firefox_Thread_new___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Firefox_Thread_new___closed__2 = (const lean_object*)&l_Lean_Firefox_Thread_new___closed__2_value;
static const lean_ctor_object l_Lean_Firefox_Thread_new___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Firefox_Thread_new___closed__1_value),((lean_object*)&l_Lean_Firefox_Thread_new___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Firefox_Thread_new___closed__3 = (const lean_object*)&l_Lean_Firefox_Thread_new___closed__3_value;
static const lean_ctor_object l_Lean_Firefox_Thread_new___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Firefox_Thread_new___closed__1_value),((lean_object*)&l_Lean_Firefox_Thread_new___closed__1_value),((lean_object*)&l_Lean_Firefox_Thread_new___closed__1_value),((lean_object*)&l_Lean_Firefox_Thread_new___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Firefox_Thread_new___closed__4 = (const lean_object*)&l_Lean_Firefox_Thread_new___closed__4_value;
static const lean_ctor_object l_Lean_Firefox_Thread_new___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Firefox_Thread_new___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Firefox_Thread_new___closed__5 = (const lean_object*)&l_Lean_Firefox_Thread_new___closed__5_value;
static const lean_ctor_object l_Lean_Firefox_Thread_new___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*8 + 0, .m_other = 8, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Firefox_Thread_new___closed__1_value),((lean_object*)&l_Lean_Firefox_Thread_new___closed__1_value),((lean_object*)&l_Lean_Firefox_Thread_new___closed__1_value),((lean_object*)&l_Lean_Firefox_Thread_new___closed__1_value),((lean_object*)&l_Lean_Firefox_Thread_new___closed__1_value),((lean_object*)&l_Lean_Firefox_Thread_new___closed__1_value),((lean_object*)&l_Lean_Firefox_Thread_new___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Firefox_Thread_new___closed__6 = (const lean_object*)&l_Lean_Firefox_Thread_new___closed__6_value;
LEAN_EXPORT lean_object* l_Lean_Firefox_Thread_new(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Firefox_Profile_export_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Firefox_Profile_export_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Firefox_Profile_export___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Firefox_Profile_export___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__4(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Firefox_Profile_export_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Firefox_Profile_export_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT double l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__0(lean_object*, double, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___boxed__const__1_value)} };
static const lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__3___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "runFrontend"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__0_value),LEAN_SCALAR_PTR_LITERAL(29, 26, 219, 1, 125, 130, 35, 132)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__2_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__3_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__4;
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__5_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__6;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7(lean_object*, double, double, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2___redArg(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*);
static const lean_array_object l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___lam__0___closed__0 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg(lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14_spec__18___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0___redArg(lean_object*, lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__0;
static lean_once_cell_t l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__1;
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Firefox_Profile_export_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Firefox_Profile_export_spec__10___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__11(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__8(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__8___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Firefox_Profile_export___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_Profile_export___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_Profile_export___closed__0 = (const lean_object*)&l_Lean_Firefox_Profile_export___closed__0_value;
static const lean_string_object l_Lean_Firefox_Profile_export___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_Firefox_Profile_export___closed__1 = (const lean_object*)&l_Lean_Firefox_Profile_export___closed__1_value;
static const lean_string_object l_Lean_Firefox_Profile_export___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ms"};
static const lean_object* l_Lean_Firefox_Profile_export___closed__2 = (const lean_object*)&l_Lean_Firefox_Profile_export___closed__2_value;
static const lean_string_object l_Lean_Firefox_Profile_export___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 2, .m_data = "µs"};
static const lean_object* l_Lean_Firefox_Profile_export___closed__3 = (const lean_object*)&l_Lean_Firefox_Profile_export___closed__3_value;
static const lean_ctor_object l_Lean_Firefox_Profile_export___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Firefox_Profile_export___closed__2_value),((lean_object*)&l_Lean_Firefox_Profile_export___closed__2_value),((lean_object*)&l_Lean_Firefox_Profile_export___closed__3_value)}};
static const lean_object* l_Lean_Firefox_Profile_export___closed__4 = (const lean_object*)&l_Lean_Firefox_Profile_export___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Firefox_Profile_export(lean_object*, double, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Firefox_Profile_export___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0(lean_object*, lean_object*, lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2(lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4(lean_object*, lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14_spec__18(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_getStrIdx(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideStacks(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideStacks___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg___boxed__const__1;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg___boxed__const__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 240, 63)}};
LEAN_EXPORT const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg___boxed__const__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg___boxed__const__2_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_collide_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_collide_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Firefox_Profile_collide___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "collided"};
static const lean_object* l_Lean_Firefox_Profile_collide___closed__0 = (const lean_object*)&l_Lean_Firefox_Profile_collide___closed__0_value;
static lean_once_cell_t l_Lean_Firefox_Profile_collide___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_Profile_collide___closed__1;
static lean_once_cell_t l_Lean_Firefox_Profile_collide___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_Profile_collide___closed__2;
static lean_once_cell_t l_Lean_Firefox_Profile_collide___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Firefox_Profile_collide___closed__3;
static const lean_array_object l_Lean_Firefox_Profile_collide___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Firefox_Profile_collide___closed__4 = (const lean_object*)&l_Lean_Firefox_Profile_collide___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Firefox_Profile_collide(lean_object*);
static double _init_l_Lean_Firefox_instInhabitedMilliseconds_default___closed__0(void){
_start:
{
uint64_t v___x_1_; double v___x_2_; 
v___x_1_ = 0ULL;
v___x_2_ = lean_uint64_to_float(v___x_1_);
return v___x_2_;
}
}
static double _init_l_Lean_Firefox_instInhabitedMilliseconds_default(void){
_start:
{
double v___x_3_; 
v___x_3_ = lean_float_once(&l_Lean_Firefox_instInhabitedMilliseconds_default___closed__0, &l_Lean_Firefox_instInhabitedMilliseconds_default___closed__0_once, _init_l_Lean_Firefox_instInhabitedMilliseconds_default___closed__0);
return v___x_3_;
}
}
static double _init_l_Lean_Firefox_instInhabitedMilliseconds(void){
_start:
{
double v___x_4_; 
v___x_4_ = l_Lean_Firefox_instInhabitedMilliseconds_default;
return v___x_4_;
}
}
LEAN_EXPORT double l_Lean_Firefox_instCoeFloatMilliseconds___lam__0(double v_s_5_){
_start:
{
double v___x_6_; double v___x_7_; 
v___x_6_ = lean_float_of_bits(4652007308841189376ULL);
v___x_7_ = lean_float_mul(v_s_5_, v___x_6_);
return v___x_7_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instCoeFloatMilliseconds___lam__0___boxed(lean_object* v_s_8_){
_start:
{
double v_s_boxed_9_; double v_res_10_; lean_object* v_r_11_; 
v_s_boxed_9_ = lean_unbox_float(v_s_8_);
lean_dec_ref(v_s_8_);
v_res_10_ = l_Lean_Firefox_instCoeFloatMilliseconds___lam__0(v_s_boxed_9_);
v_r_11_ = lean_box_float(v_res_10_);
return v_r_11_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonMilliseconds___lam__0(lean_object* v_j_18_){
_start:
{
lean_object* v___x_19_; 
v___x_19_ = l_Lean_Float_fromJson_x3f(v_j_18_);
if (lean_ptr_tag(v___x_19_) == 0)
{
lean_object* v_a_20_; lean_object* v___x_22_; uint8_t v_isShared_23_; uint8_t v_isSharedCheck_27_; 
v_a_20_ = lean_ctor_get(v___x_19_, 0);
v_isSharedCheck_27_ = !lean_is_exclusive(v___x_19_);
if (v_isSharedCheck_27_ == 0)
{
v___x_22_ = v___x_19_;
v_isShared_23_ = v_isSharedCheck_27_;
goto v_resetjp_21_;
}
else
{
lean_inc(v_a_20_);
lean_dec(v___x_19_);
v___x_22_ = lean_box(0);
v_isShared_23_ = v_isSharedCheck_27_;
goto v_resetjp_21_;
}
v_resetjp_21_:
{
lean_object* v___x_25_; 
if (v_isShared_23_ == 0)
{
v___x_25_ = v___x_22_;
goto v_reusejp_24_;
}
else
{
lean_object* v_reuseFailAlloc_26_; 
v_reuseFailAlloc_26_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_26_, 0, v_a_20_);
v___x_25_ = v_reuseFailAlloc_26_;
goto v_reusejp_24_;
}
v_reusejp_24_:
{
return v___x_25_;
}
}
}
else
{
lean_object* v_a_28_; lean_object* v___x_30_; uint8_t v_isShared_31_; uint8_t v_isSharedCheck_35_; 
v_a_28_ = lean_ctor_get(v___x_19_, 0);
v_isSharedCheck_35_ = !lean_is_exclusive(v___x_19_);
if (v_isSharedCheck_35_ == 0)
{
v___x_30_ = v___x_19_;
v_isShared_31_ = v_isSharedCheck_35_;
goto v_resetjp_29_;
}
else
{
lean_inc(v_a_28_);
lean_dec(v___x_19_);
v___x_30_ = lean_box(0);
v_isShared_31_ = v_isSharedCheck_35_;
goto v_resetjp_29_;
}
v_resetjp_29_:
{
lean_object* v___x_33_; 
if (v_isShared_31_ == 0)
{
v___x_33_ = v___x_30_;
goto v_reusejp_32_;
}
else
{
lean_object* v_reuseFailAlloc_34_; 
v_reuseFailAlloc_34_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_34_, 0, v_a_28_);
v___x_33_ = v_reuseFailAlloc_34_;
goto v_reusejp_32_;
}
v_reusejp_32_:
{
return v___x_33_;
}
}
}
}
}
LEAN_EXPORT double l_Lean_Firefox_instCoeFloatMicroseconds___lam__0(double v_s_40_){
_start:
{
double v___x_41_; double v___x_42_; 
v___x_41_ = lean_float_of_bits(4696837146684686336ULL);
v___x_42_ = lean_float_mul(v_s_40_, v___x_41_);
return v___x_42_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instCoeFloatMicroseconds___lam__0___boxed(lean_object* v_s_43_){
_start:
{
double v_s_boxed_44_; double v_res_45_; lean_object* v_r_46_; 
v_s_boxed_44_ = lean_unbox_float(v_s_43_);
lean_dec_ref(v_s_43_);
v_res_45_ = l_Lean_Firefox_instCoeFloatMicroseconds___lam__0(v_s_boxed_44_);
v_r_46_ = lean_box_float(v_res_45_);
return v_r_46_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__0(lean_object* v_j_52_, lean_object* v_k_53_){
_start:
{
lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_54_ = l_Lean_Json_getObjValD(v_j_52_, v_k_53_);
v___x_55_ = l_Lean_Name_fromJson_x3f(v___x_54_);
return v___x_55_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__0___boxed(lean_object* v_j_56_, lean_object* v_k_57_){
_start:
{
lean_object* v_res_58_; 
v_res_58_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__0(v_j_56_, v_k_57_);
lean_dec_ref(v_k_57_);
return v_res_58_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(lean_object* v_j_59_, lean_object* v_k_60_){
_start:
{
lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_61_ = l_Lean_Json_getObjValD(v_j_59_, v_k_60_);
v___x_62_ = l_Lean_Json_getStr_x3f(v___x_61_);
return v___x_62_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1___boxed(lean_object* v_j_63_, lean_object* v_k_64_){
_start:
{
lean_object* v_res_65_; 
v_res_65_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(v_j_63_, v_k_64_);
lean_dec_ref(v_k_64_);
return v_res_65_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2_spec__3(size_t v_sz_66_, size_t v_i_67_, lean_object* v_bs_68_){
_start:
{
uint8_t v___x_69_; 
v___x_69_ = lean_usize_dec_lt(v_i_67_, v_sz_66_);
if (v___x_69_ == 0)
{
lean_object* v___x_70_; 
v___x_70_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_70_, 0, v_bs_68_);
return v___x_70_;
}
else
{
lean_object* v_v_71_; lean_object* v___x_72_; 
v_v_71_ = lean_array_uget_borrowed(v_bs_68_, v_i_67_);
lean_inc(v_v_71_);
v___x_72_ = l_Lean_Json_getStr_x3f(v_v_71_);
if (lean_ptr_tag(v___x_72_) == 0)
{
lean_object* v_a_73_; lean_object* v___x_75_; uint8_t v_isShared_76_; uint8_t v_isSharedCheck_80_; 
lean_dec_ref(v_bs_68_);
v_a_73_ = lean_ctor_get(v___x_72_, 0);
v_isSharedCheck_80_ = !lean_is_exclusive(v___x_72_);
if (v_isSharedCheck_80_ == 0)
{
v___x_75_ = v___x_72_;
v_isShared_76_ = v_isSharedCheck_80_;
goto v_resetjp_74_;
}
else
{
lean_inc(v_a_73_);
lean_dec(v___x_72_);
v___x_75_ = lean_box(0);
v_isShared_76_ = v_isSharedCheck_80_;
goto v_resetjp_74_;
}
v_resetjp_74_:
{
lean_object* v___x_78_; 
if (v_isShared_76_ == 0)
{
v___x_78_ = v___x_75_;
goto v_reusejp_77_;
}
else
{
lean_object* v_reuseFailAlloc_79_; 
v_reuseFailAlloc_79_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_79_, 0, v_a_73_);
v___x_78_ = v_reuseFailAlloc_79_;
goto v_reusejp_77_;
}
v_reusejp_77_:
{
return v___x_78_;
}
}
}
else
{
lean_object* v_a_81_; lean_object* v___x_82_; lean_object* v_bs_x27_83_; size_t v___x_84_; size_t v___x_85_; lean_object* v___x_86_; 
v_a_81_ = lean_ctor_get(v___x_72_, 0);
lean_inc(v_a_81_);
lean_dec_ref_known(v___x_72_, 1);
v___x_82_ = lean_unsigned_to_nat(0u);
v_bs_x27_83_ = lean_array_uset(v_bs_68_, v_i_67_, v___x_82_);
v___x_84_ = ((size_t)1ULL);
v___x_85_ = lean_usize_add(v_i_67_, v___x_84_);
v___x_86_ = lean_array_uset(v_bs_x27_83_, v_i_67_, v_a_81_);
v_i_67_ = v___x_85_;
v_bs_68_ = v___x_86_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2_spec__3___boxed(lean_object* v_sz_88_, lean_object* v_i_89_, lean_object* v_bs_90_){
_start:
{
size_t v_sz_boxed_91_; size_t v_i_boxed_92_; lean_object* v_res_93_; 
v_sz_boxed_91_ = lean_unbox_usize(v_sz_88_);
lean_dec(v_sz_88_);
v_i_boxed_92_ = lean_unbox_usize(v_i_89_);
lean_dec(v_i_89_);
v_res_93_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2_spec__3(v_sz_boxed_91_, v_i_boxed_92_, v_bs_90_);
return v_res_93_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2(lean_object* v_x_96_){
_start:
{
if (lean_obj_tag(v_x_96_) == 4)
{
lean_object* v_elems_97_; size_t v_sz_98_; size_t v___x_99_; lean_object* v___x_100_; 
v_elems_97_ = lean_ctor_get(v_x_96_, 0);
lean_inc_ref(v_elems_97_);
lean_dec_ref_known(v_x_96_, 1);
v_sz_98_ = lean_array_size(v_elems_97_);
v___x_99_ = ((size_t)0ULL);
v___x_100_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2_spec__3(v_sz_98_, v___x_99_, v_elems_97_);
return v___x_100_;
}
else
{
lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; 
v___x_101_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_102_ = lean_unsigned_to_nat(80u);
v___x_103_ = l_Lean_Json_pretty(v_x_96_, v___x_102_);
v___x_104_ = lean_string_append(v___x_101_, v___x_103_);
lean_dec_ref(v___x_103_);
v___x_105_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_106_ = lean_string_append(v___x_104_, v___x_105_);
v___x_107_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_107_, 0, v___x_106_);
return v___x_107_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2(lean_object* v_j_108_, lean_object* v_k_109_){
_start:
{
lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_110_ = l_Lean_Json_getObjValD(v_j_108_, v_k_109_);
v___x_111_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2(v___x_110_);
return v___x_111_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2___boxed(lean_object* v_j_112_, lean_object* v_k_113_){
_start:
{
lean_object* v_res_114_; 
v_res_114_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2(v_j_112_, v_k_113_);
lean_dec_ref(v_k_113_);
return v_res_114_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__5(void){
_start:
{
uint8_t v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; 
v___x_123_ = 1;
v___x_124_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__4));
v___x_125_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_124_, v___x_123_);
return v___x_125_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7(void){
_start:
{
lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; 
v___x_127_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_128_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__5, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__5_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__5);
v___x_129_ = lean_string_append(v___x_128_, v___x_127_);
return v___x_129_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9(void){
_start:
{
uint8_t v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; 
v___x_132_ = 1;
v___x_133_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__8));
v___x_134_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_133_, v___x_132_);
return v___x_134_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__10(void){
_start:
{
lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; 
v___x_135_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9);
v___x_136_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7);
v___x_137_ = lean_string_append(v___x_136_, v___x_135_);
return v___x_137_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__12(void){
_start:
{
lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; 
v___x_139_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_140_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__10, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__10_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__10);
v___x_141_ = lean_string_append(v___x_140_, v___x_139_);
return v___x_141_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__15(void){
_start:
{
uint8_t v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; 
v___x_145_ = 1;
v___x_146_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__14));
v___x_147_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_146_, v___x_145_);
return v___x_147_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__16(void){
_start:
{
lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; 
v___x_148_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__15, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__15_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__15);
v___x_149_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7);
v___x_150_ = lean_string_append(v___x_149_, v___x_148_);
return v___x_150_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__17(void){
_start:
{
lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; 
v___x_151_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_152_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__16, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__16_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__16);
v___x_153_ = lean_string_append(v___x_152_, v___x_151_);
return v___x_153_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__20(void){
_start:
{
uint8_t v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; 
v___x_157_ = 1;
v___x_158_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__19));
v___x_159_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_158_, v___x_157_);
return v___x_159_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__21(void){
_start:
{
lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; 
v___x_160_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__20, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__20_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__20);
v___x_161_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7);
v___x_162_ = lean_string_append(v___x_161_, v___x_160_);
return v___x_162_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__22(void){
_start:
{
lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; 
v___x_163_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_164_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__21, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__21_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__21);
v___x_165_ = lean_string_append(v___x_164_, v___x_163_);
return v___x_165_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson(lean_object* v_json_166_){
_start:
{
lean_object* v___x_167_; lean_object* v___x_168_; 
v___x_167_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0));
lean_inc(v_json_166_);
v___x_168_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__0(v_json_166_, v___x_167_);
if (lean_ptr_tag(v___x_168_) == 0)
{
lean_object* v_a_169_; lean_object* v___x_171_; uint8_t v_isShared_172_; uint8_t v_isSharedCheck_178_; 
lean_dec(v_json_166_);
v_a_169_ = lean_ctor_get(v___x_168_, 0);
v_isSharedCheck_178_ = !lean_is_exclusive(v___x_168_);
if (v_isSharedCheck_178_ == 0)
{
v___x_171_ = v___x_168_;
v_isShared_172_ = v_isSharedCheck_178_;
goto v_resetjp_170_;
}
else
{
lean_inc(v_a_169_);
lean_dec(v___x_168_);
v___x_171_ = lean_box(0);
v_isShared_172_ = v_isSharedCheck_178_;
goto v_resetjp_170_;
}
v_resetjp_170_:
{
lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_176_; 
v___x_173_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__12, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__12_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__12);
v___x_174_ = lean_string_append(v___x_173_, v_a_169_);
lean_dec(v_a_169_);
if (v_isShared_172_ == 0)
{
lean_ctor_set(v___x_171_, 0, v___x_174_);
v___x_176_ = v___x_171_;
goto v_reusejp_175_;
}
else
{
lean_object* v_reuseFailAlloc_177_; 
v_reuseFailAlloc_177_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_177_, 0, v___x_174_);
v___x_176_ = v_reuseFailAlloc_177_;
goto v_reusejp_175_;
}
v_reusejp_175_:
{
return v___x_176_;
}
}
}
else
{
lean_object* v_a_179_; lean_object* v___x_180_; lean_object* v___x_181_; 
v_a_179_ = lean_ctor_get(v___x_168_, 0);
lean_inc(v_a_179_);
lean_dec_ref_known(v___x_168_, 1);
v___x_180_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__13));
lean_inc(v_json_166_);
v___x_181_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(v_json_166_, v___x_180_);
if (lean_ptr_tag(v___x_181_) == 0)
{
lean_object* v_a_182_; lean_object* v___x_184_; uint8_t v_isShared_185_; uint8_t v_isSharedCheck_191_; 
lean_dec(v_a_179_);
lean_dec(v_json_166_);
v_a_182_ = lean_ctor_get(v___x_181_, 0);
v_isSharedCheck_191_ = !lean_is_exclusive(v___x_181_);
if (v_isSharedCheck_191_ == 0)
{
v___x_184_ = v___x_181_;
v_isShared_185_ = v_isSharedCheck_191_;
goto v_resetjp_183_;
}
else
{
lean_inc(v_a_182_);
lean_dec(v___x_181_);
v___x_184_ = lean_box(0);
v_isShared_185_ = v_isSharedCheck_191_;
goto v_resetjp_183_;
}
v_resetjp_183_:
{
lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_189_; 
v___x_186_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__17, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__17_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__17);
v___x_187_ = lean_string_append(v___x_186_, v_a_182_);
lean_dec(v_a_182_);
if (v_isShared_185_ == 0)
{
lean_ctor_set(v___x_184_, 0, v___x_187_);
v___x_189_ = v___x_184_;
goto v_reusejp_188_;
}
else
{
lean_object* v_reuseFailAlloc_190_; 
v_reuseFailAlloc_190_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_190_, 0, v___x_187_);
v___x_189_ = v_reuseFailAlloc_190_;
goto v_reusejp_188_;
}
v_reusejp_188_:
{
return v___x_189_;
}
}
}
else
{
lean_object* v_a_192_; lean_object* v___x_193_; lean_object* v___x_194_; 
v_a_192_ = lean_ctor_get(v___x_181_, 0);
lean_inc(v_a_192_);
lean_dec_ref_known(v___x_181_, 1);
v___x_193_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__18));
v___x_194_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2(v_json_166_, v___x_193_);
if (lean_ptr_tag(v___x_194_) == 0)
{
lean_object* v_a_195_; lean_object* v___x_197_; uint8_t v_isShared_198_; uint8_t v_isSharedCheck_204_; 
lean_dec(v_a_192_);
lean_dec(v_a_179_);
v_a_195_ = lean_ctor_get(v___x_194_, 0);
v_isSharedCheck_204_ = !lean_is_exclusive(v___x_194_);
if (v_isSharedCheck_204_ == 0)
{
v___x_197_ = v___x_194_;
v_isShared_198_ = v_isSharedCheck_204_;
goto v_resetjp_196_;
}
else
{
lean_inc(v_a_195_);
lean_dec(v___x_194_);
v___x_197_ = lean_box(0);
v_isShared_198_ = v_isSharedCheck_204_;
goto v_resetjp_196_;
}
v_resetjp_196_:
{
lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_202_; 
v___x_199_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__22, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__22_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__22);
v___x_200_ = lean_string_append(v___x_199_, v_a_195_);
lean_dec(v_a_195_);
if (v_isShared_198_ == 0)
{
lean_ctor_set(v___x_197_, 0, v___x_200_);
v___x_202_ = v___x_197_;
goto v_reusejp_201_;
}
else
{
lean_object* v_reuseFailAlloc_203_; 
v_reuseFailAlloc_203_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_203_, 0, v___x_200_);
v___x_202_ = v_reuseFailAlloc_203_;
goto v_reusejp_201_;
}
v_reusejp_201_:
{
return v___x_202_;
}
}
}
else
{
lean_object* v_a_205_; lean_object* v___x_207_; uint8_t v_isShared_208_; uint8_t v_isSharedCheck_213_; 
v_a_205_ = lean_ctor_get(v___x_194_, 0);
v_isSharedCheck_213_ = !lean_is_exclusive(v___x_194_);
if (v_isSharedCheck_213_ == 0)
{
v___x_207_ = v___x_194_;
v_isShared_208_ = v_isSharedCheck_213_;
goto v_resetjp_206_;
}
else
{
lean_inc(v_a_205_);
lean_dec(v___x_194_);
v___x_207_ = lean_box(0);
v_isShared_208_ = v_isSharedCheck_213_;
goto v_resetjp_206_;
}
v_resetjp_206_:
{
lean_object* v___x_209_; lean_object* v___x_211_; 
v___x_209_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_209_, 0, v_a_179_);
lean_ctor_set(v___x_209_, 1, v_a_192_);
lean_ctor_set(v___x_209_, 2, v_a_205_);
if (v_isShared_208_ == 0)
{
lean_ctor_set(v___x_207_, 0, v___x_209_);
v___x_211_ = v___x_207_;
goto v_reusejp_210_;
}
else
{
lean_object* v_reuseFailAlloc_212_; 
v_reuseFailAlloc_212_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_212_, 0, v___x_209_);
v___x_211_ = v_reuseFailAlloc_212_;
goto v_reusejp_210_;
}
v_reusejp_210_:
{
return v___x_211_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonCategory_toJson_spec__0_spec__0(size_t v_sz_216_, size_t v_i_217_, lean_object* v_bs_218_){
_start:
{
uint8_t v___x_219_; 
v___x_219_ = lean_usize_dec_lt(v_i_217_, v_sz_216_);
if (v___x_219_ == 0)
{
return v_bs_218_;
}
else
{
lean_object* v_v_220_; lean_object* v___x_221_; lean_object* v_bs_x27_222_; lean_object* v___x_223_; size_t v___x_224_; size_t v___x_225_; lean_object* v___x_226_; 
v_v_220_ = lean_array_uget(v_bs_218_, v_i_217_);
v___x_221_ = lean_unsigned_to_nat(0u);
v_bs_x27_222_ = lean_array_uset(v_bs_218_, v_i_217_, v___x_221_);
v___x_223_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_223_, 0, v_v_220_);
v___x_224_ = ((size_t)1ULL);
v___x_225_ = lean_usize_add(v_i_217_, v___x_224_);
v___x_226_ = lean_array_uset(v_bs_x27_222_, v_i_217_, v___x_223_);
v_i_217_ = v___x_225_;
v_bs_218_ = v___x_226_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonCategory_toJson_spec__0_spec__0___boxed(lean_object* v_sz_228_, lean_object* v_i_229_, lean_object* v_bs_230_){
_start:
{
size_t v_sz_boxed_231_; size_t v_i_boxed_232_; lean_object* v_res_233_; 
v_sz_boxed_231_ = lean_unbox_usize(v_sz_228_);
lean_dec(v_sz_228_);
v_i_boxed_232_ = lean_unbox_usize(v_i_229_);
lean_dec(v_i_229_);
v_res_233_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonCategory_toJson_spec__0_spec__0(v_sz_boxed_231_, v_i_boxed_232_, v_bs_230_);
return v_res_233_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonCategory_toJson_spec__0(lean_object* v_a_234_){
_start:
{
size_t v_sz_235_; size_t v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; 
v_sz_235_ = lean_array_size(v_a_234_);
v___x_236_ = ((size_t)0ULL);
v___x_237_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonCategory_toJson_spec__0_spec__0(v_sz_235_, v___x_236_, v_a_234_);
v___x_238_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_238_, 0, v___x_237_);
return v___x_238_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(lean_object* v_a_239_, lean_object* v_a_240_){
_start:
{
if (!lean_is_scalar(v_a_239_))
{
lean_object* v_head_242_; lean_object* v_tail_243_; lean_object* v___x_244_; 
v_head_242_ = lean_ctor_get(v_a_239_, 0);
lean_inc(v_head_242_);
v_tail_243_ = lean_ctor_get(v_a_239_, 1);
lean_inc(v_tail_243_);
lean_dec_ref_known(v_a_239_, 2);
v___x_244_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_240_, v_head_242_);
v_a_239_ = v_tail_243_;
v_a_240_ = v___x_244_;
goto _start;
}
else
{
lean_object* v___x_241_; 
v___x_241_ = lean_array_to_list(v_a_240_);
return v___x_241_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonCategory_toJson(lean_object* v_x_248_){
_start:
{
lean_object* v_name_249_; lean_object* v_color_250_; lean_object* v_subcategories_251_; lean_object* v___x_252_; uint8_t v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; 
v_name_249_ = lean_ctor_get(v_x_248_, 0);
lean_inc(v_name_249_);
v_color_250_ = lean_ctor_get(v_x_248_, 1);
lean_inc_ref(v_color_250_);
v_subcategories_251_ = lean_ctor_get(v_x_248_, 2);
lean_inc_ref(v_subcategories_251_);
lean_dec_ref(v_x_248_);
v___x_252_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0));
v___x_253_ = 1;
v___x_254_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_249_, v___x_253_);
v___x_255_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_255_, 0, v___x_254_);
v___x_256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_256_, 0, v___x_252_);
lean_ctor_set(v___x_256_, 1, v___x_255_);
v___x_257_ = lean_box(0);
v___x_258_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_258_, 0, v___x_256_);
lean_ctor_set(v___x_258_, 1, v___x_257_);
v___x_259_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__13));
v___x_260_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_260_, 0, v_color_250_);
v___x_261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_261_, 0, v___x_259_);
lean_ctor_set(v___x_261_, 1, v___x_260_);
v___x_262_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_262_, 0, v___x_261_);
lean_ctor_set(v___x_262_, 1, v___x_257_);
v___x_263_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__18));
v___x_264_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonCategory_toJson_spec__0(v_subcategories_251_);
v___x_265_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_265_, 0, v___x_263_);
lean_ctor_set(v___x_265_, 1, v___x_264_);
v___x_266_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_266_, 0, v___x_265_);
lean_ctor_set(v___x_266_, 1, v___x_257_);
v___x_267_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_267_, 0, v___x_266_);
lean_ctor_set(v___x_267_, 1, v___x_257_);
v___x_268_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_268_, 0, v___x_262_);
lean_ctor_set(v___x_268_, 1, v___x_267_);
v___x_269_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_269_, 0, v___x_258_);
lean_ctor_set(v___x_269_, 1, v___x_268_);
v___x_270_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_271_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_269_, v___x_270_);
v___x_272_ = l_Lean_Json_mkObj(v___x_271_);
lean_dec(v___x_271_);
return v___x_272_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__3(void){
_start:
{
uint8_t v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; 
v___x_281_ = 1;
v___x_282_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__2));
v___x_283_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_282_, v___x_281_);
return v___x_283_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4(void){
_start:
{
lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; 
v___x_284_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_285_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__3, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__3);
v___x_286_ = lean_string_append(v___x_285_, v___x_284_);
return v___x_286_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__6(void){
_start:
{
uint8_t v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; 
v___x_289_ = 1;
v___x_290_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__5));
v___x_291_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_290_, v___x_289_);
return v___x_291_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__7(void){
_start:
{
lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; 
v___x_292_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__6, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__6);
v___x_293_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4);
v___x_294_ = lean_string_append(v___x_293_, v___x_292_);
return v___x_294_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__8(void){
_start:
{
lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; 
v___x_295_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_296_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__7, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__7);
v___x_297_ = lean_string_append(v___x_296_, v___x_295_);
return v___x_297_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__11(void){
_start:
{
uint8_t v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; 
v___x_301_ = 1;
v___x_302_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__10));
v___x_303_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_302_, v___x_301_);
return v___x_303_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__12(void){
_start:
{
lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; 
v___x_304_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__11, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__11_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__11);
v___x_305_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4);
v___x_306_ = lean_string_append(v___x_305_, v___x_304_);
return v___x_306_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__13(void){
_start:
{
lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; 
v___x_307_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_308_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__12, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__12_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__12);
v___x_309_ = lean_string_append(v___x_308_, v___x_307_);
return v___x_309_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__16(void){
_start:
{
uint8_t v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; 
v___x_313_ = 1;
v___x_314_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__15));
v___x_315_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_314_, v___x_313_);
return v___x_315_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__17(void){
_start:
{
lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; 
v___x_316_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__16, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__16_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__16);
v___x_317_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4);
v___x_318_ = lean_string_append(v___x_317_, v___x_316_);
return v___x_318_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__18(void){
_start:
{
lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; 
v___x_319_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_320_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__17, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__17_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__17);
v___x_321_ = lean_string_append(v___x_320_, v___x_319_);
return v___x_321_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonSampleUnits_fromJson(lean_object* v_json_322_){
_start:
{
lean_object* v___x_323_; lean_object* v___x_324_; 
v___x_323_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__0));
lean_inc(v_json_322_);
v___x_324_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(v_json_322_, v___x_323_);
if (lean_ptr_tag(v___x_324_) == 0)
{
lean_object* v_a_325_; lean_object* v___x_327_; uint8_t v_isShared_328_; uint8_t v_isSharedCheck_334_; 
lean_dec(v_json_322_);
v_a_325_ = lean_ctor_get(v___x_324_, 0);
v_isSharedCheck_334_ = !lean_is_exclusive(v___x_324_);
if (v_isSharedCheck_334_ == 0)
{
v___x_327_ = v___x_324_;
v_isShared_328_ = v_isSharedCheck_334_;
goto v_resetjp_326_;
}
else
{
lean_inc(v_a_325_);
lean_dec(v___x_324_);
v___x_327_ = lean_box(0);
v_isShared_328_ = v_isSharedCheck_334_;
goto v_resetjp_326_;
}
v_resetjp_326_:
{
lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_332_; 
v___x_329_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__8, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__8_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__8);
v___x_330_ = lean_string_append(v___x_329_, v_a_325_);
lean_dec(v_a_325_);
if (v_isShared_328_ == 0)
{
lean_ctor_set(v___x_327_, 0, v___x_330_);
v___x_332_ = v___x_327_;
goto v_reusejp_331_;
}
else
{
lean_object* v_reuseFailAlloc_333_; 
v_reuseFailAlloc_333_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_333_, 0, v___x_330_);
v___x_332_ = v_reuseFailAlloc_333_;
goto v_reusejp_331_;
}
v_reusejp_331_:
{
return v___x_332_;
}
}
}
else
{
lean_object* v_a_335_; lean_object* v___x_336_; lean_object* v___x_337_; 
v_a_335_ = lean_ctor_get(v___x_324_, 0);
lean_inc(v_a_335_);
lean_dec_ref_known(v___x_324_, 1);
v___x_336_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__9));
lean_inc(v_json_322_);
v___x_337_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(v_json_322_, v___x_336_);
if (lean_ptr_tag(v___x_337_) == 0)
{
lean_object* v_a_338_; lean_object* v___x_340_; uint8_t v_isShared_341_; uint8_t v_isSharedCheck_347_; 
lean_dec(v_a_335_);
lean_dec(v_json_322_);
v_a_338_ = lean_ctor_get(v___x_337_, 0);
v_isSharedCheck_347_ = !lean_is_exclusive(v___x_337_);
if (v_isSharedCheck_347_ == 0)
{
v___x_340_ = v___x_337_;
v_isShared_341_ = v_isSharedCheck_347_;
goto v_resetjp_339_;
}
else
{
lean_inc(v_a_338_);
lean_dec(v___x_337_);
v___x_340_ = lean_box(0);
v_isShared_341_ = v_isSharedCheck_347_;
goto v_resetjp_339_;
}
v_resetjp_339_:
{
lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_345_; 
v___x_342_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__13, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__13_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__13);
v___x_343_ = lean_string_append(v___x_342_, v_a_338_);
lean_dec(v_a_338_);
if (v_isShared_341_ == 0)
{
lean_ctor_set(v___x_340_, 0, v___x_343_);
v___x_345_ = v___x_340_;
goto v_reusejp_344_;
}
else
{
lean_object* v_reuseFailAlloc_346_; 
v_reuseFailAlloc_346_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_346_, 0, v___x_343_);
v___x_345_ = v_reuseFailAlloc_346_;
goto v_reusejp_344_;
}
v_reusejp_344_:
{
return v___x_345_;
}
}
}
else
{
lean_object* v_a_348_; lean_object* v___x_349_; lean_object* v___x_350_; 
v_a_348_ = lean_ctor_get(v___x_337_, 0);
lean_inc(v_a_348_);
lean_dec_ref_known(v___x_337_, 1);
v___x_349_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__14));
v___x_350_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(v_json_322_, v___x_349_);
if (lean_ptr_tag(v___x_350_) == 0)
{
lean_object* v_a_351_; lean_object* v___x_353_; uint8_t v_isShared_354_; uint8_t v_isSharedCheck_360_; 
lean_dec(v_a_348_);
lean_dec(v_a_335_);
v_a_351_ = lean_ctor_get(v___x_350_, 0);
v_isSharedCheck_360_ = !lean_is_exclusive(v___x_350_);
if (v_isSharedCheck_360_ == 0)
{
v___x_353_ = v___x_350_;
v_isShared_354_ = v_isSharedCheck_360_;
goto v_resetjp_352_;
}
else
{
lean_inc(v_a_351_);
lean_dec(v___x_350_);
v___x_353_ = lean_box(0);
v_isShared_354_ = v_isSharedCheck_360_;
goto v_resetjp_352_;
}
v_resetjp_352_:
{
lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_358_; 
v___x_355_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__18, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__18_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__18);
v___x_356_ = lean_string_append(v___x_355_, v_a_351_);
lean_dec(v_a_351_);
if (v_isShared_354_ == 0)
{
lean_ctor_set(v___x_353_, 0, v___x_356_);
v___x_358_ = v___x_353_;
goto v_reusejp_357_;
}
else
{
lean_object* v_reuseFailAlloc_359_; 
v_reuseFailAlloc_359_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_359_, 0, v___x_356_);
v___x_358_ = v_reuseFailAlloc_359_;
goto v_reusejp_357_;
}
v_reusejp_357_:
{
return v___x_358_;
}
}
}
else
{
lean_object* v_a_361_; lean_object* v___x_363_; uint8_t v_isShared_364_; uint8_t v_isSharedCheck_369_; 
v_a_361_ = lean_ctor_get(v___x_350_, 0);
v_isSharedCheck_369_ = !lean_is_exclusive(v___x_350_);
if (v_isSharedCheck_369_ == 0)
{
v___x_363_ = v___x_350_;
v_isShared_364_ = v_isSharedCheck_369_;
goto v_resetjp_362_;
}
else
{
lean_inc(v_a_361_);
lean_dec(v___x_350_);
v___x_363_ = lean_box(0);
v_isShared_364_ = v_isSharedCheck_369_;
goto v_resetjp_362_;
}
v_resetjp_362_:
{
lean_object* v___x_365_; lean_object* v___x_367_; 
v___x_365_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_365_, 0, v_a_335_);
lean_ctor_set(v___x_365_, 1, v_a_348_);
lean_ctor_set(v___x_365_, 2, v_a_361_);
if (v_isShared_364_ == 0)
{
lean_ctor_set(v___x_363_, 0, v___x_365_);
v___x_367_ = v___x_363_;
goto v_reusejp_366_;
}
else
{
lean_object* v_reuseFailAlloc_368_; 
v_reuseFailAlloc_368_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_368_, 0, v___x_365_);
v___x_367_ = v_reuseFailAlloc_368_;
goto v_reusejp_366_;
}
v_reusejp_366_:
{
return v___x_367_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonSampleUnits_toJson(lean_object* v_x_372_){
_start:
{
lean_object* v_time_373_; lean_object* v_eventDelay_374_; lean_object* v_threadCPUDelta_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; 
v_time_373_ = lean_ctor_get(v_x_372_, 0);
v_eventDelay_374_ = lean_ctor_get(v_x_372_, 1);
v_threadCPUDelta_375_ = lean_ctor_get(v_x_372_, 2);
v___x_376_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__0));
lean_inc_ref(v_time_373_);
v___x_377_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_377_, 0, v_time_373_);
v___x_378_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_378_, 0, v___x_376_);
lean_ctor_set(v___x_378_, 1, v___x_377_);
v___x_379_ = lean_box(0);
v___x_380_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_380_, 0, v___x_378_);
lean_ctor_set(v___x_380_, 1, v___x_379_);
v___x_381_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__9));
lean_inc_ref(v_eventDelay_374_);
v___x_382_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_382_, 0, v_eventDelay_374_);
v___x_383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_383_, 0, v___x_381_);
lean_ctor_set(v___x_383_, 1, v___x_382_);
v___x_384_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_384_, 0, v___x_383_);
lean_ctor_set(v___x_384_, 1, v___x_379_);
v___x_385_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__14));
lean_inc_ref(v_threadCPUDelta_375_);
v___x_386_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_386_, 0, v_threadCPUDelta_375_);
v___x_387_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_387_, 0, v___x_385_);
lean_ctor_set(v___x_387_, 1, v___x_386_);
v___x_388_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_388_, 0, v___x_387_);
lean_ctor_set(v___x_388_, 1, v___x_379_);
v___x_389_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_389_, 0, v___x_388_);
lean_ctor_set(v___x_389_, 1, v___x_379_);
v___x_390_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_390_, 0, v___x_384_);
lean_ctor_set(v___x_390_, 1, v___x_389_);
v___x_391_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_391_, 0, v___x_380_);
lean_ctor_set(v___x_391_, 1, v___x_390_);
v___x_392_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_393_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_391_, v___x_392_);
v___x_394_ = l_Lean_Json_mkObj(v___x_393_);
lean_dec(v___x_393_);
return v___x_394_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonSampleUnits_toJson___boxed(lean_object* v_x_395_){
_start:
{
lean_object* v_res_396_; 
v_res_396_ = l_Lean_Firefox_instToJsonSampleUnits_toJson(v_x_395_);
lean_dec_ref(v_x_395_);
return v_res_396_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__0(lean_object* v_j_399_, lean_object* v_k_400_){
_start:
{
lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_401_ = l_Lean_Json_getObjValD(v_j_399_, v_k_400_);
v___x_402_ = l_Lean_Float_fromJson_x3f(v___x_401_);
if (lean_ptr_tag(v___x_402_) == 0)
{
lean_object* v_a_403_; lean_object* v___x_405_; uint8_t v_isShared_406_; uint8_t v_isSharedCheck_410_; 
v_a_403_ = lean_ctor_get(v___x_402_, 0);
v_isSharedCheck_410_ = !lean_is_exclusive(v___x_402_);
if (v_isSharedCheck_410_ == 0)
{
v___x_405_ = v___x_402_;
v_isShared_406_ = v_isSharedCheck_410_;
goto v_resetjp_404_;
}
else
{
lean_inc(v_a_403_);
lean_dec(v___x_402_);
v___x_405_ = lean_box(0);
v_isShared_406_ = v_isSharedCheck_410_;
goto v_resetjp_404_;
}
v_resetjp_404_:
{
lean_object* v___x_408_; 
if (v_isShared_406_ == 0)
{
v___x_408_ = v___x_405_;
goto v_reusejp_407_;
}
else
{
lean_object* v_reuseFailAlloc_409_; 
v_reuseFailAlloc_409_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_409_, 0, v_a_403_);
v___x_408_ = v_reuseFailAlloc_409_;
goto v_reusejp_407_;
}
v_reusejp_407_:
{
return v___x_408_;
}
}
}
else
{
lean_object* v_a_411_; lean_object* v___x_413_; uint8_t v_isShared_414_; uint8_t v_isSharedCheck_418_; 
v_a_411_ = lean_ctor_get(v___x_402_, 0);
v_isSharedCheck_418_ = !lean_is_exclusive(v___x_402_);
if (v_isSharedCheck_418_ == 0)
{
v___x_413_ = v___x_402_;
v_isShared_414_ = v_isSharedCheck_418_;
goto v_resetjp_412_;
}
else
{
lean_inc(v_a_411_);
lean_dec(v___x_402_);
v___x_413_ = lean_box(0);
v_isShared_414_ = v_isSharedCheck_418_;
goto v_resetjp_412_;
}
v_resetjp_412_:
{
lean_object* v___x_416_; 
if (v_isShared_414_ == 0)
{
v___x_416_ = v___x_413_;
goto v_reusejp_415_;
}
else
{
lean_object* v_reuseFailAlloc_417_; 
v_reuseFailAlloc_417_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_417_, 0, v_a_411_);
v___x_416_ = v_reuseFailAlloc_417_;
goto v_reusejp_415_;
}
v_reusejp_415_:
{
return v___x_416_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__0___boxed(lean_object* v_j_419_, lean_object* v_k_420_){
_start:
{
lean_object* v_res_421_; 
v_res_421_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__0(v_j_419_, v_k_420_);
lean_dec_ref(v_k_420_);
return v_res_421_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(lean_object* v_j_422_, lean_object* v_k_423_){
_start:
{
lean_object* v___x_424_; lean_object* v___x_425_; 
v___x_424_ = l_Lean_Json_getObjValD(v_j_422_, v_k_423_);
v___x_425_ = l_Lean_Json_getNat_x3f(v___x_424_);
return v___x_425_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2___boxed(lean_object* v_j_426_, lean_object* v_k_427_){
_start:
{
lean_object* v_res_428_; 
v_res_428_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(v_j_426_, v_k_427_);
lean_dec_ref(v_k_427_);
return v_res_428_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__4(lean_object* v_j_429_, lean_object* v_k_430_){
_start:
{
lean_object* v___x_431_; lean_object* v___x_432_; 
v___x_431_ = l_Lean_Json_getObjValD(v_j_429_, v_k_430_);
v___x_432_ = l_Lean_Firefox_instFromJsonSampleUnits_fromJson(v___x_431_);
return v___x_432_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__4___boxed(lean_object* v_j_433_, lean_object* v_k_434_){
_start:
{
lean_object* v_res_435_; 
v_res_435_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__4(v_j_433_, v_k_434_);
lean_dec_ref(v_k_434_);
return v_res_435_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1_spec__1_spec__4(size_t v_sz_436_, size_t v_i_437_, lean_object* v_bs_438_){
_start:
{
uint8_t v___x_439_; 
v___x_439_ = lean_usize_dec_lt(v_i_437_, v_sz_436_);
if (v___x_439_ == 0)
{
lean_object* v___x_440_; 
v___x_440_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_440_, 0, v_bs_438_);
return v___x_440_;
}
else
{
lean_object* v_v_441_; lean_object* v___x_442_; 
v_v_441_ = lean_array_uget_borrowed(v_bs_438_, v_i_437_);
lean_inc(v_v_441_);
v___x_442_ = l_Lean_Firefox_instFromJsonCategory_fromJson(v_v_441_);
if (lean_ptr_tag(v___x_442_) == 0)
{
lean_object* v_a_443_; lean_object* v___x_445_; uint8_t v_isShared_446_; uint8_t v_isSharedCheck_450_; 
lean_dec_ref(v_bs_438_);
v_a_443_ = lean_ctor_get(v___x_442_, 0);
v_isSharedCheck_450_ = !lean_is_exclusive(v___x_442_);
if (v_isSharedCheck_450_ == 0)
{
v___x_445_ = v___x_442_;
v_isShared_446_ = v_isSharedCheck_450_;
goto v_resetjp_444_;
}
else
{
lean_inc(v_a_443_);
lean_dec(v___x_442_);
v___x_445_ = lean_box(0);
v_isShared_446_ = v_isSharedCheck_450_;
goto v_resetjp_444_;
}
v_resetjp_444_:
{
lean_object* v___x_448_; 
if (v_isShared_446_ == 0)
{
v___x_448_ = v___x_445_;
goto v_reusejp_447_;
}
else
{
lean_object* v_reuseFailAlloc_449_; 
v_reuseFailAlloc_449_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_449_, 0, v_a_443_);
v___x_448_ = v_reuseFailAlloc_449_;
goto v_reusejp_447_;
}
v_reusejp_447_:
{
return v___x_448_;
}
}
}
else
{
lean_object* v_a_451_; lean_object* v___x_452_; lean_object* v_bs_x27_453_; size_t v___x_454_; size_t v___x_455_; lean_object* v___x_456_; 
v_a_451_ = lean_ctor_get(v___x_442_, 0);
lean_inc(v_a_451_);
lean_dec_ref_known(v___x_442_, 1);
v___x_452_ = lean_unsigned_to_nat(0u);
v_bs_x27_453_ = lean_array_uset(v_bs_438_, v_i_437_, v___x_452_);
v___x_454_ = ((size_t)1ULL);
v___x_455_ = lean_usize_add(v_i_437_, v___x_454_);
v___x_456_ = lean_array_uset(v_bs_x27_453_, v_i_437_, v_a_451_);
v_i_437_ = v___x_455_;
v_bs_438_ = v___x_456_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1_spec__1_spec__4___boxed(lean_object* v_sz_458_, lean_object* v_i_459_, lean_object* v_bs_460_){
_start:
{
size_t v_sz_boxed_461_; size_t v_i_boxed_462_; lean_object* v_res_463_; 
v_sz_boxed_461_ = lean_unbox_usize(v_sz_458_);
lean_dec(v_sz_458_);
v_i_boxed_462_ = lean_unbox_usize(v_i_459_);
lean_dec(v_i_459_);
v_res_463_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1_spec__1_spec__4(v_sz_boxed_461_, v_i_boxed_462_, v_bs_460_);
return v_res_463_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1_spec__1(lean_object* v_x_464_){
_start:
{
if (lean_obj_tag(v_x_464_) == 4)
{
lean_object* v_elems_465_; size_t v_sz_466_; size_t v___x_467_; lean_object* v___x_468_; 
v_elems_465_ = lean_ctor_get(v_x_464_, 0);
lean_inc_ref(v_elems_465_);
lean_dec_ref_known(v_x_464_, 1);
v_sz_466_ = lean_array_size(v_elems_465_);
v___x_467_ = ((size_t)0ULL);
v___x_468_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1_spec__1_spec__4(v_sz_466_, v___x_467_, v_elems_465_);
return v___x_468_;
}
else
{
lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; 
v___x_469_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_470_ = lean_unsigned_to_nat(80u);
v___x_471_ = l_Lean_Json_pretty(v_x_464_, v___x_470_);
v___x_472_ = lean_string_append(v___x_469_, v___x_471_);
lean_dec_ref(v___x_471_);
v___x_473_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_474_ = lean_string_append(v___x_472_, v___x_473_);
v___x_475_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_475_, 0, v___x_474_);
return v___x_475_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1(lean_object* v_j_476_, lean_object* v_k_477_){
_start:
{
lean_object* v___x_478_; lean_object* v___x_479_; 
v___x_478_ = l_Lean_Json_getObjValD(v_j_476_, v_k_477_);
v___x_479_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1_spec__1(v___x_478_);
return v___x_479_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1___boxed(lean_object* v_j_480_, lean_object* v_k_481_){
_start:
{
lean_object* v_res_482_; 
v_res_482_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1(v_j_480_, v_k_481_);
lean_dec_ref(v_k_481_);
return v_res_482_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3_spec__4_spec__7(size_t v_sz_483_, size_t v_i_484_, lean_object* v_bs_485_){
_start:
{
uint8_t v___x_486_; 
v___x_486_ = lean_usize_dec_lt(v_i_484_, v_sz_483_);
if (v___x_486_ == 0)
{
lean_object* v___x_487_; 
v___x_487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_487_, 0, v_bs_485_);
return v___x_487_;
}
else
{
lean_object* v_v_488_; lean_object* v___x_489_; lean_object* v_bs_x27_490_; size_t v___x_491_; size_t v___x_492_; lean_object* v___x_493_; 
v_v_488_ = lean_array_uget(v_bs_485_, v_i_484_);
v___x_489_ = lean_unsigned_to_nat(0u);
v_bs_x27_490_ = lean_array_uset(v_bs_485_, v_i_484_, v___x_489_);
v___x_491_ = ((size_t)1ULL);
v___x_492_ = lean_usize_add(v_i_484_, v___x_491_);
v___x_493_ = lean_array_uset(v_bs_x27_490_, v_i_484_, v_v_488_);
v_i_484_ = v___x_492_;
v_bs_485_ = v___x_493_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3_spec__4_spec__7___boxed(lean_object* v_sz_495_, lean_object* v_i_496_, lean_object* v_bs_497_){
_start:
{
size_t v_sz_boxed_498_; size_t v_i_boxed_499_; lean_object* v_res_500_; 
v_sz_boxed_498_ = lean_unbox_usize(v_sz_495_);
lean_dec(v_sz_495_);
v_i_boxed_499_ = lean_unbox_usize(v_i_496_);
lean_dec(v_i_496_);
v_res_500_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3_spec__4_spec__7(v_sz_boxed_498_, v_i_boxed_499_, v_bs_497_);
return v_res_500_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3_spec__4(lean_object* v_x_501_){
_start:
{
if (lean_obj_tag(v_x_501_) == 4)
{
lean_object* v_elems_502_; size_t v_sz_503_; size_t v___x_504_; lean_object* v___x_505_; 
v_elems_502_ = lean_ctor_get(v_x_501_, 0);
lean_inc_ref(v_elems_502_);
lean_dec_ref_known(v_x_501_, 1);
v_sz_503_ = lean_array_size(v_elems_502_);
v___x_504_ = ((size_t)0ULL);
v___x_505_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3_spec__4_spec__7(v_sz_503_, v___x_504_, v_elems_502_);
return v___x_505_;
}
else
{
lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; 
v___x_506_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_507_ = lean_unsigned_to_nat(80u);
v___x_508_ = l_Lean_Json_pretty(v_x_501_, v___x_507_);
v___x_509_ = lean_string_append(v___x_506_, v___x_508_);
lean_dec_ref(v___x_508_);
v___x_510_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_511_ = lean_string_append(v___x_509_, v___x_510_);
v___x_512_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_512_, 0, v___x_511_);
return v___x_512_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(lean_object* v_j_513_, lean_object* v_k_514_){
_start:
{
lean_object* v___x_515_; lean_object* v___x_516_; 
v___x_515_ = l_Lean_Json_getObjValD(v_j_513_, v_k_514_);
v___x_516_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3_spec__4(v___x_515_);
return v___x_516_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3___boxed(lean_object* v_j_517_, lean_object* v_k_518_){
_start:
{
lean_object* v_res_519_; 
v_res_519_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(v_j_517_, v_k_518_);
lean_dec_ref(v_k_518_);
return v_res_519_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__3(void){
_start:
{
uint8_t v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; 
v___x_526_ = 1;
v___x_527_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__2));
v___x_528_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_527_, v___x_526_);
return v___x_528_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4(void){
_start:
{
lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; 
v___x_529_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_530_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__3, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__3);
v___x_531_ = lean_string_append(v___x_530_, v___x_529_);
return v___x_531_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__6(void){
_start:
{
uint8_t v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; 
v___x_534_ = 1;
v___x_535_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__5));
v___x_536_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_535_, v___x_534_);
return v___x_536_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__7(void){
_start:
{
lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; 
v___x_537_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__6, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__6);
v___x_538_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4);
v___x_539_ = lean_string_append(v___x_538_, v___x_537_);
return v___x_539_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__8(void){
_start:
{
lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; 
v___x_540_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_541_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__7, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__7);
v___x_542_ = lean_string_append(v___x_541_, v___x_540_);
return v___x_542_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__11(void){
_start:
{
uint8_t v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; 
v___x_546_ = 1;
v___x_547_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__10));
v___x_548_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_547_, v___x_546_);
return v___x_548_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__12(void){
_start:
{
lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; 
v___x_549_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__11, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__11_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__11);
v___x_550_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4);
v___x_551_ = lean_string_append(v___x_550_, v___x_549_);
return v___x_551_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__13(void){
_start:
{
lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; 
v___x_552_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_553_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__12, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__12_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__12);
v___x_554_ = lean_string_append(v___x_553_, v___x_552_);
return v___x_554_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__16(void){
_start:
{
uint8_t v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; 
v___x_558_ = 1;
v___x_559_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__15));
v___x_560_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_559_, v___x_558_);
return v___x_560_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__17(void){
_start:
{
lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; 
v___x_561_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__16, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__16_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__16);
v___x_562_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4);
v___x_563_ = lean_string_append(v___x_562_, v___x_561_);
return v___x_563_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__18(void){
_start:
{
lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; 
v___x_564_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_565_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__17, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__17_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__17);
v___x_566_ = lean_string_append(v___x_565_, v___x_564_);
return v___x_566_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__21(void){
_start:
{
uint8_t v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; 
v___x_570_ = 1;
v___x_571_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__20));
v___x_572_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_571_, v___x_570_);
return v___x_572_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__22(void){
_start:
{
lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; 
v___x_573_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__21, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__21_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__21);
v___x_574_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4);
v___x_575_ = lean_string_append(v___x_574_, v___x_573_);
return v___x_575_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__23(void){
_start:
{
lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; 
v___x_576_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_577_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__22, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__22_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__22);
v___x_578_ = lean_string_append(v___x_577_, v___x_576_);
return v___x_578_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__26(void){
_start:
{
uint8_t v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; 
v___x_582_ = 1;
v___x_583_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__25));
v___x_584_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_583_, v___x_582_);
return v___x_584_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__27(void){
_start:
{
lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; 
v___x_585_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__26, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__26_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__26);
v___x_586_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4);
v___x_587_ = lean_string_append(v___x_586_, v___x_585_);
return v___x_587_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__28(void){
_start:
{
lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; 
v___x_588_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_589_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__27, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__27_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__27);
v___x_590_ = lean_string_append(v___x_589_, v___x_588_);
return v___x_590_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__31(void){
_start:
{
uint8_t v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; 
v___x_594_ = 1;
v___x_595_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__30));
v___x_596_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_595_, v___x_594_);
return v___x_596_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__32(void){
_start:
{
lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; 
v___x_597_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__31, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__31_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__31);
v___x_598_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4);
v___x_599_ = lean_string_append(v___x_598_, v___x_597_);
return v___x_599_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__33(void){
_start:
{
lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; 
v___x_600_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_601_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__32, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__32_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__32);
v___x_602_ = lean_string_append(v___x_601_, v___x_600_);
return v___x_602_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__36(void){
_start:
{
uint8_t v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; 
v___x_606_ = 1;
v___x_607_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__35));
v___x_608_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_607_, v___x_606_);
return v___x_608_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__37(void){
_start:
{
lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; 
v___x_609_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__36, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__36_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__36);
v___x_610_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4);
v___x_611_ = lean_string_append(v___x_610_, v___x_609_);
return v___x_611_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__38(void){
_start:
{
lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; 
v___x_612_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_613_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__37, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__37_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__37);
v___x_614_ = lean_string_append(v___x_613_, v___x_612_);
return v___x_614_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__41(void){
_start:
{
uint8_t v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; 
v___x_618_ = 1;
v___x_619_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__40));
v___x_620_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_619_, v___x_618_);
return v___x_620_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__42(void){
_start:
{
lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; 
v___x_621_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__41, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__41_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__41);
v___x_622_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4);
v___x_623_ = lean_string_append(v___x_622_, v___x_621_);
return v___x_623_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__43(void){
_start:
{
lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; 
v___x_624_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_625_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__42, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__42_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__42);
v___x_626_ = lean_string_append(v___x_625_, v___x_624_);
return v___x_626_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson(lean_object* v_json_627_){
_start:
{
lean_object* v___x_628_; lean_object* v___x_629_; 
v___x_628_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__0));
lean_inc(v_json_627_);
v___x_629_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__0(v_json_627_, v___x_628_);
if (lean_ptr_tag(v___x_629_) == 0)
{
lean_object* v_a_630_; lean_object* v___x_632_; uint8_t v_isShared_633_; uint8_t v_isSharedCheck_639_; 
lean_dec(v_json_627_);
v_a_630_ = lean_ctor_get(v___x_629_, 0);
v_isSharedCheck_639_ = !lean_is_exclusive(v___x_629_);
if (v_isSharedCheck_639_ == 0)
{
v___x_632_ = v___x_629_;
v_isShared_633_ = v_isSharedCheck_639_;
goto v_resetjp_631_;
}
else
{
lean_inc(v_a_630_);
lean_dec(v___x_629_);
v___x_632_ = lean_box(0);
v_isShared_633_ = v_isSharedCheck_639_;
goto v_resetjp_631_;
}
v_resetjp_631_:
{
lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_637_; 
v___x_634_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__8, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__8_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__8);
v___x_635_ = lean_string_append(v___x_634_, v_a_630_);
lean_dec(v_a_630_);
if (v_isShared_633_ == 0)
{
lean_ctor_set(v___x_632_, 0, v___x_635_);
v___x_637_ = v___x_632_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_638_; 
v_reuseFailAlloc_638_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_638_, 0, v___x_635_);
v___x_637_ = v_reuseFailAlloc_638_;
goto v_reusejp_636_;
}
v_reusejp_636_:
{
return v___x_637_;
}
}
}
else
{
lean_object* v_a_640_; lean_object* v___x_641_; lean_object* v___x_642_; 
v_a_640_ = lean_ctor_get(v___x_629_, 0);
lean_inc(v_a_640_);
lean_dec_ref_known(v___x_629_, 1);
v___x_641_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__9));
lean_inc(v_json_627_);
v___x_642_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__0(v_json_627_, v___x_641_);
if (lean_ptr_tag(v___x_642_) == 0)
{
lean_object* v_a_643_; lean_object* v___x_645_; uint8_t v_isShared_646_; uint8_t v_isSharedCheck_652_; 
lean_dec(v_a_640_);
lean_dec(v_json_627_);
v_a_643_ = lean_ctor_get(v___x_642_, 0);
v_isSharedCheck_652_ = !lean_is_exclusive(v___x_642_);
if (v_isSharedCheck_652_ == 0)
{
v___x_645_ = v___x_642_;
v_isShared_646_ = v_isSharedCheck_652_;
goto v_resetjp_644_;
}
else
{
lean_inc(v_a_643_);
lean_dec(v___x_642_);
v___x_645_ = lean_box(0);
v_isShared_646_ = v_isSharedCheck_652_;
goto v_resetjp_644_;
}
v_resetjp_644_:
{
lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_650_; 
v___x_647_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__13, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__13_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__13);
v___x_648_ = lean_string_append(v___x_647_, v_a_643_);
lean_dec(v_a_643_);
if (v_isShared_646_ == 0)
{
lean_ctor_set(v___x_645_, 0, v___x_648_);
v___x_650_ = v___x_645_;
goto v_reusejp_649_;
}
else
{
lean_object* v_reuseFailAlloc_651_; 
v_reuseFailAlloc_651_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_651_, 0, v___x_648_);
v___x_650_ = v_reuseFailAlloc_651_;
goto v_reusejp_649_;
}
v_reusejp_649_:
{
return v___x_650_;
}
}
}
else
{
lean_object* v_a_653_; lean_object* v___x_654_; lean_object* v___x_655_; 
v_a_653_ = lean_ctor_get(v___x_642_, 0);
lean_inc(v_a_653_);
lean_dec_ref_known(v___x_642_, 1);
v___x_654_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__14));
lean_inc(v_json_627_);
v___x_655_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1(v_json_627_, v___x_654_);
if (lean_ptr_tag(v___x_655_) == 0)
{
lean_object* v_a_656_; lean_object* v___x_658_; uint8_t v_isShared_659_; uint8_t v_isSharedCheck_665_; 
lean_dec(v_a_653_);
lean_dec(v_a_640_);
lean_dec(v_json_627_);
v_a_656_ = lean_ctor_get(v___x_655_, 0);
v_isSharedCheck_665_ = !lean_is_exclusive(v___x_655_);
if (v_isSharedCheck_665_ == 0)
{
v___x_658_ = v___x_655_;
v_isShared_659_ = v_isSharedCheck_665_;
goto v_resetjp_657_;
}
else
{
lean_inc(v_a_656_);
lean_dec(v___x_655_);
v___x_658_ = lean_box(0);
v_isShared_659_ = v_isSharedCheck_665_;
goto v_resetjp_657_;
}
v_resetjp_657_:
{
lean_object* v___x_660_; lean_object* v___x_661_; lean_object* v___x_663_; 
v___x_660_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__18, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__18_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__18);
v___x_661_ = lean_string_append(v___x_660_, v_a_656_);
lean_dec(v_a_656_);
if (v_isShared_659_ == 0)
{
lean_ctor_set(v___x_658_, 0, v___x_661_);
v___x_663_ = v___x_658_;
goto v_reusejp_662_;
}
else
{
lean_object* v_reuseFailAlloc_664_; 
v_reuseFailAlloc_664_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_664_, 0, v___x_661_);
v___x_663_ = v_reuseFailAlloc_664_;
goto v_reusejp_662_;
}
v_reusejp_662_:
{
return v___x_663_;
}
}
}
else
{
lean_object* v_a_666_; lean_object* v___x_667_; lean_object* v___x_668_; 
v_a_666_ = lean_ctor_get(v___x_655_, 0);
lean_inc(v_a_666_);
lean_dec_ref_known(v___x_655_, 1);
v___x_667_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__19));
lean_inc(v_json_627_);
v___x_668_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(v_json_627_, v___x_667_);
if (lean_ptr_tag(v___x_668_) == 0)
{
lean_object* v_a_669_; lean_object* v___x_671_; uint8_t v_isShared_672_; uint8_t v_isSharedCheck_678_; 
lean_dec(v_a_666_);
lean_dec(v_a_653_);
lean_dec(v_a_640_);
lean_dec(v_json_627_);
v_a_669_ = lean_ctor_get(v___x_668_, 0);
v_isSharedCheck_678_ = !lean_is_exclusive(v___x_668_);
if (v_isSharedCheck_678_ == 0)
{
v___x_671_ = v___x_668_;
v_isShared_672_ = v_isSharedCheck_678_;
goto v_resetjp_670_;
}
else
{
lean_inc(v_a_669_);
lean_dec(v___x_668_);
v___x_671_ = lean_box(0);
v_isShared_672_ = v_isSharedCheck_678_;
goto v_resetjp_670_;
}
v_resetjp_670_:
{
lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_676_; 
v___x_673_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__23, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__23_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__23);
v___x_674_ = lean_string_append(v___x_673_, v_a_669_);
lean_dec(v_a_669_);
if (v_isShared_672_ == 0)
{
lean_ctor_set(v___x_671_, 0, v___x_674_);
v___x_676_ = v___x_671_;
goto v_reusejp_675_;
}
else
{
lean_object* v_reuseFailAlloc_677_; 
v_reuseFailAlloc_677_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_677_, 0, v___x_674_);
v___x_676_ = v_reuseFailAlloc_677_;
goto v_reusejp_675_;
}
v_reusejp_675_:
{
return v___x_676_;
}
}
}
else
{
lean_object* v_a_679_; lean_object* v___x_680_; lean_object* v___x_681_; 
v_a_679_ = lean_ctor_get(v___x_668_, 0);
lean_inc(v_a_679_);
lean_dec_ref_known(v___x_668_, 1);
v___x_680_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__24));
lean_inc(v_json_627_);
v___x_681_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(v_json_627_, v___x_680_);
if (lean_ptr_tag(v___x_681_) == 0)
{
lean_object* v_a_682_; lean_object* v___x_684_; uint8_t v_isShared_685_; uint8_t v_isSharedCheck_691_; 
lean_dec(v_a_679_);
lean_dec(v_a_666_);
lean_dec(v_a_653_);
lean_dec(v_a_640_);
lean_dec(v_json_627_);
v_a_682_ = lean_ctor_get(v___x_681_, 0);
v_isSharedCheck_691_ = !lean_is_exclusive(v___x_681_);
if (v_isSharedCheck_691_ == 0)
{
v___x_684_ = v___x_681_;
v_isShared_685_ = v_isSharedCheck_691_;
goto v_resetjp_683_;
}
else
{
lean_inc(v_a_682_);
lean_dec(v___x_681_);
v___x_684_ = lean_box(0);
v_isShared_685_ = v_isSharedCheck_691_;
goto v_resetjp_683_;
}
v_resetjp_683_:
{
lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_689_; 
v___x_686_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__28, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__28_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__28);
v___x_687_ = lean_string_append(v___x_686_, v_a_682_);
lean_dec(v_a_682_);
if (v_isShared_685_ == 0)
{
lean_ctor_set(v___x_684_, 0, v___x_687_);
v___x_689_ = v___x_684_;
goto v_reusejp_688_;
}
else
{
lean_object* v_reuseFailAlloc_690_; 
v_reuseFailAlloc_690_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_690_, 0, v___x_687_);
v___x_689_ = v_reuseFailAlloc_690_;
goto v_reusejp_688_;
}
v_reusejp_688_:
{
return v___x_689_;
}
}
}
else
{
lean_object* v_a_692_; lean_object* v___x_693_; lean_object* v___x_694_; 
v_a_692_ = lean_ctor_get(v___x_681_, 0);
lean_inc(v_a_692_);
lean_dec_ref_known(v___x_681_, 1);
v___x_693_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__29));
lean_inc(v_json_627_);
v___x_694_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(v_json_627_, v___x_693_);
if (lean_ptr_tag(v___x_694_) == 0)
{
lean_object* v_a_695_; lean_object* v___x_697_; uint8_t v_isShared_698_; uint8_t v_isSharedCheck_704_; 
lean_dec(v_a_692_);
lean_dec(v_a_679_);
lean_dec(v_a_666_);
lean_dec(v_a_653_);
lean_dec(v_a_640_);
lean_dec(v_json_627_);
v_a_695_ = lean_ctor_get(v___x_694_, 0);
v_isSharedCheck_704_ = !lean_is_exclusive(v___x_694_);
if (v_isSharedCheck_704_ == 0)
{
v___x_697_ = v___x_694_;
v_isShared_698_ = v_isSharedCheck_704_;
goto v_resetjp_696_;
}
else
{
lean_inc(v_a_695_);
lean_dec(v___x_694_);
v___x_697_ = lean_box(0);
v_isShared_698_ = v_isSharedCheck_704_;
goto v_resetjp_696_;
}
v_resetjp_696_:
{
lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_702_; 
v___x_699_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__33, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__33_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__33);
v___x_700_ = lean_string_append(v___x_699_, v_a_695_);
lean_dec(v_a_695_);
if (v_isShared_698_ == 0)
{
lean_ctor_set(v___x_697_, 0, v___x_700_);
v___x_702_ = v___x_697_;
goto v_reusejp_701_;
}
else
{
lean_object* v_reuseFailAlloc_703_; 
v_reuseFailAlloc_703_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_703_, 0, v___x_700_);
v___x_702_ = v_reuseFailAlloc_703_;
goto v_reusejp_701_;
}
v_reusejp_701_:
{
return v___x_702_;
}
}
}
else
{
lean_object* v_a_705_; lean_object* v___x_706_; lean_object* v___x_707_; 
v_a_705_ = lean_ctor_get(v___x_694_, 0);
lean_inc(v_a_705_);
lean_dec_ref_known(v___x_694_, 1);
v___x_706_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__34));
lean_inc(v_json_627_);
v___x_707_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(v_json_627_, v___x_706_);
if (lean_ptr_tag(v___x_707_) == 0)
{
lean_object* v_a_708_; lean_object* v___x_710_; uint8_t v_isShared_711_; uint8_t v_isSharedCheck_717_; 
lean_dec(v_a_705_);
lean_dec(v_a_692_);
lean_dec(v_a_679_);
lean_dec(v_a_666_);
lean_dec(v_a_653_);
lean_dec(v_a_640_);
lean_dec(v_json_627_);
v_a_708_ = lean_ctor_get(v___x_707_, 0);
v_isSharedCheck_717_ = !lean_is_exclusive(v___x_707_);
if (v_isSharedCheck_717_ == 0)
{
v___x_710_ = v___x_707_;
v_isShared_711_ = v_isSharedCheck_717_;
goto v_resetjp_709_;
}
else
{
lean_inc(v_a_708_);
lean_dec(v___x_707_);
v___x_710_ = lean_box(0);
v_isShared_711_ = v_isSharedCheck_717_;
goto v_resetjp_709_;
}
v_resetjp_709_:
{
lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_715_; 
v___x_712_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__38, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__38_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__38);
v___x_713_ = lean_string_append(v___x_712_, v_a_708_);
lean_dec(v_a_708_);
if (v_isShared_711_ == 0)
{
lean_ctor_set(v___x_710_, 0, v___x_713_);
v___x_715_ = v___x_710_;
goto v_reusejp_714_;
}
else
{
lean_object* v_reuseFailAlloc_716_; 
v_reuseFailAlloc_716_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_716_, 0, v___x_713_);
v___x_715_ = v_reuseFailAlloc_716_;
goto v_reusejp_714_;
}
v_reusejp_714_:
{
return v___x_715_;
}
}
}
else
{
lean_object* v_a_718_; lean_object* v___x_719_; lean_object* v___x_720_; 
v_a_718_ = lean_ctor_get(v___x_707_, 0);
lean_inc(v_a_718_);
lean_dec_ref_known(v___x_707_, 1);
v___x_719_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__39));
v___x_720_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__4(v_json_627_, v___x_719_);
if (lean_ptr_tag(v___x_720_) == 0)
{
lean_object* v_a_721_; lean_object* v___x_723_; uint8_t v_isShared_724_; uint8_t v_isSharedCheck_730_; 
lean_dec(v_a_718_);
lean_dec(v_a_705_);
lean_dec(v_a_692_);
lean_dec(v_a_679_);
lean_dec(v_a_666_);
lean_dec(v_a_653_);
lean_dec(v_a_640_);
v_a_721_ = lean_ctor_get(v___x_720_, 0);
v_isSharedCheck_730_ = !lean_is_exclusive(v___x_720_);
if (v_isSharedCheck_730_ == 0)
{
v___x_723_ = v___x_720_;
v_isShared_724_ = v_isSharedCheck_730_;
goto v_resetjp_722_;
}
else
{
lean_inc(v_a_721_);
lean_dec(v___x_720_);
v___x_723_ = lean_box(0);
v_isShared_724_ = v_isSharedCheck_730_;
goto v_resetjp_722_;
}
v_resetjp_722_:
{
lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_728_; 
v___x_725_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__43, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__43_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__43);
v___x_726_ = lean_string_append(v___x_725_, v_a_721_);
lean_dec(v_a_721_);
if (v_isShared_724_ == 0)
{
lean_ctor_set(v___x_723_, 0, v___x_726_);
v___x_728_ = v___x_723_;
goto v_reusejp_727_;
}
else
{
lean_object* v_reuseFailAlloc_729_; 
v_reuseFailAlloc_729_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_729_, 0, v___x_726_);
v___x_728_ = v_reuseFailAlloc_729_;
goto v_reusejp_727_;
}
v_reusejp_727_:
{
return v___x_728_;
}
}
}
else
{
lean_object* v_a_731_; lean_object* v___x_733_; uint8_t v_isShared_734_; uint8_t v_isSharedCheck_741_; 
v_a_731_ = lean_ctor_get(v___x_720_, 0);
v_isSharedCheck_741_ = !lean_is_exclusive(v___x_720_);
if (v_isSharedCheck_741_ == 0)
{
v___x_733_ = v___x_720_;
v_isShared_734_ = v_isSharedCheck_741_;
goto v_resetjp_732_;
}
else
{
lean_inc(v_a_731_);
lean_dec(v___x_720_);
v___x_733_ = lean_box(0);
v_isShared_734_ = v_isSharedCheck_741_;
goto v_resetjp_732_;
}
v_resetjp_732_:
{
lean_object* v___x_735_; double v___x_736_; double v___x_737_; lean_object* v___x_739_; 
v___x_735_ = lean_alloc_ctor(0, 6, 16);
lean_ctor_set(v___x_735_, 0, v_a_666_);
lean_ctor_set(v___x_735_, 1, v_a_679_);
lean_ctor_set(v___x_735_, 2, v_a_692_);
lean_ctor_set(v___x_735_, 3, v_a_705_);
lean_ctor_set(v___x_735_, 4, v_a_718_);
lean_ctor_set(v___x_735_, 5, v_a_731_);
v___x_736_ = lean_unbox_float(v_a_640_);
lean_dec(v_a_640_);
lean_ctor_set_float(v___x_735_, sizeof(void*)*6, v___x_736_);
v___x_737_ = lean_unbox_float(v_a_653_);
lean_dec(v_a_653_);
lean_ctor_set_float(v___x_735_, sizeof(void*)*6 + 8, v___x_737_);
if (v_isShared_734_ == 0)
{
lean_ctor_set(v___x_733_, 0, v___x_735_);
v___x_739_ = v___x_733_;
goto v_reusejp_738_;
}
else
{
lean_object* v_reuseFailAlloc_740_; 
v_reuseFailAlloc_740_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_740_, 0, v___x_735_);
v___x_739_ = v_reuseFailAlloc_740_;
goto v_reusejp_738_;
}
v_reusejp_738_:
{
return v___x_739_;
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
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__0_spec__0(size_t v_sz_744_, size_t v_i_745_, lean_object* v_bs_746_){
_start:
{
uint8_t v___x_747_; 
v___x_747_ = lean_usize_dec_lt(v_i_745_, v_sz_744_);
if (v___x_747_ == 0)
{
return v_bs_746_;
}
else
{
lean_object* v_v_748_; lean_object* v___x_749_; lean_object* v_bs_x27_750_; lean_object* v___x_751_; size_t v___x_752_; size_t v___x_753_; lean_object* v___x_754_; 
v_v_748_ = lean_array_uget(v_bs_746_, v_i_745_);
v___x_749_ = lean_unsigned_to_nat(0u);
v_bs_x27_750_ = lean_array_uset(v_bs_746_, v_i_745_, v___x_749_);
v___x_751_ = l_Lean_Firefox_instToJsonCategory_toJson(v_v_748_);
v___x_752_ = ((size_t)1ULL);
v___x_753_ = lean_usize_add(v_i_745_, v___x_752_);
v___x_754_ = lean_array_uset(v_bs_x27_750_, v_i_745_, v___x_751_);
v_i_745_ = v___x_753_;
v_bs_746_ = v___x_754_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__0_spec__0___boxed(lean_object* v_sz_756_, lean_object* v_i_757_, lean_object* v_bs_758_){
_start:
{
size_t v_sz_boxed_759_; size_t v_i_boxed_760_; lean_object* v_res_761_; 
v_sz_boxed_759_ = lean_unbox_usize(v_sz_756_);
lean_dec(v_sz_756_);
v_i_boxed_760_ = lean_unbox_usize(v_i_757_);
lean_dec(v_i_757_);
v_res_761_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__0_spec__0(v_sz_boxed_759_, v_i_boxed_760_, v_bs_758_);
return v_res_761_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__0(lean_object* v_a_762_){
_start:
{
size_t v_sz_763_; size_t v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; 
v_sz_763_ = lean_array_size(v_a_762_);
v___x_764_ = ((size_t)0ULL);
v___x_765_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__0_spec__0(v_sz_763_, v___x_764_, v_a_762_);
v___x_766_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_766_, 0, v___x_765_);
return v___x_766_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1_spec__2(size_t v_sz_767_, size_t v_i_768_, lean_object* v_bs_769_){
_start:
{
uint8_t v___x_770_; 
v___x_770_ = lean_usize_dec_lt(v_i_768_, v_sz_767_);
if (v___x_770_ == 0)
{
return v_bs_769_;
}
else
{
lean_object* v_v_771_; lean_object* v___x_772_; lean_object* v_bs_x27_773_; size_t v___x_774_; size_t v___x_775_; lean_object* v___x_776_; 
v_v_771_ = lean_array_uget(v_bs_769_, v_i_768_);
v___x_772_ = lean_unsigned_to_nat(0u);
v_bs_x27_773_ = lean_array_uset(v_bs_769_, v_i_768_, v___x_772_);
v___x_774_ = ((size_t)1ULL);
v___x_775_ = lean_usize_add(v_i_768_, v___x_774_);
v___x_776_ = lean_array_uset(v_bs_x27_773_, v_i_768_, v_v_771_);
v_i_768_ = v___x_775_;
v_bs_769_ = v___x_776_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1_spec__2___boxed(lean_object* v_sz_778_, lean_object* v_i_779_, lean_object* v_bs_780_){
_start:
{
size_t v_sz_boxed_781_; size_t v_i_boxed_782_; lean_object* v_res_783_; 
v_sz_boxed_781_ = lean_unbox_usize(v_sz_778_);
lean_dec(v_sz_778_);
v_i_boxed_782_ = lean_unbox_usize(v_i_779_);
lean_dec(v_i_779_);
v_res_783_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1_spec__2(v_sz_boxed_781_, v_i_boxed_782_, v_bs_780_);
return v_res_783_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1(lean_object* v_a_784_){
_start:
{
size_t v_sz_785_; size_t v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; 
v_sz_785_ = lean_array_size(v_a_784_);
v___x_786_ = ((size_t)0ULL);
v___x_787_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1_spec__2(v_sz_785_, v___x_786_, v_a_784_);
v___x_788_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_788_, 0, v___x_787_);
return v___x_788_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonProfileMeta_toJson(lean_object* v_x_789_){
_start:
{
double v_interval_790_; double v_startTime_791_; lean_object* v_categories_792_; lean_object* v_processType_793_; lean_object* v_product_794_; lean_object* v_preprocessedProfileVersion_795_; lean_object* v_markerSchema_796_; lean_object* v_sampleUnits_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; 
v_interval_790_ = lean_ctor_get_float(v_x_789_, sizeof(void*)*6);
v_startTime_791_ = lean_ctor_get_float(v_x_789_, sizeof(void*)*6 + 8);
v_categories_792_ = lean_ctor_get(v_x_789_, 0);
lean_inc_ref(v_categories_792_);
v_processType_793_ = lean_ctor_get(v_x_789_, 1);
lean_inc(v_processType_793_);
v_product_794_ = lean_ctor_get(v_x_789_, 2);
lean_inc_ref(v_product_794_);
v_preprocessedProfileVersion_795_ = lean_ctor_get(v_x_789_, 3);
lean_inc(v_preprocessedProfileVersion_795_);
v_markerSchema_796_ = lean_ctor_get(v_x_789_, 4);
lean_inc_ref(v_markerSchema_796_);
v_sampleUnits_797_ = lean_ctor_get(v_x_789_, 5);
lean_inc_ref(v_sampleUnits_797_);
lean_dec_ref(v_x_789_);
v___x_798_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__0));
v___x_799_ = l_Lean_Float_toJson(v_interval_790_);
v___x_800_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_800_, 0, v___x_798_);
lean_ctor_set(v___x_800_, 1, v___x_799_);
v___x_801_ = lean_box(0);
v___x_802_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_802_, 0, v___x_800_);
lean_ctor_set(v___x_802_, 1, v___x_801_);
v___x_803_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__9));
v___x_804_ = l_Lean_Float_toJson(v_startTime_791_);
v___x_805_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_805_, 0, v___x_803_);
lean_ctor_set(v___x_805_, 1, v___x_804_);
v___x_806_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_806_, 0, v___x_805_);
lean_ctor_set(v___x_806_, 1, v___x_801_);
v___x_807_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__14));
v___x_808_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__0(v_categories_792_);
v___x_809_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_809_, 0, v___x_807_);
lean_ctor_set(v___x_809_, 1, v___x_808_);
v___x_810_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_810_, 0, v___x_809_);
lean_ctor_set(v___x_810_, 1, v___x_801_);
v___x_811_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__19));
v___x_812_ = l_Lean_JsonNumber_fromNat(v_processType_793_);
v___x_813_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_813_, 0, v___x_812_);
v___x_814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_814_, 0, v___x_811_);
lean_ctor_set(v___x_814_, 1, v___x_813_);
v___x_815_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_815_, 0, v___x_814_);
lean_ctor_set(v___x_815_, 1, v___x_801_);
v___x_816_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__24));
v___x_817_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_817_, 0, v_product_794_);
v___x_818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_818_, 0, v___x_816_);
lean_ctor_set(v___x_818_, 1, v___x_817_);
v___x_819_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_819_, 0, v___x_818_);
lean_ctor_set(v___x_819_, 1, v___x_801_);
v___x_820_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__29));
v___x_821_ = l_Lean_JsonNumber_fromNat(v_preprocessedProfileVersion_795_);
v___x_822_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_822_, 0, v___x_821_);
v___x_823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_823_, 0, v___x_820_);
lean_ctor_set(v___x_823_, 1, v___x_822_);
v___x_824_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_824_, 0, v___x_823_);
lean_ctor_set(v___x_824_, 1, v___x_801_);
v___x_825_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__34));
v___x_826_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1(v_markerSchema_796_);
v___x_827_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_827_, 0, v___x_825_);
lean_ctor_set(v___x_827_, 1, v___x_826_);
v___x_828_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_828_, 0, v___x_827_);
lean_ctor_set(v___x_828_, 1, v___x_801_);
v___x_829_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__39));
v___x_830_ = l_Lean_Firefox_instToJsonSampleUnits_toJson(v_sampleUnits_797_);
lean_dec_ref(v_sampleUnits_797_);
v___x_831_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_831_, 0, v___x_829_);
lean_ctor_set(v___x_831_, 1, v___x_830_);
v___x_832_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_832_, 0, v___x_831_);
lean_ctor_set(v___x_832_, 1, v___x_801_);
v___x_833_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_833_, 0, v___x_832_);
lean_ctor_set(v___x_833_, 1, v___x_801_);
v___x_834_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_834_, 0, v___x_828_);
lean_ctor_set(v___x_834_, 1, v___x_833_);
v___x_835_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_835_, 0, v___x_824_);
lean_ctor_set(v___x_835_, 1, v___x_834_);
v___x_836_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_836_, 0, v___x_819_);
lean_ctor_set(v___x_836_, 1, v___x_835_);
v___x_837_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_837_, 0, v___x_815_);
lean_ctor_set(v___x_837_, 1, v___x_836_);
v___x_838_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_838_, 0, v___x_810_);
lean_ctor_set(v___x_838_, 1, v___x_837_);
v___x_839_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_839_, 0, v___x_806_);
lean_ctor_set(v___x_839_, 1, v___x_838_);
v___x_840_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_840_, 0, v___x_802_);
lean_ctor_set(v___x_840_, 1, v___x_839_);
v___x_841_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_842_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_840_, v___x_841_);
v___x_843_ = l_Lean_Json_mkObj(v___x_842_);
lean_dec(v___x_842_);
return v___x_843_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0_spec__0_spec__1(size_t v_sz_846_, size_t v_i_847_, lean_object* v_bs_848_){
_start:
{
uint8_t v___x_849_; 
v___x_849_ = lean_usize_dec_lt(v_i_847_, v_sz_846_);
if (v___x_849_ == 0)
{
lean_object* v___x_850_; 
v___x_850_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_850_, 0, v_bs_848_);
return v___x_850_;
}
else
{
lean_object* v_v_851_; lean_object* v___x_852_; 
v_v_851_ = lean_array_uget_borrowed(v_bs_848_, v_i_847_);
lean_inc(v_v_851_);
v___x_852_ = l_Lean_Json_getNat_x3f(v_v_851_);
if (lean_ptr_tag(v___x_852_) == 0)
{
lean_object* v_a_853_; lean_object* v___x_855_; uint8_t v_isShared_856_; uint8_t v_isSharedCheck_860_; 
lean_dec_ref(v_bs_848_);
v_a_853_ = lean_ctor_get(v___x_852_, 0);
v_isSharedCheck_860_ = !lean_is_exclusive(v___x_852_);
if (v_isSharedCheck_860_ == 0)
{
v___x_855_ = v___x_852_;
v_isShared_856_ = v_isSharedCheck_860_;
goto v_resetjp_854_;
}
else
{
lean_inc(v_a_853_);
lean_dec(v___x_852_);
v___x_855_ = lean_box(0);
v_isShared_856_ = v_isSharedCheck_860_;
goto v_resetjp_854_;
}
v_resetjp_854_:
{
lean_object* v___x_858_; 
if (v_isShared_856_ == 0)
{
v___x_858_ = v___x_855_;
goto v_reusejp_857_;
}
else
{
lean_object* v_reuseFailAlloc_859_; 
v_reuseFailAlloc_859_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_859_, 0, v_a_853_);
v___x_858_ = v_reuseFailAlloc_859_;
goto v_reusejp_857_;
}
v_reusejp_857_:
{
return v___x_858_;
}
}
}
else
{
lean_object* v_a_861_; lean_object* v___x_862_; lean_object* v_bs_x27_863_; size_t v___x_864_; size_t v___x_865_; lean_object* v___x_866_; 
v_a_861_ = lean_ctor_get(v___x_852_, 0);
lean_inc(v_a_861_);
lean_dec_ref_known(v___x_852_, 1);
v___x_862_ = lean_unsigned_to_nat(0u);
v_bs_x27_863_ = lean_array_uset(v_bs_848_, v_i_847_, v___x_862_);
v___x_864_ = ((size_t)1ULL);
v___x_865_ = lean_usize_add(v_i_847_, v___x_864_);
v___x_866_ = lean_array_uset(v_bs_x27_863_, v_i_847_, v_a_861_);
v_i_847_ = v___x_865_;
v_bs_848_ = v___x_866_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0_spec__0_spec__1___boxed(lean_object* v_sz_868_, lean_object* v_i_869_, lean_object* v_bs_870_){
_start:
{
size_t v_sz_boxed_871_; size_t v_i_boxed_872_; lean_object* v_res_873_; 
v_sz_boxed_871_ = lean_unbox_usize(v_sz_868_);
lean_dec(v_sz_868_);
v_i_boxed_872_ = lean_unbox_usize(v_i_869_);
lean_dec(v_i_869_);
v_res_873_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0_spec__0_spec__1(v_sz_boxed_871_, v_i_boxed_872_, v_bs_870_);
return v_res_873_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0_spec__0(lean_object* v_x_874_){
_start:
{
if (lean_obj_tag(v_x_874_) == 4)
{
lean_object* v_elems_875_; size_t v_sz_876_; size_t v___x_877_; lean_object* v___x_878_; 
v_elems_875_ = lean_ctor_get(v_x_874_, 0);
lean_inc_ref(v_elems_875_);
lean_dec_ref_known(v_x_874_, 1);
v_sz_876_ = lean_array_size(v_elems_875_);
v___x_877_ = ((size_t)0ULL);
v___x_878_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0_spec__0_spec__1(v_sz_876_, v___x_877_, v_elems_875_);
return v___x_878_;
}
else
{
lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; 
v___x_879_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_880_ = lean_unsigned_to_nat(80u);
v___x_881_ = l_Lean_Json_pretty(v_x_874_, v___x_880_);
v___x_882_ = lean_string_append(v___x_879_, v___x_881_);
lean_dec_ref(v___x_881_);
v___x_883_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_884_ = lean_string_append(v___x_882_, v___x_883_);
v___x_885_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_885_, 0, v___x_884_);
return v___x_885_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(lean_object* v_j_886_, lean_object* v_k_887_){
_start:
{
lean_object* v___x_888_; lean_object* v___x_889_; 
v___x_888_ = l_Lean_Json_getObjValD(v_j_886_, v_k_887_);
v___x_889_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0_spec__0(v___x_888_);
return v___x_889_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0___boxed(lean_object* v_j_890_, lean_object* v_k_891_){
_start:
{
lean_object* v_res_892_; 
v_res_892_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(v_j_890_, v_k_891_);
lean_dec_ref(v_k_891_);
return v_res_892_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__4(lean_object* v_x_895_){
_start:
{
if (lean_obj_tag(v_x_895_) == 0)
{
lean_object* v___x_896_; 
v___x_896_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__4___closed__0));
return v___x_896_;
}
else
{
lean_object* v___x_897_; 
v___x_897_ = l_Lean_Json_getNat_x3f(v_x_895_);
if (lean_ptr_tag(v___x_897_) == 0)
{
lean_object* v_a_898_; lean_object* v___x_900_; uint8_t v_isShared_901_; uint8_t v_isSharedCheck_905_; 
v_a_898_ = lean_ctor_get(v___x_897_, 0);
v_isSharedCheck_905_ = !lean_is_exclusive(v___x_897_);
if (v_isSharedCheck_905_ == 0)
{
v___x_900_ = v___x_897_;
v_isShared_901_ = v_isSharedCheck_905_;
goto v_resetjp_899_;
}
else
{
lean_inc(v_a_898_);
lean_dec(v___x_897_);
v___x_900_ = lean_box(0);
v_isShared_901_ = v_isSharedCheck_905_;
goto v_resetjp_899_;
}
v_resetjp_899_:
{
lean_object* v___x_903_; 
if (v_isShared_901_ == 0)
{
v___x_903_ = v___x_900_;
goto v_reusejp_902_;
}
else
{
lean_object* v_reuseFailAlloc_904_; 
v_reuseFailAlloc_904_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_904_, 0, v_a_898_);
v___x_903_ = v_reuseFailAlloc_904_;
goto v_reusejp_902_;
}
v_reusejp_902_:
{
return v___x_903_;
}
}
}
else
{
lean_object* v_a_906_; lean_object* v___x_908_; uint8_t v_isShared_909_; uint8_t v_isSharedCheck_914_; 
v_a_906_ = lean_ctor_get(v___x_897_, 0);
v_isSharedCheck_914_ = !lean_is_exclusive(v___x_897_);
if (v_isSharedCheck_914_ == 0)
{
v___x_908_ = v___x_897_;
v_isShared_909_ = v_isSharedCheck_914_;
goto v_resetjp_907_;
}
else
{
lean_inc(v_a_906_);
lean_dec(v___x_897_);
v___x_908_ = lean_box(0);
v_isShared_909_ = v_isSharedCheck_914_;
goto v_resetjp_907_;
}
v_resetjp_907_:
{
lean_object* v___x_910_; lean_object* v___x_912_; 
v___x_910_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_910_, 0, v_a_906_);
if (v_isShared_909_ == 0)
{
lean_ctor_set(v___x_908_, 0, v___x_910_);
v___x_912_ = v___x_908_;
goto v_reusejp_911_;
}
else
{
lean_object* v_reuseFailAlloc_913_; 
v_reuseFailAlloc_913_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_913_, 0, v___x_910_);
v___x_912_ = v_reuseFailAlloc_913_;
goto v_reusejp_911_;
}
v_reusejp_911_:
{
return v___x_912_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__5(size_t v_sz_915_, size_t v_i_916_, lean_object* v_bs_917_){
_start:
{
uint8_t v___x_918_; 
v___x_918_ = lean_usize_dec_lt(v_i_916_, v_sz_915_);
if (v___x_918_ == 0)
{
lean_object* v___x_919_; 
v___x_919_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_919_, 0, v_bs_917_);
return v___x_919_;
}
else
{
lean_object* v_v_920_; lean_object* v___x_921_; 
v_v_920_ = lean_array_uget_borrowed(v_bs_917_, v_i_916_);
lean_inc(v_v_920_);
v___x_921_ = l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__4(v_v_920_);
if (lean_ptr_tag(v___x_921_) == 0)
{
lean_object* v_a_922_; lean_object* v___x_924_; uint8_t v_isShared_925_; uint8_t v_isSharedCheck_929_; 
lean_dec_ref(v_bs_917_);
v_a_922_ = lean_ctor_get(v___x_921_, 0);
v_isSharedCheck_929_ = !lean_is_exclusive(v___x_921_);
if (v_isSharedCheck_929_ == 0)
{
v___x_924_ = v___x_921_;
v_isShared_925_ = v_isSharedCheck_929_;
goto v_resetjp_923_;
}
else
{
lean_inc(v_a_922_);
lean_dec(v___x_921_);
v___x_924_ = lean_box(0);
v_isShared_925_ = v_isSharedCheck_929_;
goto v_resetjp_923_;
}
v_resetjp_923_:
{
lean_object* v___x_927_; 
if (v_isShared_925_ == 0)
{
v___x_927_ = v___x_924_;
goto v_reusejp_926_;
}
else
{
lean_object* v_reuseFailAlloc_928_; 
v_reuseFailAlloc_928_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_928_, 0, v_a_922_);
v___x_927_ = v_reuseFailAlloc_928_;
goto v_reusejp_926_;
}
v_reusejp_926_:
{
return v___x_927_;
}
}
}
else
{
lean_object* v_a_930_; lean_object* v___x_931_; lean_object* v_bs_x27_932_; size_t v___x_933_; size_t v___x_934_; lean_object* v___x_935_; 
v_a_930_ = lean_ctor_get(v___x_921_, 0);
lean_inc(v_a_930_);
lean_dec_ref_known(v___x_921_, 1);
v___x_931_ = lean_unsigned_to_nat(0u);
v_bs_x27_932_ = lean_array_uset(v_bs_917_, v_i_916_, v___x_931_);
v___x_933_ = ((size_t)1ULL);
v___x_934_ = lean_usize_add(v_i_916_, v___x_933_);
v___x_935_ = lean_array_uset(v_bs_x27_932_, v_i_916_, v_a_930_);
v_i_916_ = v___x_934_;
v_bs_917_ = v___x_935_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__5___boxed(lean_object* v_sz_937_, lean_object* v_i_938_, lean_object* v_bs_939_){
_start:
{
size_t v_sz_boxed_940_; size_t v_i_boxed_941_; lean_object* v_res_942_; 
v_sz_boxed_940_ = lean_unbox_usize(v_sz_937_);
lean_dec(v_sz_937_);
v_i_boxed_941_ = lean_unbox_usize(v_i_938_);
lean_dec(v_i_938_);
v_res_942_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__5(v_sz_boxed_940_, v_i_boxed_941_, v_bs_939_);
return v_res_942_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2(lean_object* v_x_943_){
_start:
{
if (lean_obj_tag(v_x_943_) == 4)
{
lean_object* v_elems_944_; size_t v_sz_945_; size_t v___x_946_; lean_object* v___x_947_; 
v_elems_944_ = lean_ctor_get(v_x_943_, 0);
lean_inc_ref(v_elems_944_);
lean_dec_ref_known(v_x_943_, 1);
v_sz_945_ = lean_array_size(v_elems_944_);
v___x_946_ = ((size_t)0ULL);
v___x_947_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__5(v_sz_945_, v___x_946_, v_elems_944_);
return v___x_947_;
}
else
{
lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; 
v___x_948_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_949_ = lean_unsigned_to_nat(80u);
v___x_950_ = l_Lean_Json_pretty(v_x_943_, v___x_949_);
v___x_951_ = lean_string_append(v___x_948_, v___x_950_);
lean_dec_ref(v___x_950_);
v___x_952_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_953_ = lean_string_append(v___x_951_, v___x_952_);
v___x_954_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_954_, 0, v___x_953_);
return v___x_954_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(lean_object* v_j_955_, lean_object* v_k_956_){
_start:
{
lean_object* v___x_957_; lean_object* v___x_958_; 
v___x_957_ = l_Lean_Json_getObjValD(v_j_955_, v_k_956_);
v___x_958_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2(v___x_957_);
return v___x_958_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1___boxed(lean_object* v_j_959_, lean_object* v_k_960_){
_start:
{
lean_object* v_res_961_; 
v_res_961_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(v_j_959_, v_k_960_);
lean_dec_ref(v_k_960_);
return v_res_961_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__3(void){
_start:
{
uint8_t v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; 
v___x_968_ = 1;
v___x_969_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__2));
v___x_970_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_969_, v___x_968_);
return v___x_970_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4(void){
_start:
{
lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; 
v___x_971_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_972_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__3);
v___x_973_ = lean_string_append(v___x_972_, v___x_971_);
return v___x_973_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__6(void){
_start:
{
uint8_t v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; 
v___x_976_ = 1;
v___x_977_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__5));
v___x_978_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_977_, v___x_976_);
return v___x_978_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__7(void){
_start:
{
lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; 
v___x_979_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__6, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__6);
v___x_980_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4);
v___x_981_ = lean_string_append(v___x_980_, v___x_979_);
return v___x_981_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__8(void){
_start:
{
lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; 
v___x_982_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_983_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__7, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__7);
v___x_984_ = lean_string_append(v___x_983_, v___x_982_);
return v___x_984_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__11(void){
_start:
{
uint8_t v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; 
v___x_988_ = 1;
v___x_989_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__10));
v___x_990_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_989_, v___x_988_);
return v___x_990_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__12(void){
_start:
{
lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; 
v___x_991_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__11, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__11_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__11);
v___x_992_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4);
v___x_993_ = lean_string_append(v___x_992_, v___x_991_);
return v___x_993_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__13(void){
_start:
{
lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; 
v___x_994_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_995_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__12, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__12_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__12);
v___x_996_ = lean_string_append(v___x_995_, v___x_994_);
return v___x_996_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__16(void){
_start:
{
uint8_t v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; 
v___x_1000_ = 1;
v___x_1001_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__15));
v___x_1002_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1001_, v___x_1000_);
return v___x_1002_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__17(void){
_start:
{
lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; 
v___x_1003_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__16, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__16_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__16);
v___x_1004_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4);
v___x_1005_ = lean_string_append(v___x_1004_, v___x_1003_);
return v___x_1005_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__18(void){
_start:
{
lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; 
v___x_1006_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1007_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__17, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__17_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__17);
v___x_1008_ = lean_string_append(v___x_1007_, v___x_1006_);
return v___x_1008_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__21(void){
_start:
{
uint8_t v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; 
v___x_1012_ = 1;
v___x_1013_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__20));
v___x_1014_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1013_, v___x_1012_);
return v___x_1014_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__22(void){
_start:
{
lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; 
v___x_1015_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__21, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__21_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__21);
v___x_1016_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4);
v___x_1017_ = lean_string_append(v___x_1016_, v___x_1015_);
return v___x_1017_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__23(void){
_start:
{
lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; 
v___x_1018_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1019_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__22, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__22_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__22);
v___x_1020_ = lean_string_append(v___x_1019_, v___x_1018_);
return v___x_1020_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26(void){
_start:
{
uint8_t v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; 
v___x_1024_ = 1;
v___x_1025_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__25));
v___x_1026_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1025_, v___x_1024_);
return v___x_1026_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__27(void){
_start:
{
lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; 
v___x_1027_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26);
v___x_1028_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4);
v___x_1029_ = lean_string_append(v___x_1028_, v___x_1027_);
return v___x_1029_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__28(void){
_start:
{
lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; 
v___x_1030_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1031_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__27, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__27_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__27);
v___x_1032_ = lean_string_append(v___x_1031_, v___x_1030_);
return v___x_1032_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson(lean_object* v_json_1033_){
_start:
{
lean_object* v___x_1034_; lean_object* v___x_1035_; 
v___x_1034_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__0));
lean_inc(v_json_1033_);
v___x_1035_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(v_json_1033_, v___x_1034_);
if (lean_ptr_tag(v___x_1035_) == 0)
{
lean_object* v_a_1036_; lean_object* v___x_1038_; uint8_t v_isShared_1039_; uint8_t v_isSharedCheck_1045_; 
lean_dec(v_json_1033_);
v_a_1036_ = lean_ctor_get(v___x_1035_, 0);
v_isSharedCheck_1045_ = !lean_is_exclusive(v___x_1035_);
if (v_isSharedCheck_1045_ == 0)
{
v___x_1038_ = v___x_1035_;
v_isShared_1039_ = v_isSharedCheck_1045_;
goto v_resetjp_1037_;
}
else
{
lean_inc(v_a_1036_);
lean_dec(v___x_1035_);
v___x_1038_ = lean_box(0);
v_isShared_1039_ = v_isSharedCheck_1045_;
goto v_resetjp_1037_;
}
v_resetjp_1037_:
{
lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1043_; 
v___x_1040_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__8, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__8_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__8);
v___x_1041_ = lean_string_append(v___x_1040_, v_a_1036_);
lean_dec(v_a_1036_);
if (v_isShared_1039_ == 0)
{
lean_ctor_set(v___x_1038_, 0, v___x_1041_);
v___x_1043_ = v___x_1038_;
goto v_reusejp_1042_;
}
else
{
lean_object* v_reuseFailAlloc_1044_; 
v_reuseFailAlloc_1044_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1044_, 0, v___x_1041_);
v___x_1043_ = v_reuseFailAlloc_1044_;
goto v_reusejp_1042_;
}
v_reusejp_1042_:
{
return v___x_1043_;
}
}
}
else
{
lean_object* v_a_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; 
v_a_1046_ = lean_ctor_get(v___x_1035_, 0);
lean_inc(v_a_1046_);
lean_dec_ref_known(v___x_1035_, 1);
v___x_1047_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__9));
lean_inc(v_json_1033_);
v___x_1048_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(v_json_1033_, v___x_1047_);
if (lean_ptr_tag(v___x_1048_) == 0)
{
lean_object* v_a_1049_; lean_object* v___x_1051_; uint8_t v_isShared_1052_; uint8_t v_isSharedCheck_1058_; 
lean_dec(v_a_1046_);
lean_dec(v_json_1033_);
v_a_1049_ = lean_ctor_get(v___x_1048_, 0);
v_isSharedCheck_1058_ = !lean_is_exclusive(v___x_1048_);
if (v_isSharedCheck_1058_ == 0)
{
v___x_1051_ = v___x_1048_;
v_isShared_1052_ = v_isSharedCheck_1058_;
goto v_resetjp_1050_;
}
else
{
lean_inc(v_a_1049_);
lean_dec(v___x_1048_);
v___x_1051_ = lean_box(0);
v_isShared_1052_ = v_isSharedCheck_1058_;
goto v_resetjp_1050_;
}
v_resetjp_1050_:
{
lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1056_; 
v___x_1053_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__13, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__13_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__13);
v___x_1054_ = lean_string_append(v___x_1053_, v_a_1049_);
lean_dec(v_a_1049_);
if (v_isShared_1052_ == 0)
{
lean_ctor_set(v___x_1051_, 0, v___x_1054_);
v___x_1056_ = v___x_1051_;
goto v_reusejp_1055_;
}
else
{
lean_object* v_reuseFailAlloc_1057_; 
v_reuseFailAlloc_1057_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1057_, 0, v___x_1054_);
v___x_1056_ = v_reuseFailAlloc_1057_;
goto v_reusejp_1055_;
}
v_reusejp_1055_:
{
return v___x_1056_;
}
}
}
else
{
lean_object* v_a_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; 
v_a_1059_ = lean_ctor_get(v___x_1048_, 0);
lean_inc(v_a_1059_);
lean_dec_ref_known(v___x_1048_, 1);
v___x_1060_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__14));
lean_inc(v_json_1033_);
v___x_1061_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(v_json_1033_, v___x_1060_);
if (lean_ptr_tag(v___x_1061_) == 0)
{
lean_object* v_a_1062_; lean_object* v___x_1064_; uint8_t v_isShared_1065_; uint8_t v_isSharedCheck_1071_; 
lean_dec(v_a_1059_);
lean_dec(v_a_1046_);
lean_dec(v_json_1033_);
v_a_1062_ = lean_ctor_get(v___x_1061_, 0);
v_isSharedCheck_1071_ = !lean_is_exclusive(v___x_1061_);
if (v_isSharedCheck_1071_ == 0)
{
v___x_1064_ = v___x_1061_;
v_isShared_1065_ = v_isSharedCheck_1071_;
goto v_resetjp_1063_;
}
else
{
lean_inc(v_a_1062_);
lean_dec(v___x_1061_);
v___x_1064_ = lean_box(0);
v_isShared_1065_ = v_isSharedCheck_1071_;
goto v_resetjp_1063_;
}
v_resetjp_1063_:
{
lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1069_; 
v___x_1066_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__18, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__18_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__18);
v___x_1067_ = lean_string_append(v___x_1066_, v_a_1062_);
lean_dec(v_a_1062_);
if (v_isShared_1065_ == 0)
{
lean_ctor_set(v___x_1064_, 0, v___x_1067_);
v___x_1069_ = v___x_1064_;
goto v_reusejp_1068_;
}
else
{
lean_object* v_reuseFailAlloc_1070_; 
v_reuseFailAlloc_1070_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1070_, 0, v___x_1067_);
v___x_1069_ = v_reuseFailAlloc_1070_;
goto v_reusejp_1068_;
}
v_reusejp_1068_:
{
return v___x_1069_;
}
}
}
else
{
lean_object* v_a_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; 
v_a_1072_ = lean_ctor_get(v___x_1061_, 0);
lean_inc(v_a_1072_);
lean_dec_ref_known(v___x_1061_, 1);
v___x_1073_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__19));
lean_inc(v_json_1033_);
v___x_1074_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(v_json_1033_, v___x_1073_);
if (lean_ptr_tag(v___x_1074_) == 0)
{
lean_object* v_a_1075_; lean_object* v___x_1077_; uint8_t v_isShared_1078_; uint8_t v_isSharedCheck_1084_; 
lean_dec(v_a_1072_);
lean_dec(v_a_1059_);
lean_dec(v_a_1046_);
lean_dec(v_json_1033_);
v_a_1075_ = lean_ctor_get(v___x_1074_, 0);
v_isSharedCheck_1084_ = !lean_is_exclusive(v___x_1074_);
if (v_isSharedCheck_1084_ == 0)
{
v___x_1077_ = v___x_1074_;
v_isShared_1078_ = v_isSharedCheck_1084_;
goto v_resetjp_1076_;
}
else
{
lean_inc(v_a_1075_);
lean_dec(v___x_1074_);
v___x_1077_ = lean_box(0);
v_isShared_1078_ = v_isSharedCheck_1084_;
goto v_resetjp_1076_;
}
v_resetjp_1076_:
{
lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1082_; 
v___x_1079_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__23, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__23_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__23);
v___x_1080_ = lean_string_append(v___x_1079_, v_a_1075_);
lean_dec(v_a_1075_);
if (v_isShared_1078_ == 0)
{
lean_ctor_set(v___x_1077_, 0, v___x_1080_);
v___x_1082_ = v___x_1077_;
goto v_reusejp_1081_;
}
else
{
lean_object* v_reuseFailAlloc_1083_; 
v_reuseFailAlloc_1083_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1083_, 0, v___x_1080_);
v___x_1082_ = v_reuseFailAlloc_1083_;
goto v_reusejp_1081_;
}
v_reusejp_1081_:
{
return v___x_1082_;
}
}
}
else
{
lean_object* v_a_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; 
v_a_1085_ = lean_ctor_get(v___x_1074_, 0);
lean_inc(v_a_1085_);
lean_dec_ref_known(v___x_1074_, 1);
v___x_1086_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_1087_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(v_json_1033_, v___x_1086_);
if (lean_ptr_tag(v___x_1087_) == 0)
{
lean_object* v_a_1088_; lean_object* v___x_1090_; uint8_t v_isShared_1091_; uint8_t v_isSharedCheck_1097_; 
lean_dec(v_a_1085_);
lean_dec(v_a_1072_);
lean_dec(v_a_1059_);
lean_dec(v_a_1046_);
v_a_1088_ = lean_ctor_get(v___x_1087_, 0);
v_isSharedCheck_1097_ = !lean_is_exclusive(v___x_1087_);
if (v_isSharedCheck_1097_ == 0)
{
v___x_1090_ = v___x_1087_;
v_isShared_1091_ = v_isSharedCheck_1097_;
goto v_resetjp_1089_;
}
else
{
lean_inc(v_a_1088_);
lean_dec(v___x_1087_);
v___x_1090_ = lean_box(0);
v_isShared_1091_ = v_isSharedCheck_1097_;
goto v_resetjp_1089_;
}
v_resetjp_1089_:
{
lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1095_; 
v___x_1092_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__28, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__28_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__28);
v___x_1093_ = lean_string_append(v___x_1092_, v_a_1088_);
lean_dec(v_a_1088_);
if (v_isShared_1091_ == 0)
{
lean_ctor_set(v___x_1090_, 0, v___x_1093_);
v___x_1095_ = v___x_1090_;
goto v_reusejp_1094_;
}
else
{
lean_object* v_reuseFailAlloc_1096_; 
v_reuseFailAlloc_1096_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1096_, 0, v___x_1093_);
v___x_1095_ = v_reuseFailAlloc_1096_;
goto v_reusejp_1094_;
}
v_reusejp_1094_:
{
return v___x_1095_;
}
}
}
else
{
lean_object* v_a_1098_; lean_object* v___x_1100_; uint8_t v_isShared_1101_; uint8_t v_isSharedCheck_1106_; 
v_a_1098_ = lean_ctor_get(v___x_1087_, 0);
v_isSharedCheck_1106_ = !lean_is_exclusive(v___x_1087_);
if (v_isSharedCheck_1106_ == 0)
{
v___x_1100_ = v___x_1087_;
v_isShared_1101_ = v_isSharedCheck_1106_;
goto v_resetjp_1099_;
}
else
{
lean_inc(v_a_1098_);
lean_dec(v___x_1087_);
v___x_1100_ = lean_box(0);
v_isShared_1101_ = v_isSharedCheck_1106_;
goto v_resetjp_1099_;
}
v_resetjp_1099_:
{
lean_object* v___x_1102_; lean_object* v___x_1104_; 
v___x_1102_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1102_, 0, v_a_1046_);
lean_ctor_set(v___x_1102_, 1, v_a_1059_);
lean_ctor_set(v___x_1102_, 2, v_a_1072_);
lean_ctor_set(v___x_1102_, 3, v_a_1085_);
lean_ctor_set(v___x_1102_, 4, v_a_1098_);
if (v_isShared_1101_ == 0)
{
lean_ctor_set(v___x_1100_, 0, v___x_1102_);
v___x_1104_ = v___x_1100_;
goto v_reusejp_1103_;
}
else
{
lean_object* v_reuseFailAlloc_1105_; 
v_reuseFailAlloc_1105_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1105_, 0, v___x_1102_);
v___x_1104_ = v_reuseFailAlloc_1105_;
goto v_reusejp_1103_;
}
v_reusejp_1103_:
{
return v___x_1104_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1_spec__2(lean_object* v_x_1109_){
_start:
{
if (!lean_is_scalar(v_x_1109_))
{
lean_object* v_val_1111_; lean_object* v___x_1113_; uint8_t v_isShared_1114_; uint8_t v_isSharedCheck_1119_; 
v_val_1111_ = lean_ctor_get(v_x_1109_, 0);
v_isSharedCheck_1119_ = !lean_is_exclusive(v_x_1109_);
if (v_isSharedCheck_1119_ == 0)
{
v___x_1113_ = v_x_1109_;
v_isShared_1114_ = v_isSharedCheck_1119_;
goto v_resetjp_1112_;
}
else
{
lean_inc(v_val_1111_);
lean_dec(v_x_1109_);
v___x_1113_ = lean_box(0);
v_isShared_1114_ = v_isSharedCheck_1119_;
goto v_resetjp_1112_;
}
v_resetjp_1112_:
{
lean_object* v___x_1115_; lean_object* v___x_1117_; 
v___x_1115_ = l_Lean_JsonNumber_fromNat(v_val_1111_);
if (v_isShared_1114_ == 0)
{
lean_ctor_set_tag(v___x_1113_, 2);
lean_ctor_set(v___x_1113_, 0, v___x_1115_);
v___x_1117_ = v___x_1113_;
goto v_reusejp_1116_;
}
else
{
lean_object* v_reuseFailAlloc_1118_; 
v_reuseFailAlloc_1118_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1118_, 0, v___x_1115_);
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
lean_object* v___x_1110_; 
v___x_1110_ = lean_box(0);
return v___x_1110_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1_spec__3(size_t v_sz_1120_, size_t v_i_1121_, lean_object* v_bs_1122_){
_start:
{
uint8_t v___x_1123_; 
v___x_1123_ = lean_usize_dec_lt(v_i_1121_, v_sz_1120_);
if (v___x_1123_ == 0)
{
return v_bs_1122_;
}
else
{
lean_object* v_v_1124_; lean_object* v___x_1125_; lean_object* v_bs_x27_1126_; lean_object* v___x_1127_; size_t v___x_1128_; size_t v___x_1129_; lean_object* v___x_1130_; 
v_v_1124_ = lean_array_uget(v_bs_1122_, v_i_1121_);
v___x_1125_ = lean_unsigned_to_nat(0u);
v_bs_x27_1126_ = lean_array_uset(v_bs_1122_, v_i_1121_, v___x_1125_);
v___x_1127_ = l_Lean_Option_toJson___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1_spec__2(v_v_1124_);
v___x_1128_ = ((size_t)1ULL);
v___x_1129_ = lean_usize_add(v_i_1121_, v___x_1128_);
v___x_1130_ = lean_array_uset(v_bs_x27_1126_, v_i_1121_, v___x_1127_);
v_i_1121_ = v___x_1129_;
v_bs_1122_ = v___x_1130_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1_spec__3___boxed(lean_object* v_sz_1132_, lean_object* v_i_1133_, lean_object* v_bs_1134_){
_start:
{
size_t v_sz_boxed_1135_; size_t v_i_boxed_1136_; lean_object* v_res_1137_; 
v_sz_boxed_1135_ = lean_unbox_usize(v_sz_1132_);
lean_dec(v_sz_1132_);
v_i_boxed_1136_ = lean_unbox_usize(v_i_1133_);
lean_dec(v_i_1133_);
v_res_1137_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1_spec__3(v_sz_boxed_1135_, v_i_boxed_1136_, v_bs_1134_);
return v_res_1137_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(lean_object* v_a_1138_){
_start:
{
size_t v_sz_1139_; size_t v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; 
v_sz_1139_ = lean_array_size(v_a_1138_);
v___x_1140_ = ((size_t)0ULL);
v___x_1141_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1_spec__3(v_sz_1139_, v___x_1140_, v_a_1138_);
v___x_1142_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1142_, 0, v___x_1141_);
return v___x_1142_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0_spec__0(size_t v_sz_1143_, size_t v_i_1144_, lean_object* v_bs_1145_){
_start:
{
uint8_t v___x_1146_; 
v___x_1146_ = lean_usize_dec_lt(v_i_1144_, v_sz_1143_);
if (v___x_1146_ == 0)
{
return v_bs_1145_;
}
else
{
lean_object* v_v_1147_; lean_object* v___x_1148_; lean_object* v_bs_x27_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; size_t v___x_1152_; size_t v___x_1153_; lean_object* v___x_1154_; 
v_v_1147_ = lean_array_uget(v_bs_1145_, v_i_1144_);
v___x_1148_ = lean_unsigned_to_nat(0u);
v_bs_x27_1149_ = lean_array_uset(v_bs_1145_, v_i_1144_, v___x_1148_);
v___x_1150_ = l_Lean_JsonNumber_fromNat(v_v_1147_);
v___x_1151_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1151_, 0, v___x_1150_);
v___x_1152_ = ((size_t)1ULL);
v___x_1153_ = lean_usize_add(v_i_1144_, v___x_1152_);
v___x_1154_ = lean_array_uset(v_bs_x27_1149_, v_i_1144_, v___x_1151_);
v_i_1144_ = v___x_1153_;
v_bs_1145_ = v___x_1154_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0_spec__0___boxed(lean_object* v_sz_1156_, lean_object* v_i_1157_, lean_object* v_bs_1158_){
_start:
{
size_t v_sz_boxed_1159_; size_t v_i_boxed_1160_; lean_object* v_res_1161_; 
v_sz_boxed_1159_ = lean_unbox_usize(v_sz_1156_);
lean_dec(v_sz_1156_);
v_i_boxed_1160_ = lean_unbox_usize(v_i_1157_);
lean_dec(v_i_1157_);
v_res_1161_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0_spec__0(v_sz_boxed_1159_, v_i_boxed_1160_, v_bs_1158_);
return v_res_1161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(lean_object* v_a_1162_){
_start:
{
size_t v_sz_1163_; size_t v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; 
v_sz_1163_ = lean_array_size(v_a_1162_);
v___x_1164_ = ((size_t)0ULL);
v___x_1165_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0_spec__0(v_sz_1163_, v___x_1164_, v_a_1162_);
v___x_1166_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1166_, 0, v___x_1165_);
return v___x_1166_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonStackTable_toJson(lean_object* v_x_1167_){
_start:
{
lean_object* v_frame_1168_; lean_object* v_category_1169_; lean_object* v_subcategory_1170_; lean_object* v_prefix_1171_; lean_object* v_length_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; lean_object* v___x_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; 
v_frame_1168_ = lean_ctor_get(v_x_1167_, 0);
lean_inc_ref(v_frame_1168_);
v_category_1169_ = lean_ctor_get(v_x_1167_, 1);
lean_inc_ref(v_category_1169_);
v_subcategory_1170_ = lean_ctor_get(v_x_1167_, 2);
lean_inc_ref(v_subcategory_1170_);
v_prefix_1171_ = lean_ctor_get(v_x_1167_, 3);
lean_inc_ref(v_prefix_1171_);
v_length_1172_ = lean_ctor_get(v_x_1167_, 4);
lean_inc(v_length_1172_);
lean_dec_ref(v_x_1167_);
v___x_1173_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__0));
v___x_1174_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(v_frame_1168_);
v___x_1175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1175_, 0, v___x_1173_);
lean_ctor_set(v___x_1175_, 1, v___x_1174_);
v___x_1176_ = lean_box(0);
v___x_1177_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1177_, 0, v___x_1175_);
lean_ctor_set(v___x_1177_, 1, v___x_1176_);
v___x_1178_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__9));
v___x_1179_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(v_category_1169_);
v___x_1180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1180_, 0, v___x_1178_);
lean_ctor_set(v___x_1180_, 1, v___x_1179_);
v___x_1181_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1181_, 0, v___x_1180_);
lean_ctor_set(v___x_1181_, 1, v___x_1176_);
v___x_1182_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__14));
v___x_1183_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(v_subcategory_1170_);
v___x_1184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1184_, 0, v___x_1182_);
lean_ctor_set(v___x_1184_, 1, v___x_1183_);
v___x_1185_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1185_, 0, v___x_1184_);
lean_ctor_set(v___x_1185_, 1, v___x_1176_);
v___x_1186_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__19));
v___x_1187_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(v_prefix_1171_);
v___x_1188_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1188_, 0, v___x_1186_);
lean_ctor_set(v___x_1188_, 1, v___x_1187_);
v___x_1189_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1189_, 0, v___x_1188_);
lean_ctor_set(v___x_1189_, 1, v___x_1176_);
v___x_1190_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_1191_ = l_Lean_JsonNumber_fromNat(v_length_1172_);
v___x_1192_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1192_, 0, v___x_1191_);
v___x_1193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1193_, 0, v___x_1190_);
lean_ctor_set(v___x_1193_, 1, v___x_1192_);
v___x_1194_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1194_, 0, v___x_1193_);
lean_ctor_set(v___x_1194_, 1, v___x_1176_);
v___x_1195_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1195_, 0, v___x_1194_);
lean_ctor_set(v___x_1195_, 1, v___x_1176_);
v___x_1196_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1196_, 0, v___x_1189_);
lean_ctor_set(v___x_1196_, 1, v___x_1195_);
v___x_1197_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1197_, 0, v___x_1185_);
lean_ctor_set(v___x_1197_, 1, v___x_1196_);
v___x_1198_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1198_, 0, v___x_1181_);
lean_ctor_set(v___x_1198_, 1, v___x_1197_);
v___x_1199_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1199_, 0, v___x_1177_);
lean_ctor_set(v___x_1199_, 1, v___x_1198_);
v___x_1200_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_1201_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_1199_, v___x_1200_);
v___x_1202_ = l_Lean_Json_mkObj(v___x_1201_);
lean_dec(v___x_1201_);
return v___x_1202_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0_spec__0_spec__1(size_t v_sz_1205_, size_t v_i_1206_, lean_object* v_bs_1207_){
_start:
{
uint8_t v___x_1208_; 
v___x_1208_ = lean_usize_dec_lt(v_i_1206_, v_sz_1205_);
if (v___x_1208_ == 0)
{
lean_object* v___x_1209_; 
v___x_1209_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1209_, 0, v_bs_1207_);
return v___x_1209_;
}
else
{
lean_object* v_v_1210_; lean_object* v___x_1211_; 
v_v_1210_ = lean_array_uget_borrowed(v_bs_1207_, v_i_1206_);
lean_inc(v_v_1210_);
v___x_1211_ = l_Lean_Float_fromJson_x3f(v_v_1210_);
if (lean_ptr_tag(v___x_1211_) == 0)
{
lean_object* v_a_1212_; lean_object* v___x_1214_; uint8_t v_isShared_1215_; uint8_t v_isSharedCheck_1219_; 
lean_dec_ref(v_bs_1207_);
v_a_1212_ = lean_ctor_get(v___x_1211_, 0);
v_isSharedCheck_1219_ = !lean_is_exclusive(v___x_1211_);
if (v_isSharedCheck_1219_ == 0)
{
v___x_1214_ = v___x_1211_;
v_isShared_1215_ = v_isSharedCheck_1219_;
goto v_resetjp_1213_;
}
else
{
lean_inc(v_a_1212_);
lean_dec(v___x_1211_);
v___x_1214_ = lean_box(0);
v_isShared_1215_ = v_isSharedCheck_1219_;
goto v_resetjp_1213_;
}
v_resetjp_1213_:
{
lean_object* v___x_1217_; 
if (v_isShared_1215_ == 0)
{
v___x_1217_ = v___x_1214_;
goto v_reusejp_1216_;
}
else
{
lean_object* v_reuseFailAlloc_1218_; 
v_reuseFailAlloc_1218_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1218_, 0, v_a_1212_);
v___x_1217_ = v_reuseFailAlloc_1218_;
goto v_reusejp_1216_;
}
v_reusejp_1216_:
{
return v___x_1217_;
}
}
}
else
{
lean_object* v_a_1220_; lean_object* v___x_1221_; lean_object* v_bs_x27_1222_; size_t v___x_1223_; size_t v___x_1224_; lean_object* v___x_1225_; 
v_a_1220_ = lean_ctor_get(v___x_1211_, 0);
lean_inc(v_a_1220_);
lean_dec_ref_known(v___x_1211_, 1);
v___x_1221_ = lean_unsigned_to_nat(0u);
v_bs_x27_1222_ = lean_array_uset(v_bs_1207_, v_i_1206_, v___x_1221_);
v___x_1223_ = ((size_t)1ULL);
v___x_1224_ = lean_usize_add(v_i_1206_, v___x_1223_);
v___x_1225_ = lean_array_uset(v_bs_x27_1222_, v_i_1206_, v_a_1220_);
v_i_1206_ = v___x_1224_;
v_bs_1207_ = v___x_1225_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0_spec__0_spec__1___boxed(lean_object* v_sz_1227_, lean_object* v_i_1228_, lean_object* v_bs_1229_){
_start:
{
size_t v_sz_boxed_1230_; size_t v_i_boxed_1231_; lean_object* v_res_1232_; 
v_sz_boxed_1230_ = lean_unbox_usize(v_sz_1227_);
lean_dec(v_sz_1227_);
v_i_boxed_1231_ = lean_unbox_usize(v_i_1228_);
lean_dec(v_i_1228_);
v_res_1232_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0_spec__0_spec__1(v_sz_boxed_1230_, v_i_boxed_1231_, v_bs_1229_);
return v_res_1232_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0_spec__0(lean_object* v_x_1233_){
_start:
{
if (lean_obj_tag(v_x_1233_) == 4)
{
lean_object* v_elems_1234_; size_t v_sz_1235_; size_t v___x_1236_; lean_object* v___x_1237_; 
v_elems_1234_ = lean_ctor_get(v_x_1233_, 0);
lean_inc_ref(v_elems_1234_);
lean_dec_ref_known(v_x_1233_, 1);
v_sz_1235_ = lean_array_size(v_elems_1234_);
v___x_1236_ = ((size_t)0ULL);
v___x_1237_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0_spec__0_spec__1(v_sz_1235_, v___x_1236_, v_elems_1234_);
return v___x_1237_;
}
else
{
lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; 
v___x_1238_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_1239_ = lean_unsigned_to_nat(80u);
v___x_1240_ = l_Lean_Json_pretty(v_x_1233_, v___x_1239_);
v___x_1241_ = lean_string_append(v___x_1238_, v___x_1240_);
lean_dec_ref(v___x_1240_);
v___x_1242_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_1243_ = lean_string_append(v___x_1241_, v___x_1242_);
v___x_1244_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1244_, 0, v___x_1243_);
return v___x_1244_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0(lean_object* v_j_1245_, lean_object* v_k_1246_){
_start:
{
lean_object* v___x_1247_; lean_object* v___x_1248_; 
v___x_1247_ = l_Lean_Json_getObjValD(v_j_1245_, v_k_1246_);
v___x_1248_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0_spec__0(v___x_1247_);
return v___x_1248_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0___boxed(lean_object* v_j_1249_, lean_object* v_k_1250_){
_start:
{
lean_object* v_res_1251_; 
v_res_1251_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0(v_j_1249_, v_k_1250_);
lean_dec_ref(v_k_1250_);
return v_res_1251_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1_spec__2_spec__4(size_t v_sz_1252_, size_t v_i_1253_, lean_object* v_bs_1254_){
_start:
{
uint8_t v___x_1255_; 
v___x_1255_ = lean_usize_dec_lt(v_i_1253_, v_sz_1252_);
if (v___x_1255_ == 0)
{
lean_object* v___x_1256_; 
v___x_1256_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1256_, 0, v_bs_1254_);
return v___x_1256_;
}
else
{
lean_object* v_v_1257_; lean_object* v___x_1258_; 
v_v_1257_ = lean_array_uget_borrowed(v_bs_1254_, v_i_1253_);
lean_inc(v_v_1257_);
v___x_1258_ = l_Lean_Float_fromJson_x3f(v_v_1257_);
if (lean_ptr_tag(v___x_1258_) == 0)
{
lean_object* v_a_1259_; lean_object* v___x_1261_; uint8_t v_isShared_1262_; uint8_t v_isSharedCheck_1266_; 
lean_dec_ref(v_bs_1254_);
v_a_1259_ = lean_ctor_get(v___x_1258_, 0);
v_isSharedCheck_1266_ = !lean_is_exclusive(v___x_1258_);
if (v_isSharedCheck_1266_ == 0)
{
v___x_1261_ = v___x_1258_;
v_isShared_1262_ = v_isSharedCheck_1266_;
goto v_resetjp_1260_;
}
else
{
lean_inc(v_a_1259_);
lean_dec(v___x_1258_);
v___x_1261_ = lean_box(0);
v_isShared_1262_ = v_isSharedCheck_1266_;
goto v_resetjp_1260_;
}
v_resetjp_1260_:
{
lean_object* v___x_1264_; 
if (v_isShared_1262_ == 0)
{
v___x_1264_ = v___x_1261_;
goto v_reusejp_1263_;
}
else
{
lean_object* v_reuseFailAlloc_1265_; 
v_reuseFailAlloc_1265_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1265_, 0, v_a_1259_);
v___x_1264_ = v_reuseFailAlloc_1265_;
goto v_reusejp_1263_;
}
v_reusejp_1263_:
{
return v___x_1264_;
}
}
}
else
{
lean_object* v_a_1267_; lean_object* v___x_1268_; lean_object* v_bs_x27_1269_; size_t v___x_1270_; size_t v___x_1271_; lean_object* v___x_1272_; 
v_a_1267_ = lean_ctor_get(v___x_1258_, 0);
lean_inc(v_a_1267_);
lean_dec_ref_known(v___x_1258_, 1);
v___x_1268_ = lean_unsigned_to_nat(0u);
v_bs_x27_1269_ = lean_array_uset(v_bs_1254_, v_i_1253_, v___x_1268_);
v___x_1270_ = ((size_t)1ULL);
v___x_1271_ = lean_usize_add(v_i_1253_, v___x_1270_);
v___x_1272_ = lean_array_uset(v_bs_x27_1269_, v_i_1253_, v_a_1267_);
v_i_1253_ = v___x_1271_;
v_bs_1254_ = v___x_1272_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1_spec__2_spec__4___boxed(lean_object* v_sz_1274_, lean_object* v_i_1275_, lean_object* v_bs_1276_){
_start:
{
size_t v_sz_boxed_1277_; size_t v_i_boxed_1278_; lean_object* v_res_1279_; 
v_sz_boxed_1277_ = lean_unbox_usize(v_sz_1274_);
lean_dec(v_sz_1274_);
v_i_boxed_1278_ = lean_unbox_usize(v_i_1275_);
lean_dec(v_i_1275_);
v_res_1279_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1_spec__2_spec__4(v_sz_boxed_1277_, v_i_boxed_1278_, v_bs_1276_);
return v_res_1279_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1_spec__2(lean_object* v_x_1280_){
_start:
{
if (lean_obj_tag(v_x_1280_) == 4)
{
lean_object* v_elems_1281_; size_t v_sz_1282_; size_t v___x_1283_; lean_object* v___x_1284_; 
v_elems_1281_ = lean_ctor_get(v_x_1280_, 0);
lean_inc_ref(v_elems_1281_);
lean_dec_ref_known(v_x_1280_, 1);
v_sz_1282_ = lean_array_size(v_elems_1281_);
v___x_1283_ = ((size_t)0ULL);
v___x_1284_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1_spec__2_spec__4(v_sz_1282_, v___x_1283_, v_elems_1281_);
return v___x_1284_;
}
else
{
lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; 
v___x_1285_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_1286_ = lean_unsigned_to_nat(80u);
v___x_1287_ = l_Lean_Json_pretty(v_x_1280_, v___x_1286_);
v___x_1288_ = lean_string_append(v___x_1285_, v___x_1287_);
lean_dec_ref(v___x_1287_);
v___x_1289_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_1290_ = lean_string_append(v___x_1288_, v___x_1289_);
v___x_1291_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1291_, 0, v___x_1290_);
return v___x_1291_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1(lean_object* v_j_1292_, lean_object* v_k_1293_){
_start:
{
lean_object* v___x_1294_; lean_object* v___x_1295_; 
v___x_1294_ = l_Lean_Json_getObjValD(v_j_1292_, v_k_1293_);
v___x_1295_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1_spec__2(v___x_1294_);
return v___x_1295_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1___boxed(lean_object* v_j_1296_, lean_object* v_k_1297_){
_start:
{
lean_object* v_res_1298_; 
v_res_1298_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1(v_j_1296_, v_k_1297_);
lean_dec_ref(v_k_1297_);
return v_res_1298_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__3(void){
_start:
{
uint8_t v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; 
v___x_1305_ = 1;
v___x_1306_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__2));
v___x_1307_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1306_, v___x_1305_);
return v___x_1307_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4(void){
_start:
{
lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; 
v___x_1308_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_1309_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__3);
v___x_1310_ = lean_string_append(v___x_1309_, v___x_1308_);
return v___x_1310_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__6(void){
_start:
{
uint8_t v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; 
v___x_1313_ = 1;
v___x_1314_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__5));
v___x_1315_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1314_, v___x_1313_);
return v___x_1315_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__7(void){
_start:
{
lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; 
v___x_1316_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__6, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__6);
v___x_1317_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4);
v___x_1318_ = lean_string_append(v___x_1317_, v___x_1316_);
return v___x_1318_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__8(void){
_start:
{
lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; 
v___x_1319_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1320_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__7, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__7);
v___x_1321_ = lean_string_append(v___x_1320_, v___x_1319_);
return v___x_1321_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__9(void){
_start:
{
lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; 
v___x_1322_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__6, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__6);
v___x_1323_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4);
v___x_1324_ = lean_string_append(v___x_1323_, v___x_1322_);
return v___x_1324_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__10(void){
_start:
{
lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; 
v___x_1325_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1326_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__9, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__9_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__9);
v___x_1327_ = lean_string_append(v___x_1326_, v___x_1325_);
return v___x_1327_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__13(void){
_start:
{
uint8_t v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; 
v___x_1331_ = 1;
v___x_1332_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__12));
v___x_1333_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1332_, v___x_1331_);
return v___x_1333_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__14(void){
_start:
{
lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; 
v___x_1334_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__13, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__13_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__13);
v___x_1335_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4);
v___x_1336_ = lean_string_append(v___x_1335_, v___x_1334_);
return v___x_1336_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__15(void){
_start:
{
lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; 
v___x_1337_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1338_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__14, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__14_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__14);
v___x_1339_ = lean_string_append(v___x_1338_, v___x_1337_);
return v___x_1339_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__18(void){
_start:
{
uint8_t v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; 
v___x_1343_ = 1;
v___x_1344_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__17));
v___x_1345_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1344_, v___x_1343_);
return v___x_1345_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__19(void){
_start:
{
lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; 
v___x_1346_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__18, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__18_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__18);
v___x_1347_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4);
v___x_1348_ = lean_string_append(v___x_1347_, v___x_1346_);
return v___x_1348_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__20(void){
_start:
{
lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; 
v___x_1349_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1350_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__19, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__19_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__19);
v___x_1351_ = lean_string_append(v___x_1350_, v___x_1349_);
return v___x_1351_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__21(void){
_start:
{
lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; 
v___x_1352_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__16, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__16_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__16);
v___x_1353_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4);
v___x_1354_ = lean_string_append(v___x_1353_, v___x_1352_);
return v___x_1354_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__22(void){
_start:
{
lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; 
v___x_1355_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1356_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__21, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__21_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__21);
v___x_1357_ = lean_string_append(v___x_1356_, v___x_1355_);
return v___x_1357_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__23(void){
_start:
{
lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; 
v___x_1358_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26);
v___x_1359_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4);
v___x_1360_ = lean_string_append(v___x_1359_, v___x_1358_);
return v___x_1360_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__24(void){
_start:
{
lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; 
v___x_1361_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1362_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__23, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__23_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__23);
v___x_1363_ = lean_string_append(v___x_1362_, v___x_1361_);
return v___x_1363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson(lean_object* v_json_1364_){
_start:
{
lean_object* v___x_1365_; lean_object* v___x_1366_; 
v___x_1365_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__0));
lean_inc(v_json_1364_);
v___x_1366_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(v_json_1364_, v___x_1365_);
if (lean_ptr_tag(v___x_1366_) == 0)
{
lean_object* v_a_1367_; lean_object* v___x_1369_; uint8_t v_isShared_1370_; uint8_t v_isSharedCheck_1376_; 
lean_dec(v_json_1364_);
v_a_1367_ = lean_ctor_get(v___x_1366_, 0);
v_isSharedCheck_1376_ = !lean_is_exclusive(v___x_1366_);
if (v_isSharedCheck_1376_ == 0)
{
v___x_1369_ = v___x_1366_;
v_isShared_1370_ = v_isSharedCheck_1376_;
goto v_resetjp_1368_;
}
else
{
lean_inc(v_a_1367_);
lean_dec(v___x_1366_);
v___x_1369_ = lean_box(0);
v_isShared_1370_ = v_isSharedCheck_1376_;
goto v_resetjp_1368_;
}
v_resetjp_1368_:
{
lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1374_; 
v___x_1371_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__8, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__8_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__8);
v___x_1372_ = lean_string_append(v___x_1371_, v_a_1367_);
lean_dec(v_a_1367_);
if (v_isShared_1370_ == 0)
{
lean_ctor_set(v___x_1369_, 0, v___x_1372_);
v___x_1374_ = v___x_1369_;
goto v_reusejp_1373_;
}
else
{
lean_object* v_reuseFailAlloc_1375_; 
v_reuseFailAlloc_1375_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1375_, 0, v___x_1372_);
v___x_1374_ = v_reuseFailAlloc_1375_;
goto v_reusejp_1373_;
}
v_reusejp_1373_:
{
return v___x_1374_;
}
}
}
else
{
lean_object* v_a_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; 
v_a_1377_ = lean_ctor_get(v___x_1366_, 0);
lean_inc(v_a_1377_);
lean_dec_ref_known(v___x_1366_, 1);
v___x_1378_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__0));
lean_inc(v_json_1364_);
v___x_1379_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0(v_json_1364_, v___x_1378_);
if (lean_ptr_tag(v___x_1379_) == 0)
{
lean_object* v_a_1380_; lean_object* v___x_1382_; uint8_t v_isShared_1383_; uint8_t v_isSharedCheck_1389_; 
lean_dec(v_a_1377_);
lean_dec(v_json_1364_);
v_a_1380_ = lean_ctor_get(v___x_1379_, 0);
v_isSharedCheck_1389_ = !lean_is_exclusive(v___x_1379_);
if (v_isSharedCheck_1389_ == 0)
{
v___x_1382_ = v___x_1379_;
v_isShared_1383_ = v_isSharedCheck_1389_;
goto v_resetjp_1381_;
}
else
{
lean_inc(v_a_1380_);
lean_dec(v___x_1379_);
v___x_1382_ = lean_box(0);
v_isShared_1383_ = v_isSharedCheck_1389_;
goto v_resetjp_1381_;
}
v_resetjp_1381_:
{
lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1387_; 
v___x_1384_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__10, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__10_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__10);
v___x_1385_ = lean_string_append(v___x_1384_, v_a_1380_);
lean_dec(v_a_1380_);
if (v_isShared_1383_ == 0)
{
lean_ctor_set(v___x_1382_, 0, v___x_1385_);
v___x_1387_ = v___x_1382_;
goto v_reusejp_1386_;
}
else
{
lean_object* v_reuseFailAlloc_1388_; 
v_reuseFailAlloc_1388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1388_, 0, v___x_1385_);
v___x_1387_ = v_reuseFailAlloc_1388_;
goto v_reusejp_1386_;
}
v_reusejp_1386_:
{
return v___x_1387_;
}
}
}
else
{
lean_object* v_a_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; 
v_a_1390_ = lean_ctor_get(v___x_1379_, 0);
lean_inc(v_a_1390_);
lean_dec_ref_known(v___x_1379_, 1);
v___x_1391_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__11));
lean_inc(v_json_1364_);
v___x_1392_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0(v_json_1364_, v___x_1391_);
if (lean_ptr_tag(v___x_1392_) == 0)
{
lean_object* v_a_1393_; lean_object* v___x_1395_; uint8_t v_isShared_1396_; uint8_t v_isSharedCheck_1402_; 
lean_dec(v_a_1390_);
lean_dec(v_a_1377_);
lean_dec(v_json_1364_);
v_a_1393_ = lean_ctor_get(v___x_1392_, 0);
v_isSharedCheck_1402_ = !lean_is_exclusive(v___x_1392_);
if (v_isSharedCheck_1402_ == 0)
{
v___x_1395_ = v___x_1392_;
v_isShared_1396_ = v_isSharedCheck_1402_;
goto v_resetjp_1394_;
}
else
{
lean_inc(v_a_1393_);
lean_dec(v___x_1392_);
v___x_1395_ = lean_box(0);
v_isShared_1396_ = v_isSharedCheck_1402_;
goto v_resetjp_1394_;
}
v_resetjp_1394_:
{
lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1400_; 
v___x_1397_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__15, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__15_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__15);
v___x_1398_ = lean_string_append(v___x_1397_, v_a_1393_);
lean_dec(v_a_1393_);
if (v_isShared_1396_ == 0)
{
lean_ctor_set(v___x_1395_, 0, v___x_1398_);
v___x_1400_ = v___x_1395_;
goto v_reusejp_1399_;
}
else
{
lean_object* v_reuseFailAlloc_1401_; 
v_reuseFailAlloc_1401_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1401_, 0, v___x_1398_);
v___x_1400_ = v_reuseFailAlloc_1401_;
goto v_reusejp_1399_;
}
v_reusejp_1399_:
{
return v___x_1400_;
}
}
}
else
{
lean_object* v_a_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; 
v_a_1403_ = lean_ctor_get(v___x_1392_, 0);
lean_inc(v_a_1403_);
lean_dec_ref_known(v___x_1392_, 1);
v___x_1404_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__16));
lean_inc(v_json_1364_);
v___x_1405_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(v_json_1364_, v___x_1404_);
if (lean_ptr_tag(v___x_1405_) == 0)
{
lean_object* v_a_1406_; lean_object* v___x_1408_; uint8_t v_isShared_1409_; uint8_t v_isSharedCheck_1415_; 
lean_dec(v_a_1403_);
lean_dec(v_a_1390_);
lean_dec(v_a_1377_);
lean_dec(v_json_1364_);
v_a_1406_ = lean_ctor_get(v___x_1405_, 0);
v_isSharedCheck_1415_ = !lean_is_exclusive(v___x_1405_);
if (v_isSharedCheck_1415_ == 0)
{
v___x_1408_ = v___x_1405_;
v_isShared_1409_ = v_isSharedCheck_1415_;
goto v_resetjp_1407_;
}
else
{
lean_inc(v_a_1406_);
lean_dec(v___x_1405_);
v___x_1408_ = lean_box(0);
v_isShared_1409_ = v_isSharedCheck_1415_;
goto v_resetjp_1407_;
}
v_resetjp_1407_:
{
lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1413_; 
v___x_1410_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__20, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__20_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__20);
v___x_1411_ = lean_string_append(v___x_1410_, v_a_1406_);
lean_dec(v_a_1406_);
if (v_isShared_1409_ == 0)
{
lean_ctor_set(v___x_1408_, 0, v___x_1411_);
v___x_1413_ = v___x_1408_;
goto v_reusejp_1412_;
}
else
{
lean_object* v_reuseFailAlloc_1414_; 
v_reuseFailAlloc_1414_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1414_, 0, v___x_1411_);
v___x_1413_ = v_reuseFailAlloc_1414_;
goto v_reusejp_1412_;
}
v_reusejp_1412_:
{
return v___x_1413_;
}
}
}
else
{
lean_object* v_a_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; 
v_a_1416_ = lean_ctor_get(v___x_1405_, 0);
lean_inc(v_a_1416_);
lean_dec_ref_known(v___x_1405_, 1);
v___x_1417_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__14));
lean_inc(v_json_1364_);
v___x_1418_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1(v_json_1364_, v___x_1417_);
if (lean_ptr_tag(v___x_1418_) == 0)
{
lean_object* v_a_1419_; lean_object* v___x_1421_; uint8_t v_isShared_1422_; uint8_t v_isSharedCheck_1428_; 
lean_dec(v_a_1416_);
lean_dec(v_a_1403_);
lean_dec(v_a_1390_);
lean_dec(v_a_1377_);
lean_dec(v_json_1364_);
v_a_1419_ = lean_ctor_get(v___x_1418_, 0);
v_isSharedCheck_1428_ = !lean_is_exclusive(v___x_1418_);
if (v_isSharedCheck_1428_ == 0)
{
v___x_1421_ = v___x_1418_;
v_isShared_1422_ = v_isSharedCheck_1428_;
goto v_resetjp_1420_;
}
else
{
lean_inc(v_a_1419_);
lean_dec(v___x_1418_);
v___x_1421_ = lean_box(0);
v_isShared_1422_ = v_isSharedCheck_1428_;
goto v_resetjp_1420_;
}
v_resetjp_1420_:
{
lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1426_; 
v___x_1423_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__22, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__22_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__22);
v___x_1424_ = lean_string_append(v___x_1423_, v_a_1419_);
lean_dec(v_a_1419_);
if (v_isShared_1422_ == 0)
{
lean_ctor_set(v___x_1421_, 0, v___x_1424_);
v___x_1426_ = v___x_1421_;
goto v_reusejp_1425_;
}
else
{
lean_object* v_reuseFailAlloc_1427_; 
v_reuseFailAlloc_1427_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1427_, 0, v___x_1424_);
v___x_1426_ = v_reuseFailAlloc_1427_;
goto v_reusejp_1425_;
}
v_reusejp_1425_:
{
return v___x_1426_;
}
}
}
else
{
lean_object* v_a_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; 
v_a_1429_ = lean_ctor_get(v___x_1418_, 0);
lean_inc(v_a_1429_);
lean_dec_ref_known(v___x_1418_, 1);
v___x_1430_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_1431_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(v_json_1364_, v___x_1430_);
if (lean_ptr_tag(v___x_1431_) == 0)
{
lean_object* v_a_1432_; lean_object* v___x_1434_; uint8_t v_isShared_1435_; uint8_t v_isSharedCheck_1441_; 
lean_dec(v_a_1429_);
lean_dec(v_a_1416_);
lean_dec(v_a_1403_);
lean_dec(v_a_1390_);
lean_dec(v_a_1377_);
v_a_1432_ = lean_ctor_get(v___x_1431_, 0);
v_isSharedCheck_1441_ = !lean_is_exclusive(v___x_1431_);
if (v_isSharedCheck_1441_ == 0)
{
v___x_1434_ = v___x_1431_;
v_isShared_1435_ = v_isSharedCheck_1441_;
goto v_resetjp_1433_;
}
else
{
lean_inc(v_a_1432_);
lean_dec(v___x_1431_);
v___x_1434_ = lean_box(0);
v_isShared_1435_ = v_isSharedCheck_1441_;
goto v_resetjp_1433_;
}
v_resetjp_1433_:
{
lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1439_; 
v___x_1436_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__24, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__24_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__24);
v___x_1437_ = lean_string_append(v___x_1436_, v_a_1432_);
lean_dec(v_a_1432_);
if (v_isShared_1435_ == 0)
{
lean_ctor_set(v___x_1434_, 0, v___x_1437_);
v___x_1439_ = v___x_1434_;
goto v_reusejp_1438_;
}
else
{
lean_object* v_reuseFailAlloc_1440_; 
v_reuseFailAlloc_1440_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1440_, 0, v___x_1437_);
v___x_1439_ = v_reuseFailAlloc_1440_;
goto v_reusejp_1438_;
}
v_reusejp_1438_:
{
return v___x_1439_;
}
}
}
else
{
lean_object* v_a_1442_; lean_object* v___x_1444_; uint8_t v_isShared_1445_; uint8_t v_isSharedCheck_1450_; 
v_a_1442_ = lean_ctor_get(v___x_1431_, 0);
v_isSharedCheck_1450_ = !lean_is_exclusive(v___x_1431_);
if (v_isSharedCheck_1450_ == 0)
{
v___x_1444_ = v___x_1431_;
v_isShared_1445_ = v_isSharedCheck_1450_;
goto v_resetjp_1443_;
}
else
{
lean_inc(v_a_1442_);
lean_dec(v___x_1431_);
v___x_1444_ = lean_box(0);
v_isShared_1445_ = v_isSharedCheck_1450_;
goto v_resetjp_1443_;
}
v_resetjp_1443_:
{
lean_object* v___x_1446_; lean_object* v___x_1448_; 
v___x_1446_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1446_, 0, v_a_1377_);
lean_ctor_set(v___x_1446_, 1, v_a_1390_);
lean_ctor_set(v___x_1446_, 2, v_a_1403_);
lean_ctor_set(v___x_1446_, 3, v_a_1416_);
lean_ctor_set(v___x_1446_, 4, v_a_1429_);
lean_ctor_set(v___x_1446_, 5, v_a_1442_);
if (v_isShared_1445_ == 0)
{
lean_ctor_set(v___x_1444_, 0, v___x_1446_);
v___x_1448_ = v___x_1444_;
goto v_reusejp_1447_;
}
else
{
lean_object* v_reuseFailAlloc_1449_; 
v_reuseFailAlloc_1449_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1449_, 0, v___x_1446_);
v___x_1448_ = v_reuseFailAlloc_1449_;
goto v_reusejp_1447_;
}
v_reusejp_1447_:
{
return v___x_1448_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__1_spec__2(size_t v_sz_1453_, size_t v_i_1454_, lean_object* v_bs_1455_){
_start:
{
uint8_t v___x_1456_; 
v___x_1456_ = lean_usize_dec_lt(v_i_1454_, v_sz_1453_);
if (v___x_1456_ == 0)
{
return v_bs_1455_;
}
else
{
lean_object* v_v_1457_; lean_object* v___x_1458_; lean_object* v_bs_x27_1459_; double v___x_1460_; lean_object* v___x_1461_; size_t v___x_1462_; size_t v___x_1463_; lean_object* v___x_1464_; 
v_v_1457_ = lean_array_uget(v_bs_1455_, v_i_1454_);
v___x_1458_ = lean_unsigned_to_nat(0u);
v_bs_x27_1459_ = lean_array_uset(v_bs_1455_, v_i_1454_, v___x_1458_);
v___x_1460_ = lean_unbox_float(v_v_1457_);
lean_dec(v_v_1457_);
v___x_1461_ = l_Lean_Float_toJson(v___x_1460_);
v___x_1462_ = ((size_t)1ULL);
v___x_1463_ = lean_usize_add(v_i_1454_, v___x_1462_);
v___x_1464_ = lean_array_uset(v_bs_x27_1459_, v_i_1454_, v___x_1461_);
v_i_1454_ = v___x_1463_;
v_bs_1455_ = v___x_1464_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__1_spec__2___boxed(lean_object* v_sz_1466_, lean_object* v_i_1467_, lean_object* v_bs_1468_){
_start:
{
size_t v_sz_boxed_1469_; size_t v_i_boxed_1470_; lean_object* v_res_1471_; 
v_sz_boxed_1469_ = lean_unbox_usize(v_sz_1466_);
lean_dec(v_sz_1466_);
v_i_boxed_1470_ = lean_unbox_usize(v_i_1467_);
lean_dec(v_i_1467_);
v_res_1471_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__1_spec__2(v_sz_boxed_1469_, v_i_boxed_1470_, v_bs_1468_);
return v_res_1471_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__1(lean_object* v_a_1472_){
_start:
{
size_t v_sz_1473_; size_t v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; 
v_sz_1473_ = lean_array_size(v_a_1472_);
v___x_1474_ = ((size_t)0ULL);
v___x_1475_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__1_spec__2(v_sz_1473_, v___x_1474_, v_a_1472_);
v___x_1476_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1476_, 0, v___x_1475_);
return v___x_1476_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__0_spec__0(size_t v_sz_1477_, size_t v_i_1478_, lean_object* v_bs_1479_){
_start:
{
uint8_t v___x_1480_; 
v___x_1480_ = lean_usize_dec_lt(v_i_1478_, v_sz_1477_);
if (v___x_1480_ == 0)
{
return v_bs_1479_;
}
else
{
lean_object* v_v_1481_; lean_object* v___x_1482_; lean_object* v_bs_x27_1483_; double v___x_1484_; lean_object* v___x_1485_; size_t v___x_1486_; size_t v___x_1487_; lean_object* v___x_1488_; 
v_v_1481_ = lean_array_uget(v_bs_1479_, v_i_1478_);
v___x_1482_ = lean_unsigned_to_nat(0u);
v_bs_x27_1483_ = lean_array_uset(v_bs_1479_, v_i_1478_, v___x_1482_);
v___x_1484_ = lean_unbox_float(v_v_1481_);
lean_dec(v_v_1481_);
v___x_1485_ = l_Lean_Float_toJson(v___x_1484_);
v___x_1486_ = ((size_t)1ULL);
v___x_1487_ = lean_usize_add(v_i_1478_, v___x_1486_);
v___x_1488_ = lean_array_uset(v_bs_x27_1483_, v_i_1478_, v___x_1485_);
v_i_1478_ = v___x_1487_;
v_bs_1479_ = v___x_1488_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__0_spec__0___boxed(lean_object* v_sz_1490_, lean_object* v_i_1491_, lean_object* v_bs_1492_){
_start:
{
size_t v_sz_boxed_1493_; size_t v_i_boxed_1494_; lean_object* v_res_1495_; 
v_sz_boxed_1493_ = lean_unbox_usize(v_sz_1490_);
lean_dec(v_sz_1490_);
v_i_boxed_1494_ = lean_unbox_usize(v_i_1491_);
lean_dec(v_i_1491_);
v_res_1495_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__0_spec__0(v_sz_boxed_1493_, v_i_boxed_1494_, v_bs_1492_);
return v_res_1495_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__0(lean_object* v_a_1496_){
_start:
{
size_t v_sz_1497_; size_t v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; 
v_sz_1497_ = lean_array_size(v_a_1496_);
v___x_1498_ = ((size_t)0ULL);
v___x_1499_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__0_spec__0(v_sz_1497_, v___x_1498_, v_a_1496_);
v___x_1500_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1500_, 0, v___x_1499_);
return v___x_1500_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonSamplesTable_toJson(lean_object* v_x_1501_){
_start:
{
lean_object* v_stack_1502_; lean_object* v_time_1503_; lean_object* v_weight_1504_; lean_object* v_weightType_1505_; lean_object* v_threadCPUDelta_1506_; lean_object* v_length_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; 
v_stack_1502_ = lean_ctor_get(v_x_1501_, 0);
lean_inc_ref(v_stack_1502_);
v_time_1503_ = lean_ctor_get(v_x_1501_, 1);
lean_inc_ref(v_time_1503_);
v_weight_1504_ = lean_ctor_get(v_x_1501_, 2);
lean_inc_ref(v_weight_1504_);
v_weightType_1505_ = lean_ctor_get(v_x_1501_, 3);
lean_inc_ref(v_weightType_1505_);
v_threadCPUDelta_1506_ = lean_ctor_get(v_x_1501_, 4);
lean_inc_ref(v_threadCPUDelta_1506_);
v_length_1507_ = lean_ctor_get(v_x_1501_, 5);
lean_inc(v_length_1507_);
lean_dec_ref(v_x_1501_);
v___x_1508_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__0));
v___x_1509_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(v_stack_1502_);
v___x_1510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1510_, 0, v___x_1508_);
lean_ctor_set(v___x_1510_, 1, v___x_1509_);
v___x_1511_ = lean_box(0);
v___x_1512_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1512_, 0, v___x_1510_);
lean_ctor_set(v___x_1512_, 1, v___x_1511_);
v___x_1513_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__0));
v___x_1514_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__0(v_time_1503_);
v___x_1515_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1515_, 0, v___x_1513_);
lean_ctor_set(v___x_1515_, 1, v___x_1514_);
v___x_1516_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1516_, 0, v___x_1515_);
lean_ctor_set(v___x_1516_, 1, v___x_1511_);
v___x_1517_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__11));
v___x_1518_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__0(v_weight_1504_);
v___x_1519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1519_, 0, v___x_1517_);
lean_ctor_set(v___x_1519_, 1, v___x_1518_);
v___x_1520_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1520_, 0, v___x_1519_);
lean_ctor_set(v___x_1520_, 1, v___x_1511_);
v___x_1521_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__16));
v___x_1522_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1522_, 0, v_weightType_1505_);
v___x_1523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1523_, 0, v___x_1521_);
lean_ctor_set(v___x_1523_, 1, v___x_1522_);
v___x_1524_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1524_, 0, v___x_1523_);
lean_ctor_set(v___x_1524_, 1, v___x_1511_);
v___x_1525_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__14));
v___x_1526_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__1(v_threadCPUDelta_1506_);
v___x_1527_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1527_, 0, v___x_1525_);
lean_ctor_set(v___x_1527_, 1, v___x_1526_);
v___x_1528_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1528_, 0, v___x_1527_);
lean_ctor_set(v___x_1528_, 1, v___x_1511_);
v___x_1529_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_1530_ = l_Lean_JsonNumber_fromNat(v_length_1507_);
v___x_1531_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1531_, 0, v___x_1530_);
v___x_1532_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1532_, 0, v___x_1529_);
lean_ctor_set(v___x_1532_, 1, v___x_1531_);
v___x_1533_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1533_, 0, v___x_1532_);
lean_ctor_set(v___x_1533_, 1, v___x_1511_);
v___x_1534_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1534_, 0, v___x_1533_);
lean_ctor_set(v___x_1534_, 1, v___x_1511_);
v___x_1535_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1535_, 0, v___x_1528_);
lean_ctor_set(v___x_1535_, 1, v___x_1534_);
v___x_1536_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1536_, 0, v___x_1524_);
lean_ctor_set(v___x_1536_, 1, v___x_1535_);
v___x_1537_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1537_, 0, v___x_1520_);
lean_ctor_set(v___x_1537_, 1, v___x_1536_);
v___x_1538_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1538_, 0, v___x_1516_);
lean_ctor_set(v___x_1538_, 1, v___x_1537_);
v___x_1539_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1539_, 0, v___x_1512_);
lean_ctor_set(v___x_1539_, 1, v___x_1538_);
v___x_1540_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_1541_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_1539_, v___x_1540_);
v___x_1542_ = l_Lean_Json_mkObj(v___x_1541_);
lean_dec(v___x_1541_);
return v___x_1542_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0_spec__0_spec__1(size_t v_sz_1545_, size_t v_i_1546_, lean_object* v_bs_1547_){
_start:
{
uint8_t v___x_1548_; 
v___x_1548_ = lean_usize_dec_lt(v_i_1546_, v_sz_1545_);
if (v___x_1548_ == 0)
{
lean_object* v___x_1549_; 
v___x_1549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1549_, 0, v_bs_1547_);
return v___x_1549_;
}
else
{
lean_object* v_v_1550_; lean_object* v___x_1551_; 
v_v_1550_ = lean_array_uget_borrowed(v_bs_1547_, v_i_1546_);
lean_inc(v_v_1550_);
v___x_1551_ = l_Lean_Json_getInt_x3f(v_v_1550_);
if (lean_ptr_tag(v___x_1551_) == 0)
{
lean_object* v_a_1552_; lean_object* v___x_1554_; uint8_t v_isShared_1555_; uint8_t v_isSharedCheck_1559_; 
lean_dec_ref(v_bs_1547_);
v_a_1552_ = lean_ctor_get(v___x_1551_, 0);
v_isSharedCheck_1559_ = !lean_is_exclusive(v___x_1551_);
if (v_isSharedCheck_1559_ == 0)
{
v___x_1554_ = v___x_1551_;
v_isShared_1555_ = v_isSharedCheck_1559_;
goto v_resetjp_1553_;
}
else
{
lean_inc(v_a_1552_);
lean_dec(v___x_1551_);
v___x_1554_ = lean_box(0);
v_isShared_1555_ = v_isSharedCheck_1559_;
goto v_resetjp_1553_;
}
v_resetjp_1553_:
{
lean_object* v___x_1557_; 
if (v_isShared_1555_ == 0)
{
v___x_1557_ = v___x_1554_;
goto v_reusejp_1556_;
}
else
{
lean_object* v_reuseFailAlloc_1558_; 
v_reuseFailAlloc_1558_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1558_, 0, v_a_1552_);
v___x_1557_ = v_reuseFailAlloc_1558_;
goto v_reusejp_1556_;
}
v_reusejp_1556_:
{
return v___x_1557_;
}
}
}
else
{
lean_object* v_a_1560_; lean_object* v___x_1561_; lean_object* v_bs_x27_1562_; size_t v___x_1563_; size_t v___x_1564_; lean_object* v___x_1565_; 
v_a_1560_ = lean_ctor_get(v___x_1551_, 0);
lean_inc(v_a_1560_);
lean_dec_ref_known(v___x_1551_, 1);
v___x_1561_ = lean_unsigned_to_nat(0u);
v_bs_x27_1562_ = lean_array_uset(v_bs_1547_, v_i_1546_, v___x_1561_);
v___x_1563_ = ((size_t)1ULL);
v___x_1564_ = lean_usize_add(v_i_1546_, v___x_1563_);
v___x_1565_ = lean_array_uset(v_bs_x27_1562_, v_i_1546_, v_a_1560_);
v_i_1546_ = v___x_1564_;
v_bs_1547_ = v___x_1565_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0_spec__0_spec__1___boxed(lean_object* v_sz_1567_, lean_object* v_i_1568_, lean_object* v_bs_1569_){
_start:
{
size_t v_sz_boxed_1570_; size_t v_i_boxed_1571_; lean_object* v_res_1572_; 
v_sz_boxed_1570_ = lean_unbox_usize(v_sz_1567_);
lean_dec(v_sz_1567_);
v_i_boxed_1571_ = lean_unbox_usize(v_i_1568_);
lean_dec(v_i_1568_);
v_res_1572_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0_spec__0_spec__1(v_sz_boxed_1570_, v_i_boxed_1571_, v_bs_1569_);
return v_res_1572_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0_spec__0(lean_object* v_x_1573_){
_start:
{
if (lean_obj_tag(v_x_1573_) == 4)
{
lean_object* v_elems_1574_; size_t v_sz_1575_; size_t v___x_1576_; lean_object* v___x_1577_; 
v_elems_1574_ = lean_ctor_get(v_x_1573_, 0);
lean_inc_ref(v_elems_1574_);
lean_dec_ref_known(v_x_1573_, 1);
v_sz_1575_ = lean_array_size(v_elems_1574_);
v___x_1576_ = ((size_t)0ULL);
v___x_1577_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0_spec__0_spec__1(v_sz_1575_, v___x_1576_, v_elems_1574_);
return v___x_1577_;
}
else
{
lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1584_; 
v___x_1578_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_1579_ = lean_unsigned_to_nat(80u);
v___x_1580_ = l_Lean_Json_pretty(v_x_1573_, v___x_1579_);
v___x_1581_ = lean_string_append(v___x_1578_, v___x_1580_);
lean_dec_ref(v___x_1580_);
v___x_1582_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_1583_ = lean_string_append(v___x_1581_, v___x_1582_);
v___x_1584_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1584_, 0, v___x_1583_);
return v___x_1584_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0(lean_object* v_j_1585_, lean_object* v_k_1586_){
_start:
{
lean_object* v___x_1587_; lean_object* v___x_1588_; 
v___x_1587_ = l_Lean_Json_getObjValD(v_j_1585_, v_k_1586_);
v___x_1588_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0_spec__0(v___x_1587_);
return v___x_1588_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0___boxed(lean_object* v_j_1589_, lean_object* v_k_1590_){
_start:
{
lean_object* v_res_1591_; 
v_res_1591_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0(v_j_1589_, v_k_1590_);
lean_dec_ref(v_k_1590_);
return v_res_1591_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__2(void){
_start:
{
uint8_t v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; 
v___x_1597_ = 1;
v___x_1598_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__1));
v___x_1599_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1598_, v___x_1597_);
return v___x_1599_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3(void){
_start:
{
lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; 
v___x_1600_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_1601_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__2, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__2_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__2);
v___x_1602_ = lean_string_append(v___x_1601_, v___x_1600_);
return v___x_1602_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__4(void){
_start:
{
lean_object* v___x_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; 
v___x_1603_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9);
v___x_1604_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3);
v___x_1605_ = lean_string_append(v___x_1604_, v___x_1603_);
return v___x_1605_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__5(void){
_start:
{
lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; 
v___x_1606_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1607_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__4);
v___x_1608_ = lean_string_append(v___x_1607_, v___x_1606_);
return v___x_1608_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__8(void){
_start:
{
uint8_t v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; 
v___x_1612_ = 1;
v___x_1613_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__7));
v___x_1614_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1613_, v___x_1612_);
return v___x_1614_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__9(void){
_start:
{
lean_object* v___x_1615_; lean_object* v___x_1616_; lean_object* v___x_1617_; 
v___x_1615_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__8, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__8_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__8);
v___x_1616_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3);
v___x_1617_ = lean_string_append(v___x_1616_, v___x_1615_);
return v___x_1617_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__10(void){
_start:
{
lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; 
v___x_1618_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1619_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__9, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__9_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__9);
v___x_1620_ = lean_string_append(v___x_1619_, v___x_1618_);
return v___x_1620_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__13(void){
_start:
{
uint8_t v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; 
v___x_1624_ = 1;
v___x_1625_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__12));
v___x_1626_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1625_, v___x_1624_);
return v___x_1626_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__14(void){
_start:
{
lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; 
v___x_1627_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__13, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__13_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__13);
v___x_1628_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3);
v___x_1629_ = lean_string_append(v___x_1628_, v___x_1627_);
return v___x_1629_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__15(void){
_start:
{
lean_object* v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; 
v___x_1630_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1631_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__14, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__14_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__14);
v___x_1632_ = lean_string_append(v___x_1631_, v___x_1630_);
return v___x_1632_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__18(void){
_start:
{
uint8_t v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; 
v___x_1636_ = 1;
v___x_1637_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__17));
v___x_1638_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1637_, v___x_1636_);
return v___x_1638_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__19(void){
_start:
{
lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; 
v___x_1639_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__18, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__18_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__18);
v___x_1640_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3);
v___x_1641_ = lean_string_append(v___x_1640_, v___x_1639_);
return v___x_1641_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__20(void){
_start:
{
lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; 
v___x_1642_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1643_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__19, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__19_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__19);
v___x_1644_ = lean_string_append(v___x_1643_, v___x_1642_);
return v___x_1644_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__23(void){
_start:
{
uint8_t v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; 
v___x_1648_ = 1;
v___x_1649_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__22));
v___x_1650_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1649_, v___x_1648_);
return v___x_1650_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__24(void){
_start:
{
lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; 
v___x_1651_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__23, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__23_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__23);
v___x_1652_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3);
v___x_1653_ = lean_string_append(v___x_1652_, v___x_1651_);
return v___x_1653_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__25(void){
_start:
{
lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; 
v___x_1654_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1655_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__24, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__24_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__24);
v___x_1656_ = lean_string_append(v___x_1655_, v___x_1654_);
return v___x_1656_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__28(void){
_start:
{
uint8_t v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; 
v___x_1660_ = 1;
v___x_1661_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__27));
v___x_1662_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1661_, v___x_1660_);
return v___x_1662_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__29(void){
_start:
{
lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; 
v___x_1663_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__28, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__28_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__28);
v___x_1664_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3);
v___x_1665_ = lean_string_append(v___x_1664_, v___x_1663_);
return v___x_1665_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__30(void){
_start:
{
lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; 
v___x_1666_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1667_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__29, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__29_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__29);
v___x_1668_ = lean_string_append(v___x_1667_, v___x_1666_);
return v___x_1668_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__33(void){
_start:
{
uint8_t v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; 
v___x_1672_ = 1;
v___x_1673_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__32));
v___x_1674_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1673_, v___x_1672_);
return v___x_1674_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__34(void){
_start:
{
lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; 
v___x_1675_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__33, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__33_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__33);
v___x_1676_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3);
v___x_1677_ = lean_string_append(v___x_1676_, v___x_1675_);
return v___x_1677_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__35(void){
_start:
{
lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; 
v___x_1678_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1679_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__34, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__34_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__34);
v___x_1680_ = lean_string_append(v___x_1679_, v___x_1678_);
return v___x_1680_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__36(void){
_start:
{
lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; 
v___x_1681_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26);
v___x_1682_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3);
v___x_1683_ = lean_string_append(v___x_1682_, v___x_1681_);
return v___x_1683_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__37(void){
_start:
{
lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; 
v___x_1684_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1685_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__36, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__36_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__36);
v___x_1686_ = lean_string_append(v___x_1685_, v___x_1684_);
return v___x_1686_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson(lean_object* v_json_1687_){
_start:
{
lean_object* v___x_1688_; lean_object* v___x_1689_; 
v___x_1688_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0));
lean_inc(v_json_1687_);
v___x_1689_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(v_json_1687_, v___x_1688_);
if (lean_ptr_tag(v___x_1689_) == 0)
{
lean_object* v_a_1690_; lean_object* v___x_1692_; uint8_t v_isShared_1693_; uint8_t v_isSharedCheck_1699_; 
lean_dec(v_json_1687_);
v_a_1690_ = lean_ctor_get(v___x_1689_, 0);
v_isSharedCheck_1699_ = !lean_is_exclusive(v___x_1689_);
if (v_isSharedCheck_1699_ == 0)
{
v___x_1692_ = v___x_1689_;
v_isShared_1693_ = v_isSharedCheck_1699_;
goto v_resetjp_1691_;
}
else
{
lean_inc(v_a_1690_);
lean_dec(v___x_1689_);
v___x_1692_ = lean_box(0);
v_isShared_1693_ = v_isSharedCheck_1699_;
goto v_resetjp_1691_;
}
v_resetjp_1691_:
{
lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1697_; 
v___x_1694_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__5, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__5_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__5);
v___x_1695_ = lean_string_append(v___x_1694_, v_a_1690_);
lean_dec(v_a_1690_);
if (v_isShared_1693_ == 0)
{
lean_ctor_set(v___x_1692_, 0, v___x_1695_);
v___x_1697_ = v___x_1692_;
goto v_reusejp_1696_;
}
else
{
lean_object* v_reuseFailAlloc_1698_; 
v_reuseFailAlloc_1698_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1698_, 0, v___x_1695_);
v___x_1697_ = v_reuseFailAlloc_1698_;
goto v_reusejp_1696_;
}
v_reusejp_1696_:
{
return v___x_1697_;
}
}
}
else
{
lean_object* v_a_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; 
v_a_1700_ = lean_ctor_get(v___x_1689_, 0);
lean_inc(v_a_1700_);
lean_dec_ref_known(v___x_1689_, 1);
v___x_1701_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__6));
lean_inc(v_json_1687_);
v___x_1702_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(v_json_1687_, v___x_1701_);
if (lean_ptr_tag(v___x_1702_) == 0)
{
lean_object* v_a_1703_; lean_object* v___x_1705_; uint8_t v_isShared_1706_; uint8_t v_isSharedCheck_1712_; 
lean_dec(v_a_1700_);
lean_dec(v_json_1687_);
v_a_1703_ = lean_ctor_get(v___x_1702_, 0);
v_isSharedCheck_1712_ = !lean_is_exclusive(v___x_1702_);
if (v_isSharedCheck_1712_ == 0)
{
v___x_1705_ = v___x_1702_;
v_isShared_1706_ = v_isSharedCheck_1712_;
goto v_resetjp_1704_;
}
else
{
lean_inc(v_a_1703_);
lean_dec(v___x_1702_);
v___x_1705_ = lean_box(0);
v_isShared_1706_ = v_isSharedCheck_1712_;
goto v_resetjp_1704_;
}
v_resetjp_1704_:
{
lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1710_; 
v___x_1707_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__10, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__10_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__10);
v___x_1708_ = lean_string_append(v___x_1707_, v_a_1703_);
lean_dec(v_a_1703_);
if (v_isShared_1706_ == 0)
{
lean_ctor_set(v___x_1705_, 0, v___x_1708_);
v___x_1710_ = v___x_1705_;
goto v_reusejp_1709_;
}
else
{
lean_object* v_reuseFailAlloc_1711_; 
v_reuseFailAlloc_1711_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1711_, 0, v___x_1708_);
v___x_1710_ = v_reuseFailAlloc_1711_;
goto v_reusejp_1709_;
}
v_reusejp_1709_:
{
return v___x_1710_;
}
}
}
else
{
lean_object* v_a_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; 
v_a_1713_ = lean_ctor_get(v___x_1702_, 0);
lean_inc(v_a_1713_);
lean_dec_ref_known(v___x_1702_, 1);
v___x_1714_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__11));
lean_inc(v_json_1687_);
v___x_1715_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(v_json_1687_, v___x_1714_);
if (lean_ptr_tag(v___x_1715_) == 0)
{
lean_object* v_a_1716_; lean_object* v___x_1718_; uint8_t v_isShared_1719_; uint8_t v_isSharedCheck_1725_; 
lean_dec(v_a_1713_);
lean_dec(v_a_1700_);
lean_dec(v_json_1687_);
v_a_1716_ = lean_ctor_get(v___x_1715_, 0);
v_isSharedCheck_1725_ = !lean_is_exclusive(v___x_1715_);
if (v_isSharedCheck_1725_ == 0)
{
v___x_1718_ = v___x_1715_;
v_isShared_1719_ = v_isSharedCheck_1725_;
goto v_resetjp_1717_;
}
else
{
lean_inc(v_a_1716_);
lean_dec(v___x_1715_);
v___x_1718_ = lean_box(0);
v_isShared_1719_ = v_isSharedCheck_1725_;
goto v_resetjp_1717_;
}
v_resetjp_1717_:
{
lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1723_; 
v___x_1720_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__15, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__15_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__15);
v___x_1721_ = lean_string_append(v___x_1720_, v_a_1716_);
lean_dec(v_a_1716_);
if (v_isShared_1719_ == 0)
{
lean_ctor_set(v___x_1718_, 0, v___x_1721_);
v___x_1723_ = v___x_1718_;
goto v_reusejp_1722_;
}
else
{
lean_object* v_reuseFailAlloc_1724_; 
v_reuseFailAlloc_1724_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1724_, 0, v___x_1721_);
v___x_1723_ = v_reuseFailAlloc_1724_;
goto v_reusejp_1722_;
}
v_reusejp_1722_:
{
return v___x_1723_;
}
}
}
else
{
lean_object* v_a_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; 
v_a_1726_ = lean_ctor_get(v___x_1715_, 0);
lean_inc(v_a_1726_);
lean_dec_ref_known(v___x_1715_, 1);
v___x_1727_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__16));
lean_inc(v_json_1687_);
v___x_1728_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0(v_json_1687_, v___x_1727_);
if (lean_ptr_tag(v___x_1728_) == 0)
{
lean_object* v_a_1729_; lean_object* v___x_1731_; uint8_t v_isShared_1732_; uint8_t v_isSharedCheck_1738_; 
lean_dec(v_a_1726_);
lean_dec(v_a_1713_);
lean_dec(v_a_1700_);
lean_dec(v_json_1687_);
v_a_1729_ = lean_ctor_get(v___x_1728_, 0);
v_isSharedCheck_1738_ = !lean_is_exclusive(v___x_1728_);
if (v_isSharedCheck_1738_ == 0)
{
v___x_1731_ = v___x_1728_;
v_isShared_1732_ = v_isSharedCheck_1738_;
goto v_resetjp_1730_;
}
else
{
lean_inc(v_a_1729_);
lean_dec(v___x_1728_);
v___x_1731_ = lean_box(0);
v_isShared_1732_ = v_isSharedCheck_1738_;
goto v_resetjp_1730_;
}
v_resetjp_1730_:
{
lean_object* v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1736_; 
v___x_1733_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__20, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__20_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__20);
v___x_1734_ = lean_string_append(v___x_1733_, v_a_1729_);
lean_dec(v_a_1729_);
if (v_isShared_1732_ == 0)
{
lean_ctor_set(v___x_1731_, 0, v___x_1734_);
v___x_1736_ = v___x_1731_;
goto v_reusejp_1735_;
}
else
{
lean_object* v_reuseFailAlloc_1737_; 
v_reuseFailAlloc_1737_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1737_, 0, v___x_1734_);
v___x_1736_ = v_reuseFailAlloc_1737_;
goto v_reusejp_1735_;
}
v_reusejp_1735_:
{
return v___x_1736_;
}
}
}
else
{
lean_object* v_a_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; 
v_a_1739_ = lean_ctor_get(v___x_1728_, 0);
lean_inc(v_a_1739_);
lean_dec_ref_known(v___x_1728_, 1);
v___x_1740_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__21));
lean_inc(v_json_1687_);
v___x_1741_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(v_json_1687_, v___x_1740_);
if (lean_ptr_tag(v___x_1741_) == 0)
{
lean_object* v_a_1742_; lean_object* v___x_1744_; uint8_t v_isShared_1745_; uint8_t v_isSharedCheck_1751_; 
lean_dec(v_a_1739_);
lean_dec(v_a_1726_);
lean_dec(v_a_1713_);
lean_dec(v_a_1700_);
lean_dec(v_json_1687_);
v_a_1742_ = lean_ctor_get(v___x_1741_, 0);
v_isSharedCheck_1751_ = !lean_is_exclusive(v___x_1741_);
if (v_isSharedCheck_1751_ == 0)
{
v___x_1744_ = v___x_1741_;
v_isShared_1745_ = v_isSharedCheck_1751_;
goto v_resetjp_1743_;
}
else
{
lean_inc(v_a_1742_);
lean_dec(v___x_1741_);
v___x_1744_ = lean_box(0);
v_isShared_1745_ = v_isSharedCheck_1751_;
goto v_resetjp_1743_;
}
v_resetjp_1743_:
{
lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1749_; 
v___x_1746_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__25, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__25_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__25);
v___x_1747_ = lean_string_append(v___x_1746_, v_a_1742_);
lean_dec(v_a_1742_);
if (v_isShared_1745_ == 0)
{
lean_ctor_set(v___x_1744_, 0, v___x_1747_);
v___x_1749_ = v___x_1744_;
goto v_reusejp_1748_;
}
else
{
lean_object* v_reuseFailAlloc_1750_; 
v_reuseFailAlloc_1750_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1750_, 0, v___x_1747_);
v___x_1749_ = v_reuseFailAlloc_1750_;
goto v_reusejp_1748_;
}
v_reusejp_1748_:
{
return v___x_1749_;
}
}
}
else
{
lean_object* v_a_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; 
v_a_1752_ = lean_ctor_get(v___x_1741_, 0);
lean_inc(v_a_1752_);
lean_dec_ref_known(v___x_1741_, 1);
v___x_1753_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__26));
lean_inc(v_json_1687_);
v___x_1754_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(v_json_1687_, v___x_1753_);
if (lean_ptr_tag(v___x_1754_) == 0)
{
lean_object* v_a_1755_; lean_object* v___x_1757_; uint8_t v_isShared_1758_; uint8_t v_isSharedCheck_1764_; 
lean_dec(v_a_1752_);
lean_dec(v_a_1739_);
lean_dec(v_a_1726_);
lean_dec(v_a_1713_);
lean_dec(v_a_1700_);
lean_dec(v_json_1687_);
v_a_1755_ = lean_ctor_get(v___x_1754_, 0);
v_isSharedCheck_1764_ = !lean_is_exclusive(v___x_1754_);
if (v_isSharedCheck_1764_ == 0)
{
v___x_1757_ = v___x_1754_;
v_isShared_1758_ = v_isSharedCheck_1764_;
goto v_resetjp_1756_;
}
else
{
lean_inc(v_a_1755_);
lean_dec(v___x_1754_);
v___x_1757_ = lean_box(0);
v_isShared_1758_ = v_isSharedCheck_1764_;
goto v_resetjp_1756_;
}
v_resetjp_1756_:
{
lean_object* v___x_1759_; lean_object* v___x_1760_; lean_object* v___x_1762_; 
v___x_1759_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__30, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__30_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__30);
v___x_1760_ = lean_string_append(v___x_1759_, v_a_1755_);
lean_dec(v_a_1755_);
if (v_isShared_1758_ == 0)
{
lean_ctor_set(v___x_1757_, 0, v___x_1760_);
v___x_1762_ = v___x_1757_;
goto v_reusejp_1761_;
}
else
{
lean_object* v_reuseFailAlloc_1763_; 
v_reuseFailAlloc_1763_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1763_, 0, v___x_1760_);
v___x_1762_ = v_reuseFailAlloc_1763_;
goto v_reusejp_1761_;
}
v_reusejp_1761_:
{
return v___x_1762_;
}
}
}
else
{
lean_object* v_a_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; 
v_a_1765_ = lean_ctor_get(v___x_1754_, 0);
lean_inc(v_a_1765_);
lean_dec_ref_known(v___x_1754_, 1);
v___x_1766_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__31));
lean_inc(v_json_1687_);
v___x_1767_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(v_json_1687_, v___x_1766_);
if (lean_ptr_tag(v___x_1767_) == 0)
{
lean_object* v_a_1768_; lean_object* v___x_1770_; uint8_t v_isShared_1771_; uint8_t v_isSharedCheck_1777_; 
lean_dec(v_a_1765_);
lean_dec(v_a_1752_);
lean_dec(v_a_1739_);
lean_dec(v_a_1726_);
lean_dec(v_a_1713_);
lean_dec(v_a_1700_);
lean_dec(v_json_1687_);
v_a_1768_ = lean_ctor_get(v___x_1767_, 0);
v_isSharedCheck_1777_ = !lean_is_exclusive(v___x_1767_);
if (v_isSharedCheck_1777_ == 0)
{
v___x_1770_ = v___x_1767_;
v_isShared_1771_ = v_isSharedCheck_1777_;
goto v_resetjp_1769_;
}
else
{
lean_inc(v_a_1768_);
lean_dec(v___x_1767_);
v___x_1770_ = lean_box(0);
v_isShared_1771_ = v_isSharedCheck_1777_;
goto v_resetjp_1769_;
}
v_resetjp_1769_:
{
lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1775_; 
v___x_1772_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__35, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__35_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__35);
v___x_1773_ = lean_string_append(v___x_1772_, v_a_1768_);
lean_dec(v_a_1768_);
if (v_isShared_1771_ == 0)
{
lean_ctor_set(v___x_1770_, 0, v___x_1773_);
v___x_1775_ = v___x_1770_;
goto v_reusejp_1774_;
}
else
{
lean_object* v_reuseFailAlloc_1776_; 
v_reuseFailAlloc_1776_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1776_, 0, v___x_1773_);
v___x_1775_ = v_reuseFailAlloc_1776_;
goto v_reusejp_1774_;
}
v_reusejp_1774_:
{
return v___x_1775_;
}
}
}
else
{
lean_object* v_a_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; 
v_a_1778_ = lean_ctor_get(v___x_1767_, 0);
lean_inc(v_a_1778_);
lean_dec_ref_known(v___x_1767_, 1);
v___x_1779_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_1780_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(v_json_1687_, v___x_1779_);
if (lean_ptr_tag(v___x_1780_) == 0)
{
lean_object* v_a_1781_; lean_object* v___x_1783_; uint8_t v_isShared_1784_; uint8_t v_isSharedCheck_1790_; 
lean_dec(v_a_1778_);
lean_dec(v_a_1765_);
lean_dec(v_a_1752_);
lean_dec(v_a_1739_);
lean_dec(v_a_1726_);
lean_dec(v_a_1713_);
lean_dec(v_a_1700_);
v_a_1781_ = lean_ctor_get(v___x_1780_, 0);
v_isSharedCheck_1790_ = !lean_is_exclusive(v___x_1780_);
if (v_isSharedCheck_1790_ == 0)
{
v___x_1783_ = v___x_1780_;
v_isShared_1784_ = v_isSharedCheck_1790_;
goto v_resetjp_1782_;
}
else
{
lean_inc(v_a_1781_);
lean_dec(v___x_1780_);
v___x_1783_ = lean_box(0);
v_isShared_1784_ = v_isSharedCheck_1790_;
goto v_resetjp_1782_;
}
v_resetjp_1782_:
{
lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1788_; 
v___x_1785_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__37, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__37_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__37);
v___x_1786_ = lean_string_append(v___x_1785_, v_a_1781_);
lean_dec(v_a_1781_);
if (v_isShared_1784_ == 0)
{
lean_ctor_set(v___x_1783_, 0, v___x_1786_);
v___x_1788_ = v___x_1783_;
goto v_reusejp_1787_;
}
else
{
lean_object* v_reuseFailAlloc_1789_; 
v_reuseFailAlloc_1789_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1789_, 0, v___x_1786_);
v___x_1788_ = v_reuseFailAlloc_1789_;
goto v_reusejp_1787_;
}
v_reusejp_1787_:
{
return v___x_1788_;
}
}
}
else
{
lean_object* v_a_1791_; lean_object* v___x_1793_; uint8_t v_isShared_1794_; uint8_t v_isSharedCheck_1799_; 
v_a_1791_ = lean_ctor_get(v___x_1780_, 0);
v_isSharedCheck_1799_ = !lean_is_exclusive(v___x_1780_);
if (v_isSharedCheck_1799_ == 0)
{
v___x_1793_ = v___x_1780_;
v_isShared_1794_ = v_isSharedCheck_1799_;
goto v_resetjp_1792_;
}
else
{
lean_inc(v_a_1791_);
lean_dec(v___x_1780_);
v___x_1793_ = lean_box(0);
v_isShared_1794_ = v_isSharedCheck_1799_;
goto v_resetjp_1792_;
}
v_resetjp_1792_:
{
lean_object* v___x_1795_; lean_object* v___x_1797_; 
v___x_1795_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_1795_, 0, v_a_1700_);
lean_ctor_set(v___x_1795_, 1, v_a_1713_);
lean_ctor_set(v___x_1795_, 2, v_a_1726_);
lean_ctor_set(v___x_1795_, 3, v_a_1739_);
lean_ctor_set(v___x_1795_, 4, v_a_1752_);
lean_ctor_set(v___x_1795_, 5, v_a_1765_);
lean_ctor_set(v___x_1795_, 6, v_a_1778_);
lean_ctor_set(v___x_1795_, 7, v_a_1791_);
if (v_isShared_1794_ == 0)
{
lean_ctor_set(v___x_1793_, 0, v___x_1795_);
v___x_1797_ = v___x_1793_;
goto v_reusejp_1796_;
}
else
{
lean_object* v_reuseFailAlloc_1798_; 
v_reuseFailAlloc_1798_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1798_, 0, v___x_1795_);
v___x_1797_ = v_reuseFailAlloc_1798_;
goto v_reusejp_1796_;
}
v_reusejp_1796_:
{
return v___x_1797_;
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
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFuncTable_toJson_spec__0_spec__0(size_t v_sz_1802_, size_t v_i_1803_, lean_object* v_bs_1804_){
_start:
{
uint8_t v___x_1805_; 
v___x_1805_ = lean_usize_dec_lt(v_i_1803_, v_sz_1802_);
if (v___x_1805_ == 0)
{
return v_bs_1804_;
}
else
{
lean_object* v_v_1806_; lean_object* v___x_1807_; lean_object* v_bs_x27_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; size_t v___x_1811_; size_t v___x_1812_; lean_object* v___x_1813_; 
v_v_1806_ = lean_array_uget(v_bs_1804_, v_i_1803_);
v___x_1807_ = lean_unsigned_to_nat(0u);
v_bs_x27_1808_ = lean_array_uset(v_bs_1804_, v_i_1803_, v___x_1807_);
v___x_1809_ = l_Lean_JsonNumber_fromInt(v_v_1806_);
v___x_1810_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1810_, 0, v___x_1809_);
v___x_1811_ = ((size_t)1ULL);
v___x_1812_ = lean_usize_add(v_i_1803_, v___x_1811_);
v___x_1813_ = lean_array_uset(v_bs_x27_1808_, v_i_1803_, v___x_1810_);
v_i_1803_ = v___x_1812_;
v_bs_1804_ = v___x_1813_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFuncTable_toJson_spec__0_spec__0___boxed(lean_object* v_sz_1815_, lean_object* v_i_1816_, lean_object* v_bs_1817_){
_start:
{
size_t v_sz_boxed_1818_; size_t v_i_boxed_1819_; lean_object* v_res_1820_; 
v_sz_boxed_1818_ = lean_unbox_usize(v_sz_1815_);
lean_dec(v_sz_1815_);
v_i_boxed_1819_ = lean_unbox_usize(v_i_1816_);
lean_dec(v_i_1816_);
v_res_1820_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFuncTable_toJson_spec__0_spec__0(v_sz_boxed_1818_, v_i_boxed_1819_, v_bs_1817_);
return v_res_1820_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonFuncTable_toJson_spec__0(lean_object* v_a_1821_){
_start:
{
size_t v_sz_1822_; size_t v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; 
v_sz_1822_ = lean_array_size(v_a_1821_);
v___x_1823_ = ((size_t)0ULL);
v___x_1824_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFuncTable_toJson_spec__0_spec__0(v_sz_1822_, v___x_1823_, v_a_1821_);
v___x_1825_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1825_, 0, v___x_1824_);
return v___x_1825_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonFuncTable_toJson(lean_object* v_x_1826_){
_start:
{
lean_object* v_name_1827_; lean_object* v_isJS_1828_; lean_object* v_relevantForJS_1829_; lean_object* v_resource_1830_; lean_object* v_fileName_1831_; lean_object* v_lineNumber_1832_; lean_object* v_columnNumber_1833_; lean_object* v_length_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; 
v_name_1827_ = lean_ctor_get(v_x_1826_, 0);
lean_inc_ref(v_name_1827_);
v_isJS_1828_ = lean_ctor_get(v_x_1826_, 1);
lean_inc_ref(v_isJS_1828_);
v_relevantForJS_1829_ = lean_ctor_get(v_x_1826_, 2);
lean_inc_ref(v_relevantForJS_1829_);
v_resource_1830_ = lean_ctor_get(v_x_1826_, 3);
lean_inc_ref(v_resource_1830_);
v_fileName_1831_ = lean_ctor_get(v_x_1826_, 4);
lean_inc_ref(v_fileName_1831_);
v_lineNumber_1832_ = lean_ctor_get(v_x_1826_, 5);
lean_inc_ref(v_lineNumber_1832_);
v_columnNumber_1833_ = lean_ctor_get(v_x_1826_, 6);
lean_inc_ref(v_columnNumber_1833_);
v_length_1834_ = lean_ctor_get(v_x_1826_, 7);
lean_inc(v_length_1834_);
lean_dec_ref(v_x_1826_);
v___x_1835_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0));
v___x_1836_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(v_name_1827_);
v___x_1837_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1837_, 0, v___x_1835_);
lean_ctor_set(v___x_1837_, 1, v___x_1836_);
v___x_1838_ = lean_box(0);
v___x_1839_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1839_, 0, v___x_1837_);
lean_ctor_set(v___x_1839_, 1, v___x_1838_);
v___x_1840_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__6));
v___x_1841_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1(v_isJS_1828_);
v___x_1842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1842_, 0, v___x_1840_);
lean_ctor_set(v___x_1842_, 1, v___x_1841_);
v___x_1843_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1843_, 0, v___x_1842_);
lean_ctor_set(v___x_1843_, 1, v___x_1838_);
v___x_1844_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__11));
v___x_1845_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1(v_relevantForJS_1829_);
v___x_1846_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1846_, 0, v___x_1844_);
lean_ctor_set(v___x_1846_, 1, v___x_1845_);
v___x_1847_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1847_, 0, v___x_1846_);
lean_ctor_set(v___x_1847_, 1, v___x_1838_);
v___x_1848_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__16));
v___x_1849_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonFuncTable_toJson_spec__0(v_resource_1830_);
v___x_1850_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1850_, 0, v___x_1848_);
lean_ctor_set(v___x_1850_, 1, v___x_1849_);
v___x_1851_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1851_, 0, v___x_1850_);
lean_ctor_set(v___x_1851_, 1, v___x_1838_);
v___x_1852_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__21));
v___x_1853_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(v_fileName_1831_);
v___x_1854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1854_, 0, v___x_1852_);
lean_ctor_set(v___x_1854_, 1, v___x_1853_);
v___x_1855_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1855_, 0, v___x_1854_);
lean_ctor_set(v___x_1855_, 1, v___x_1838_);
v___x_1856_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__26));
v___x_1857_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(v_lineNumber_1832_);
v___x_1858_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1858_, 0, v___x_1856_);
lean_ctor_set(v___x_1858_, 1, v___x_1857_);
v___x_1859_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1859_, 0, v___x_1858_);
lean_ctor_set(v___x_1859_, 1, v___x_1838_);
v___x_1860_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__31));
v___x_1861_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(v_columnNumber_1833_);
v___x_1862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1862_, 0, v___x_1860_);
lean_ctor_set(v___x_1862_, 1, v___x_1861_);
v___x_1863_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1863_, 0, v___x_1862_);
lean_ctor_set(v___x_1863_, 1, v___x_1838_);
v___x_1864_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_1865_ = l_Lean_JsonNumber_fromNat(v_length_1834_);
v___x_1866_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1866_, 0, v___x_1865_);
v___x_1867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1867_, 0, v___x_1864_);
lean_ctor_set(v___x_1867_, 1, v___x_1866_);
v___x_1868_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1868_, 0, v___x_1867_);
lean_ctor_set(v___x_1868_, 1, v___x_1838_);
v___x_1869_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1869_, 0, v___x_1868_);
lean_ctor_set(v___x_1869_, 1, v___x_1838_);
v___x_1870_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1870_, 0, v___x_1863_);
lean_ctor_set(v___x_1870_, 1, v___x_1869_);
v___x_1871_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1871_, 0, v___x_1859_);
lean_ctor_set(v___x_1871_, 1, v___x_1870_);
v___x_1872_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1872_, 0, v___x_1855_);
lean_ctor_set(v___x_1872_, 1, v___x_1871_);
v___x_1873_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1873_, 0, v___x_1851_);
lean_ctor_set(v___x_1873_, 1, v___x_1872_);
v___x_1874_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1874_, 0, v___x_1847_);
lean_ctor_set(v___x_1874_, 1, v___x_1873_);
v___x_1875_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1875_, 0, v___x_1843_);
lean_ctor_set(v___x_1875_, 1, v___x_1874_);
v___x_1876_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1876_, 0, v___x_1839_);
lean_ctor_set(v___x_1876_, 1, v___x_1875_);
v___x_1877_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_1878_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_1876_, v___x_1877_);
v___x_1879_ = l_Lean_Json_mkObj(v___x_1878_);
lean_dec(v___x_1878_);
return v___x_1879_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__1(lean_object* v_x_1884_){
_start:
{
if (lean_obj_tag(v_x_1884_) == 0)
{
lean_object* v___x_1885_; 
v___x_1885_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__1___closed__0));
return v___x_1885_;
}
else
{
lean_object* v___x_1886_; lean_object* v___x_1887_; 
v___x_1886_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1886_, 0, v_x_1884_);
v___x_1887_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1887_, 0, v___x_1886_);
return v___x_1887_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__2(size_t v_sz_1888_, size_t v_i_1889_, lean_object* v_bs_1890_){
_start:
{
uint8_t v___x_1891_; 
v___x_1891_ = lean_usize_dec_lt(v_i_1889_, v_sz_1888_);
if (v___x_1891_ == 0)
{
lean_object* v___x_1892_; 
v___x_1892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1892_, 0, v_bs_1890_);
return v___x_1892_;
}
else
{
lean_object* v_v_1893_; lean_object* v___x_1894_; 
v_v_1893_ = lean_array_uget_borrowed(v_bs_1890_, v_i_1889_);
lean_inc(v_v_1893_);
v___x_1894_ = l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__1(v_v_1893_);
if (lean_ptr_tag(v___x_1894_) == 0)
{
lean_object* v_a_1895_; lean_object* v___x_1897_; uint8_t v_isShared_1898_; uint8_t v_isSharedCheck_1902_; 
lean_dec_ref(v_bs_1890_);
v_a_1895_ = lean_ctor_get(v___x_1894_, 0);
v_isSharedCheck_1902_ = !lean_is_exclusive(v___x_1894_);
if (v_isSharedCheck_1902_ == 0)
{
v___x_1897_ = v___x_1894_;
v_isShared_1898_ = v_isSharedCheck_1902_;
goto v_resetjp_1896_;
}
else
{
lean_inc(v_a_1895_);
lean_dec(v___x_1894_);
v___x_1897_ = lean_box(0);
v_isShared_1898_ = v_isSharedCheck_1902_;
goto v_resetjp_1896_;
}
v_resetjp_1896_:
{
lean_object* v___x_1900_; 
if (v_isShared_1898_ == 0)
{
v___x_1900_ = v___x_1897_;
goto v_reusejp_1899_;
}
else
{
lean_object* v_reuseFailAlloc_1901_; 
v_reuseFailAlloc_1901_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1901_, 0, v_a_1895_);
v___x_1900_ = v_reuseFailAlloc_1901_;
goto v_reusejp_1899_;
}
v_reusejp_1899_:
{
return v___x_1900_;
}
}
}
else
{
lean_object* v_a_1903_; lean_object* v___x_1904_; lean_object* v_bs_x27_1905_; size_t v___x_1906_; size_t v___x_1907_; lean_object* v___x_1908_; 
v_a_1903_ = lean_ctor_get(v___x_1894_, 0);
lean_inc(v_a_1903_);
lean_dec_ref_known(v___x_1894_, 1);
v___x_1904_ = lean_unsigned_to_nat(0u);
v_bs_x27_1905_ = lean_array_uset(v_bs_1890_, v_i_1889_, v___x_1904_);
v___x_1906_ = ((size_t)1ULL);
v___x_1907_ = lean_usize_add(v_i_1889_, v___x_1906_);
v___x_1908_ = lean_array_uset(v_bs_x27_1905_, v_i_1889_, v_a_1903_);
v_i_1889_ = v___x_1907_;
v_bs_1890_ = v___x_1908_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__2___boxed(lean_object* v_sz_1910_, lean_object* v_i_1911_, lean_object* v_bs_1912_){
_start:
{
size_t v_sz_boxed_1913_; size_t v_i_boxed_1914_; lean_object* v_res_1915_; 
v_sz_boxed_1913_ = lean_unbox_usize(v_sz_1910_);
lean_dec(v_sz_1910_);
v_i_boxed_1914_ = lean_unbox_usize(v_i_1911_);
lean_dec(v_i_1911_);
v_res_1915_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__2(v_sz_boxed_1913_, v_i_boxed_1914_, v_bs_1912_);
return v_res_1915_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0(lean_object* v_x_1916_){
_start:
{
if (lean_obj_tag(v_x_1916_) == 4)
{
lean_object* v_elems_1917_; size_t v_sz_1918_; size_t v___x_1919_; lean_object* v___x_1920_; 
v_elems_1917_ = lean_ctor_get(v_x_1916_, 0);
lean_inc_ref(v_elems_1917_);
lean_dec_ref_known(v_x_1916_, 1);
v_sz_1918_ = lean_array_size(v_elems_1917_);
v___x_1919_ = ((size_t)0ULL);
v___x_1920_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__2(v_sz_1918_, v___x_1919_, v_elems_1917_);
return v___x_1920_;
}
else
{
lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; 
v___x_1921_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_1922_ = lean_unsigned_to_nat(80u);
v___x_1923_ = l_Lean_Json_pretty(v_x_1916_, v___x_1922_);
v___x_1924_ = lean_string_append(v___x_1921_, v___x_1923_);
lean_dec_ref(v___x_1923_);
v___x_1925_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_1926_ = lean_string_append(v___x_1924_, v___x_1925_);
v___x_1927_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1927_, 0, v___x_1926_);
return v___x_1927_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0(lean_object* v_j_1928_, lean_object* v_k_1929_){
_start:
{
lean_object* v___x_1930_; lean_object* v___x_1931_; 
v___x_1930_ = l_Lean_Json_getObjValD(v_j_1928_, v_k_1929_);
v___x_1931_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0(v___x_1930_);
return v___x_1931_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0___boxed(lean_object* v_j_1932_, lean_object* v_k_1933_){
_start:
{
lean_object* v_res_1934_; 
v_res_1934_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0(v_j_1932_, v_k_1933_);
lean_dec_ref(v_k_1933_);
return v_res_1934_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__3(void){
_start:
{
uint8_t v___x_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; 
v___x_1941_ = 1;
v___x_1942_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__2));
v___x_1943_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1942_, v___x_1941_);
return v___x_1943_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4(void){
_start:
{
lean_object* v___x_1944_; lean_object* v___x_1945_; lean_object* v___x_1946_; 
v___x_1944_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_1945_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__3);
v___x_1946_ = lean_string_append(v___x_1945_, v___x_1944_);
return v___x_1946_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__6(void){
_start:
{
uint8_t v___x_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; 
v___x_1949_ = 1;
v___x_1950_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__5));
v___x_1951_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1950_, v___x_1949_);
return v___x_1951_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__7(void){
_start:
{
lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; 
v___x_1952_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__6, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__6);
v___x_1953_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_1954_ = lean_string_append(v___x_1953_, v___x_1952_);
return v___x_1954_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__8(void){
_start:
{
lean_object* v___x_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; 
v___x_1955_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1956_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__7, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__7);
v___x_1957_ = lean_string_append(v___x_1956_, v___x_1955_);
return v___x_1957_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__11(void){
_start:
{
uint8_t v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; 
v___x_1961_ = 1;
v___x_1962_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__10));
v___x_1963_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1962_, v___x_1961_);
return v___x_1963_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__12(void){
_start:
{
lean_object* v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; 
v___x_1964_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__11, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__11_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__11);
v___x_1965_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_1966_ = lean_string_append(v___x_1965_, v___x_1964_);
return v___x_1966_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__13(void){
_start:
{
lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; 
v___x_1967_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1968_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__12, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__12_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__12);
v___x_1969_ = lean_string_append(v___x_1968_, v___x_1967_);
return v___x_1969_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__14(void){
_start:
{
lean_object* v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; 
v___x_1970_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__11, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__11_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__11);
v___x_1971_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_1972_ = lean_string_append(v___x_1971_, v___x_1970_);
return v___x_1972_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__15(void){
_start:
{
lean_object* v___x_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; 
v___x_1973_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1974_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__14, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__14_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__14);
v___x_1975_ = lean_string_append(v___x_1974_, v___x_1973_);
return v___x_1975_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__16(void){
_start:
{
lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; 
v___x_1976_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__16, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__16_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__16);
v___x_1977_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_1978_ = lean_string_append(v___x_1977_, v___x_1976_);
return v___x_1978_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__17(void){
_start:
{
lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; 
v___x_1979_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1980_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__16, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__16_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__16);
v___x_1981_ = lean_string_append(v___x_1980_, v___x_1979_);
return v___x_1981_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__20(void){
_start:
{
uint8_t v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; 
v___x_1985_ = 1;
v___x_1986_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__19));
v___x_1987_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1986_, v___x_1985_);
return v___x_1987_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__21(void){
_start:
{
lean_object* v___x_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; 
v___x_1988_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__20, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__20_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__20);
v___x_1989_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_1990_ = lean_string_append(v___x_1989_, v___x_1988_);
return v___x_1990_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__22(void){
_start:
{
lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; 
v___x_1991_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1992_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__21, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__21_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__21);
v___x_1993_ = lean_string_append(v___x_1992_, v___x_1991_);
return v___x_1993_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__25(void){
_start:
{
uint8_t v___x_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; 
v___x_1997_ = 1;
v___x_1998_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__24));
v___x_1999_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1998_, v___x_1997_);
return v___x_1999_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__26(void){
_start:
{
lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; 
v___x_2000_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__25, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__25_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__25);
v___x_2001_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_2002_ = lean_string_append(v___x_2001_, v___x_2000_);
return v___x_2002_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__27(void){
_start:
{
lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; 
v___x_2003_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2004_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__26, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__26_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__26);
v___x_2005_ = lean_string_append(v___x_2004_, v___x_2003_);
return v___x_2005_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__30(void){
_start:
{
uint8_t v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; 
v___x_2009_ = 1;
v___x_2010_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__29));
v___x_2011_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2010_, v___x_2009_);
return v___x_2011_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__31(void){
_start:
{
lean_object* v___x_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; 
v___x_2012_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__30, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__30_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__30);
v___x_2013_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_2014_ = lean_string_append(v___x_2013_, v___x_2012_);
return v___x_2014_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__32(void){
_start:
{
lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; 
v___x_2015_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2016_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__31, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__31_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__31);
v___x_2017_ = lean_string_append(v___x_2016_, v___x_2015_);
return v___x_2017_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__35(void){
_start:
{
uint8_t v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; 
v___x_2021_ = 1;
v___x_2022_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__34));
v___x_2023_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2022_, v___x_2021_);
return v___x_2023_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__36(void){
_start:
{
lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; 
v___x_2024_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__35, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__35_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__35);
v___x_2025_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_2026_ = lean_string_append(v___x_2025_, v___x_2024_);
return v___x_2026_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__37(void){
_start:
{
lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___x_2029_; 
v___x_2027_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2028_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__36, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__36_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__36);
v___x_2029_ = lean_string_append(v___x_2028_, v___x_2027_);
return v___x_2029_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__40(void){
_start:
{
uint8_t v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; 
v___x_2033_ = 1;
v___x_2034_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__39));
v___x_2035_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2034_, v___x_2033_);
return v___x_2035_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__41(void){
_start:
{
lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; 
v___x_2036_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__40, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__40_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__40);
v___x_2037_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_2038_ = lean_string_append(v___x_2037_, v___x_2036_);
return v___x_2038_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__42(void){
_start:
{
lean_object* v___x_2039_; lean_object* v___x_2040_; lean_object* v___x_2041_; 
v___x_2039_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2040_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__41, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__41_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__41);
v___x_2041_ = lean_string_append(v___x_2040_, v___x_2039_);
return v___x_2041_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__45(void){
_start:
{
uint8_t v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; 
v___x_2045_ = 1;
v___x_2046_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__44));
v___x_2047_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2046_, v___x_2045_);
return v___x_2047_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__46(void){
_start:
{
lean_object* v___x_2048_; lean_object* v___x_2049_; lean_object* v___x_2050_; 
v___x_2048_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__45, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__45_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__45);
v___x_2049_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_2050_ = lean_string_append(v___x_2049_, v___x_2048_);
return v___x_2050_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__47(void){
_start:
{
lean_object* v___x_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; 
v___x_2051_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2052_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__46, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__46_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__46);
v___x_2053_ = lean_string_append(v___x_2052_, v___x_2051_);
return v___x_2053_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__48(void){
_start:
{
lean_object* v___x_2054_; lean_object* v___x_2055_; lean_object* v___x_2056_; 
v___x_2054_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26);
v___x_2055_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_2056_ = lean_string_append(v___x_2055_, v___x_2054_);
return v___x_2056_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__49(void){
_start:
{
lean_object* v___x_2057_; lean_object* v___x_2058_; lean_object* v___x_2059_; 
v___x_2057_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2058_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__48, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__48_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__48);
v___x_2059_ = lean_string_append(v___x_2058_, v___x_2057_);
return v___x_2059_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson(lean_object* v_json_2060_){
_start:
{
lean_object* v___x_2061_; lean_object* v___x_2062_; 
v___x_2061_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__0));
lean_inc(v_json_2060_);
v___x_2062_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0(v_json_2060_, v___x_2061_);
if (lean_ptr_tag(v___x_2062_) == 0)
{
lean_object* v_a_2063_; lean_object* v___x_2065_; uint8_t v_isShared_2066_; uint8_t v_isSharedCheck_2072_; 
lean_dec(v_json_2060_);
v_a_2063_ = lean_ctor_get(v___x_2062_, 0);
v_isSharedCheck_2072_ = !lean_is_exclusive(v___x_2062_);
if (v_isSharedCheck_2072_ == 0)
{
v___x_2065_ = v___x_2062_;
v_isShared_2066_ = v_isSharedCheck_2072_;
goto v_resetjp_2064_;
}
else
{
lean_inc(v_a_2063_);
lean_dec(v___x_2062_);
v___x_2065_ = lean_box(0);
v_isShared_2066_ = v_isSharedCheck_2072_;
goto v_resetjp_2064_;
}
v_resetjp_2064_:
{
lean_object* v___x_2067_; lean_object* v___x_2068_; lean_object* v___x_2070_; 
v___x_2067_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__8, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__8_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__8);
v___x_2068_ = lean_string_append(v___x_2067_, v_a_2063_);
lean_dec(v_a_2063_);
if (v_isShared_2066_ == 0)
{
lean_ctor_set(v___x_2065_, 0, v___x_2068_);
v___x_2070_ = v___x_2065_;
goto v_reusejp_2069_;
}
else
{
lean_object* v_reuseFailAlloc_2071_; 
v_reuseFailAlloc_2071_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2071_, 0, v___x_2068_);
v___x_2070_ = v_reuseFailAlloc_2071_;
goto v_reusejp_2069_;
}
v_reusejp_2069_:
{
return v___x_2070_;
}
}
}
else
{
lean_object* v_a_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; 
v_a_2073_ = lean_ctor_get(v___x_2062_, 0);
lean_inc(v_a_2073_);
lean_dec_ref_known(v___x_2062_, 1);
v___x_2074_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__9));
lean_inc(v_json_2060_);
v___x_2075_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(v_json_2060_, v___x_2074_);
if (lean_ptr_tag(v___x_2075_) == 0)
{
lean_object* v_a_2076_; lean_object* v___x_2078_; uint8_t v_isShared_2079_; uint8_t v_isSharedCheck_2085_; 
lean_dec(v_a_2073_);
lean_dec(v_json_2060_);
v_a_2076_ = lean_ctor_get(v___x_2075_, 0);
v_isSharedCheck_2085_ = !lean_is_exclusive(v___x_2075_);
if (v_isSharedCheck_2085_ == 0)
{
v___x_2078_ = v___x_2075_;
v_isShared_2079_ = v_isSharedCheck_2085_;
goto v_resetjp_2077_;
}
else
{
lean_inc(v_a_2076_);
lean_dec(v___x_2075_);
v___x_2078_ = lean_box(0);
v_isShared_2079_ = v_isSharedCheck_2085_;
goto v_resetjp_2077_;
}
v_resetjp_2077_:
{
lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___x_2083_; 
v___x_2080_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__13, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__13_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__13);
v___x_2081_ = lean_string_append(v___x_2080_, v_a_2076_);
lean_dec(v_a_2076_);
if (v_isShared_2079_ == 0)
{
lean_ctor_set(v___x_2078_, 0, v___x_2081_);
v___x_2083_ = v___x_2078_;
goto v_reusejp_2082_;
}
else
{
lean_object* v_reuseFailAlloc_2084_; 
v_reuseFailAlloc_2084_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2084_, 0, v___x_2081_);
v___x_2083_ = v_reuseFailAlloc_2084_;
goto v_reusejp_2082_;
}
v_reusejp_2082_:
{
return v___x_2083_;
}
}
}
else
{
lean_object* v_a_2086_; lean_object* v___x_2087_; lean_object* v___x_2088_; 
v_a_2086_ = lean_ctor_get(v___x_2075_, 0);
lean_inc(v_a_2086_);
lean_dec_ref_known(v___x_2075_, 1);
v___x_2087_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__9));
lean_inc(v_json_2060_);
v___x_2088_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(v_json_2060_, v___x_2087_);
if (lean_ptr_tag(v___x_2088_) == 0)
{
lean_object* v_a_2089_; lean_object* v___x_2091_; uint8_t v_isShared_2092_; uint8_t v_isSharedCheck_2098_; 
lean_dec(v_a_2086_);
lean_dec(v_a_2073_);
lean_dec(v_json_2060_);
v_a_2089_ = lean_ctor_get(v___x_2088_, 0);
v_isSharedCheck_2098_ = !lean_is_exclusive(v___x_2088_);
if (v_isSharedCheck_2098_ == 0)
{
v___x_2091_ = v___x_2088_;
v_isShared_2092_ = v_isSharedCheck_2098_;
goto v_resetjp_2090_;
}
else
{
lean_inc(v_a_2089_);
lean_dec(v___x_2088_);
v___x_2091_ = lean_box(0);
v_isShared_2092_ = v_isSharedCheck_2098_;
goto v_resetjp_2090_;
}
v_resetjp_2090_:
{
lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2096_; 
v___x_2093_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__15, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__15_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__15);
v___x_2094_ = lean_string_append(v___x_2093_, v_a_2089_);
lean_dec(v_a_2089_);
if (v_isShared_2092_ == 0)
{
lean_ctor_set(v___x_2091_, 0, v___x_2094_);
v___x_2096_ = v___x_2091_;
goto v_reusejp_2095_;
}
else
{
lean_object* v_reuseFailAlloc_2097_; 
v_reuseFailAlloc_2097_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2097_, 0, v___x_2094_);
v___x_2096_ = v_reuseFailAlloc_2097_;
goto v_reusejp_2095_;
}
v_reusejp_2095_:
{
return v___x_2096_;
}
}
}
else
{
lean_object* v_a_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; 
v_a_2099_ = lean_ctor_get(v___x_2088_, 0);
lean_inc(v_a_2099_);
lean_dec_ref_known(v___x_2088_, 1);
v___x_2100_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__14));
lean_inc(v_json_2060_);
v___x_2101_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(v_json_2060_, v___x_2100_);
if (lean_ptr_tag(v___x_2101_) == 0)
{
lean_object* v_a_2102_; lean_object* v___x_2104_; uint8_t v_isShared_2105_; uint8_t v_isSharedCheck_2111_; 
lean_dec(v_a_2099_);
lean_dec(v_a_2086_);
lean_dec(v_a_2073_);
lean_dec(v_json_2060_);
v_a_2102_ = lean_ctor_get(v___x_2101_, 0);
v_isSharedCheck_2111_ = !lean_is_exclusive(v___x_2101_);
if (v_isSharedCheck_2111_ == 0)
{
v___x_2104_ = v___x_2101_;
v_isShared_2105_ = v_isSharedCheck_2111_;
goto v_resetjp_2103_;
}
else
{
lean_inc(v_a_2102_);
lean_dec(v___x_2101_);
v___x_2104_ = lean_box(0);
v_isShared_2105_ = v_isSharedCheck_2111_;
goto v_resetjp_2103_;
}
v_resetjp_2103_:
{
lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2109_; 
v___x_2106_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__17, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__17_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__17);
v___x_2107_ = lean_string_append(v___x_2106_, v_a_2102_);
lean_dec(v_a_2102_);
if (v_isShared_2105_ == 0)
{
lean_ctor_set(v___x_2104_, 0, v___x_2107_);
v___x_2109_ = v___x_2104_;
goto v_reusejp_2108_;
}
else
{
lean_object* v_reuseFailAlloc_2110_; 
v_reuseFailAlloc_2110_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2110_, 0, v___x_2107_);
v___x_2109_ = v_reuseFailAlloc_2110_;
goto v_reusejp_2108_;
}
v_reusejp_2108_:
{
return v___x_2109_;
}
}
}
else
{
lean_object* v_a_2112_; lean_object* v___x_2113_; lean_object* v___x_2114_; 
v_a_2112_ = lean_ctor_get(v___x_2101_, 0);
lean_inc(v_a_2112_);
lean_dec_ref_known(v___x_2101_, 1);
v___x_2113_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__18));
lean_inc(v_json_2060_);
v___x_2114_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(v_json_2060_, v___x_2113_);
if (lean_ptr_tag(v___x_2114_) == 0)
{
lean_object* v_a_2115_; lean_object* v___x_2117_; uint8_t v_isShared_2118_; uint8_t v_isSharedCheck_2124_; 
lean_dec(v_a_2112_);
lean_dec(v_a_2099_);
lean_dec(v_a_2086_);
lean_dec(v_a_2073_);
lean_dec(v_json_2060_);
v_a_2115_ = lean_ctor_get(v___x_2114_, 0);
v_isSharedCheck_2124_ = !lean_is_exclusive(v___x_2114_);
if (v_isSharedCheck_2124_ == 0)
{
v___x_2117_ = v___x_2114_;
v_isShared_2118_ = v_isSharedCheck_2124_;
goto v_resetjp_2116_;
}
else
{
lean_inc(v_a_2115_);
lean_dec(v___x_2114_);
v___x_2117_ = lean_box(0);
v_isShared_2118_ = v_isSharedCheck_2124_;
goto v_resetjp_2116_;
}
v_resetjp_2116_:
{
lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2122_; 
v___x_2119_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__22, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__22_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__22);
v___x_2120_ = lean_string_append(v___x_2119_, v_a_2115_);
lean_dec(v_a_2115_);
if (v_isShared_2118_ == 0)
{
lean_ctor_set(v___x_2117_, 0, v___x_2120_);
v___x_2122_ = v___x_2117_;
goto v_reusejp_2121_;
}
else
{
lean_object* v_reuseFailAlloc_2123_; 
v_reuseFailAlloc_2123_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2123_, 0, v___x_2120_);
v___x_2122_ = v_reuseFailAlloc_2123_;
goto v_reusejp_2121_;
}
v_reusejp_2121_:
{
return v___x_2122_;
}
}
}
else
{
lean_object* v_a_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; 
v_a_2125_ = lean_ctor_get(v___x_2114_, 0);
lean_inc(v_a_2125_);
lean_dec_ref_known(v___x_2114_, 1);
v___x_2126_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__23));
lean_inc(v_json_2060_);
v___x_2127_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0(v_json_2060_, v___x_2126_);
if (lean_ptr_tag(v___x_2127_) == 0)
{
lean_object* v_a_2128_; lean_object* v___x_2130_; uint8_t v_isShared_2131_; uint8_t v_isSharedCheck_2137_; 
lean_dec(v_a_2125_);
lean_dec(v_a_2112_);
lean_dec(v_a_2099_);
lean_dec(v_a_2086_);
lean_dec(v_a_2073_);
lean_dec(v_json_2060_);
v_a_2128_ = lean_ctor_get(v___x_2127_, 0);
v_isSharedCheck_2137_ = !lean_is_exclusive(v___x_2127_);
if (v_isSharedCheck_2137_ == 0)
{
v___x_2130_ = v___x_2127_;
v_isShared_2131_ = v_isSharedCheck_2137_;
goto v_resetjp_2129_;
}
else
{
lean_inc(v_a_2128_);
lean_dec(v___x_2127_);
v___x_2130_ = lean_box(0);
v_isShared_2131_ = v_isSharedCheck_2137_;
goto v_resetjp_2129_;
}
v_resetjp_2129_:
{
lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2135_; 
v___x_2132_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__27, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__27_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__27);
v___x_2133_ = lean_string_append(v___x_2132_, v_a_2128_);
lean_dec(v_a_2128_);
if (v_isShared_2131_ == 0)
{
lean_ctor_set(v___x_2130_, 0, v___x_2133_);
v___x_2135_ = v___x_2130_;
goto v_reusejp_2134_;
}
else
{
lean_object* v_reuseFailAlloc_2136_; 
v_reuseFailAlloc_2136_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2136_, 0, v___x_2133_);
v___x_2135_ = v_reuseFailAlloc_2136_;
goto v_reusejp_2134_;
}
v_reusejp_2134_:
{
return v___x_2135_;
}
}
}
else
{
lean_object* v_a_2138_; lean_object* v___x_2139_; lean_object* v___x_2140_; 
v_a_2138_ = lean_ctor_get(v___x_2127_, 0);
lean_inc(v_a_2138_);
lean_dec_ref_known(v___x_2127_, 1);
v___x_2139_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__28));
lean_inc(v_json_2060_);
v___x_2140_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0(v_json_2060_, v___x_2139_);
if (lean_ptr_tag(v___x_2140_) == 0)
{
lean_object* v_a_2141_; lean_object* v___x_2143_; uint8_t v_isShared_2144_; uint8_t v_isSharedCheck_2150_; 
lean_dec(v_a_2138_);
lean_dec(v_a_2125_);
lean_dec(v_a_2112_);
lean_dec(v_a_2099_);
lean_dec(v_a_2086_);
lean_dec(v_a_2073_);
lean_dec(v_json_2060_);
v_a_2141_ = lean_ctor_get(v___x_2140_, 0);
v_isSharedCheck_2150_ = !lean_is_exclusive(v___x_2140_);
if (v_isSharedCheck_2150_ == 0)
{
v___x_2143_ = v___x_2140_;
v_isShared_2144_ = v_isSharedCheck_2150_;
goto v_resetjp_2142_;
}
else
{
lean_inc(v_a_2141_);
lean_dec(v___x_2140_);
v___x_2143_ = lean_box(0);
v_isShared_2144_ = v_isSharedCheck_2150_;
goto v_resetjp_2142_;
}
v_resetjp_2142_:
{
lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2148_; 
v___x_2145_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__32, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__32_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__32);
v___x_2146_ = lean_string_append(v___x_2145_, v_a_2141_);
lean_dec(v_a_2141_);
if (v_isShared_2144_ == 0)
{
lean_ctor_set(v___x_2143_, 0, v___x_2146_);
v___x_2148_ = v___x_2143_;
goto v_reusejp_2147_;
}
else
{
lean_object* v_reuseFailAlloc_2149_; 
v_reuseFailAlloc_2149_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2149_, 0, v___x_2146_);
v___x_2148_ = v_reuseFailAlloc_2149_;
goto v_reusejp_2147_;
}
v_reusejp_2147_:
{
return v___x_2148_;
}
}
}
else
{
lean_object* v_a_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; 
v_a_2151_ = lean_ctor_get(v___x_2140_, 0);
lean_inc(v_a_2151_);
lean_dec_ref_known(v___x_2140_, 1);
v___x_2152_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__33));
lean_inc(v_json_2060_);
v___x_2153_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0(v_json_2060_, v___x_2152_);
if (lean_ptr_tag(v___x_2153_) == 0)
{
lean_object* v_a_2154_; lean_object* v___x_2156_; uint8_t v_isShared_2157_; uint8_t v_isSharedCheck_2163_; 
lean_dec(v_a_2151_);
lean_dec(v_a_2138_);
lean_dec(v_a_2125_);
lean_dec(v_a_2112_);
lean_dec(v_a_2099_);
lean_dec(v_a_2086_);
lean_dec(v_a_2073_);
lean_dec(v_json_2060_);
v_a_2154_ = lean_ctor_get(v___x_2153_, 0);
v_isSharedCheck_2163_ = !lean_is_exclusive(v___x_2153_);
if (v_isSharedCheck_2163_ == 0)
{
v___x_2156_ = v___x_2153_;
v_isShared_2157_ = v_isSharedCheck_2163_;
goto v_resetjp_2155_;
}
else
{
lean_inc(v_a_2154_);
lean_dec(v___x_2153_);
v___x_2156_ = lean_box(0);
v_isShared_2157_ = v_isSharedCheck_2163_;
goto v_resetjp_2155_;
}
v_resetjp_2155_:
{
lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2161_; 
v___x_2158_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__37, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__37_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__37);
v___x_2159_ = lean_string_append(v___x_2158_, v_a_2154_);
lean_dec(v_a_2154_);
if (v_isShared_2157_ == 0)
{
lean_ctor_set(v___x_2156_, 0, v___x_2159_);
v___x_2161_ = v___x_2156_;
goto v_reusejp_2160_;
}
else
{
lean_object* v_reuseFailAlloc_2162_; 
v_reuseFailAlloc_2162_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2162_, 0, v___x_2159_);
v___x_2161_ = v_reuseFailAlloc_2162_;
goto v_reusejp_2160_;
}
v_reusejp_2160_:
{
return v___x_2161_;
}
}
}
else
{
lean_object* v_a_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; 
v_a_2164_ = lean_ctor_get(v___x_2153_, 0);
lean_inc(v_a_2164_);
lean_dec_ref_known(v___x_2153_, 1);
v___x_2165_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__38));
lean_inc(v_json_2060_);
v___x_2166_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(v_json_2060_, v___x_2165_);
if (lean_ptr_tag(v___x_2166_) == 0)
{
lean_object* v_a_2167_; lean_object* v___x_2169_; uint8_t v_isShared_2170_; uint8_t v_isSharedCheck_2176_; 
lean_dec(v_a_2164_);
lean_dec(v_a_2151_);
lean_dec(v_a_2138_);
lean_dec(v_a_2125_);
lean_dec(v_a_2112_);
lean_dec(v_a_2099_);
lean_dec(v_a_2086_);
lean_dec(v_a_2073_);
lean_dec(v_json_2060_);
v_a_2167_ = lean_ctor_get(v___x_2166_, 0);
v_isSharedCheck_2176_ = !lean_is_exclusive(v___x_2166_);
if (v_isSharedCheck_2176_ == 0)
{
v___x_2169_ = v___x_2166_;
v_isShared_2170_ = v_isSharedCheck_2176_;
goto v_resetjp_2168_;
}
else
{
lean_inc(v_a_2167_);
lean_dec(v___x_2166_);
v___x_2169_ = lean_box(0);
v_isShared_2170_ = v_isSharedCheck_2176_;
goto v_resetjp_2168_;
}
v_resetjp_2168_:
{
lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v___x_2174_; 
v___x_2171_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__42, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__42_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__42);
v___x_2172_ = lean_string_append(v___x_2171_, v_a_2167_);
lean_dec(v_a_2167_);
if (v_isShared_2170_ == 0)
{
lean_ctor_set(v___x_2169_, 0, v___x_2172_);
v___x_2174_ = v___x_2169_;
goto v_reusejp_2173_;
}
else
{
lean_object* v_reuseFailAlloc_2175_; 
v_reuseFailAlloc_2175_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2175_, 0, v___x_2172_);
v___x_2174_ = v_reuseFailAlloc_2175_;
goto v_reusejp_2173_;
}
v_reusejp_2173_:
{
return v___x_2174_;
}
}
}
else
{
lean_object* v_a_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; 
v_a_2177_ = lean_ctor_get(v___x_2166_, 0);
lean_inc(v_a_2177_);
lean_dec_ref_known(v___x_2166_, 1);
v___x_2178_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__43));
lean_inc(v_json_2060_);
v___x_2179_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(v_json_2060_, v___x_2178_);
if (lean_ptr_tag(v___x_2179_) == 0)
{
lean_object* v_a_2180_; lean_object* v___x_2182_; uint8_t v_isShared_2183_; uint8_t v_isSharedCheck_2189_; 
lean_dec(v_a_2177_);
lean_dec(v_a_2164_);
lean_dec(v_a_2151_);
lean_dec(v_a_2138_);
lean_dec(v_a_2125_);
lean_dec(v_a_2112_);
lean_dec(v_a_2099_);
lean_dec(v_a_2086_);
lean_dec(v_a_2073_);
lean_dec(v_json_2060_);
v_a_2180_ = lean_ctor_get(v___x_2179_, 0);
v_isSharedCheck_2189_ = !lean_is_exclusive(v___x_2179_);
if (v_isSharedCheck_2189_ == 0)
{
v___x_2182_ = v___x_2179_;
v_isShared_2183_ = v_isSharedCheck_2189_;
goto v_resetjp_2181_;
}
else
{
lean_inc(v_a_2180_);
lean_dec(v___x_2179_);
v___x_2182_ = lean_box(0);
v_isShared_2183_ = v_isSharedCheck_2189_;
goto v_resetjp_2181_;
}
v_resetjp_2181_:
{
lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___x_2187_; 
v___x_2184_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__47, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__47_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__47);
v___x_2185_ = lean_string_append(v___x_2184_, v_a_2180_);
lean_dec(v_a_2180_);
if (v_isShared_2183_ == 0)
{
lean_ctor_set(v___x_2182_, 0, v___x_2185_);
v___x_2187_ = v___x_2182_;
goto v_reusejp_2186_;
}
else
{
lean_object* v_reuseFailAlloc_2188_; 
v_reuseFailAlloc_2188_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2188_, 0, v___x_2185_);
v___x_2187_ = v_reuseFailAlloc_2188_;
goto v_reusejp_2186_;
}
v_reusejp_2186_:
{
return v___x_2187_;
}
}
}
else
{
lean_object* v_a_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; 
v_a_2190_ = lean_ctor_get(v___x_2179_, 0);
lean_inc(v_a_2190_);
lean_dec_ref_known(v___x_2179_, 1);
v___x_2191_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_2192_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(v_json_2060_, v___x_2191_);
if (lean_ptr_tag(v___x_2192_) == 0)
{
lean_object* v_a_2193_; lean_object* v___x_2195_; uint8_t v_isShared_2196_; uint8_t v_isSharedCheck_2202_; 
lean_dec(v_a_2190_);
lean_dec(v_a_2177_);
lean_dec(v_a_2164_);
lean_dec(v_a_2151_);
lean_dec(v_a_2138_);
lean_dec(v_a_2125_);
lean_dec(v_a_2112_);
lean_dec(v_a_2099_);
lean_dec(v_a_2086_);
lean_dec(v_a_2073_);
v_a_2193_ = lean_ctor_get(v___x_2192_, 0);
v_isSharedCheck_2202_ = !lean_is_exclusive(v___x_2192_);
if (v_isSharedCheck_2202_ == 0)
{
v___x_2195_ = v___x_2192_;
v_isShared_2196_ = v_isSharedCheck_2202_;
goto v_resetjp_2194_;
}
else
{
lean_inc(v_a_2193_);
lean_dec(v___x_2192_);
v___x_2195_ = lean_box(0);
v_isShared_2196_ = v_isSharedCheck_2202_;
goto v_resetjp_2194_;
}
v_resetjp_2194_:
{
lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2200_; 
v___x_2197_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__49, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__49_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__49);
v___x_2198_ = lean_string_append(v___x_2197_, v_a_2193_);
lean_dec(v_a_2193_);
if (v_isShared_2196_ == 0)
{
lean_ctor_set(v___x_2195_, 0, v___x_2198_);
v___x_2200_ = v___x_2195_;
goto v_reusejp_2199_;
}
else
{
lean_object* v_reuseFailAlloc_2201_; 
v_reuseFailAlloc_2201_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2201_, 0, v___x_2198_);
v___x_2200_ = v_reuseFailAlloc_2201_;
goto v_reusejp_2199_;
}
v_reusejp_2199_:
{
return v___x_2200_;
}
}
}
else
{
lean_object* v_a_2203_; lean_object* v___x_2205_; uint8_t v_isShared_2206_; uint8_t v_isSharedCheck_2211_; 
v_a_2203_ = lean_ctor_get(v___x_2192_, 0);
v_isSharedCheck_2211_ = !lean_is_exclusive(v___x_2192_);
if (v_isSharedCheck_2211_ == 0)
{
v___x_2205_ = v___x_2192_;
v_isShared_2206_ = v_isSharedCheck_2211_;
goto v_resetjp_2204_;
}
else
{
lean_inc(v_a_2203_);
lean_dec(v___x_2192_);
v___x_2205_ = lean_box(0);
v_isShared_2206_ = v_isSharedCheck_2211_;
goto v_resetjp_2204_;
}
v_resetjp_2204_:
{
lean_object* v___x_2207_; lean_object* v___x_2209_; 
v___x_2207_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_2207_, 0, v_a_2073_);
lean_ctor_set(v___x_2207_, 1, v_a_2086_);
lean_ctor_set(v___x_2207_, 2, v_a_2099_);
lean_ctor_set(v___x_2207_, 3, v_a_2112_);
lean_ctor_set(v___x_2207_, 4, v_a_2125_);
lean_ctor_set(v___x_2207_, 5, v_a_2138_);
lean_ctor_set(v___x_2207_, 6, v_a_2151_);
lean_ctor_set(v___x_2207_, 7, v_a_2164_);
lean_ctor_set(v___x_2207_, 8, v_a_2177_);
lean_ctor_set(v___x_2207_, 9, v_a_2190_);
lean_ctor_set(v___x_2207_, 10, v_a_2203_);
if (v_isShared_2206_ == 0)
{
lean_ctor_set(v___x_2205_, 0, v___x_2207_);
v___x_2209_ = v___x_2205_;
goto v_reusejp_2208_;
}
else
{
lean_object* v_reuseFailAlloc_2210_; 
v_reuseFailAlloc_2210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2210_, 0, v___x_2207_);
v___x_2209_ = v_reuseFailAlloc_2210_;
goto v_reusejp_2208_;
}
v_reusejp_2208_:
{
return v___x_2209_;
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
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__0(lean_object* v_x_2214_){
_start:
{
if (!lean_is_scalar(v_x_2214_))
{
lean_object* v_val_2216_; 
v_val_2216_ = lean_ctor_get(v_x_2214_, 0);
lean_inc(v_val_2216_);
return v_val_2216_;
}
else
{
lean_object* v___x_2215_; 
v___x_2215_ = lean_box(0);
return v___x_2215_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__0___boxed(lean_object* v_x_2217_){
_start:
{
lean_object* v_res_2218_; 
v_res_2218_ = l_Lean_Option_toJson___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__0(v_x_2217_);
lean_dec(v_x_2217_);
return v_res_2218_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__1(size_t v_sz_2219_, size_t v_i_2220_, lean_object* v_bs_2221_){
_start:
{
uint8_t v___x_2222_; 
v___x_2222_ = lean_usize_dec_lt(v_i_2220_, v_sz_2219_);
if (v___x_2222_ == 0)
{
return v_bs_2221_;
}
else
{
lean_object* v_v_2223_; lean_object* v___x_2224_; lean_object* v_bs_x27_2225_; lean_object* v___x_2226_; size_t v___x_2227_; size_t v___x_2228_; lean_object* v___x_2229_; 
v_v_2223_ = lean_array_uget(v_bs_2221_, v_i_2220_);
v___x_2224_ = lean_unsigned_to_nat(0u);
v_bs_x27_2225_ = lean_array_uset(v_bs_2221_, v_i_2220_, v___x_2224_);
v___x_2226_ = l_Lean_Option_toJson___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__0(v_v_2223_);
lean_dec(v_v_2223_);
v___x_2227_ = ((size_t)1ULL);
v___x_2228_ = lean_usize_add(v_i_2220_, v___x_2227_);
v___x_2229_ = lean_array_uset(v_bs_x27_2225_, v_i_2220_, v___x_2226_);
v_i_2220_ = v___x_2228_;
v_bs_2221_ = v___x_2229_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__1___boxed(lean_object* v_sz_2231_, lean_object* v_i_2232_, lean_object* v_bs_2233_){
_start:
{
size_t v_sz_boxed_2234_; size_t v_i_boxed_2235_; lean_object* v_res_2236_; 
v_sz_boxed_2234_ = lean_unbox_usize(v_sz_2231_);
lean_dec(v_sz_2231_);
v_i_boxed_2235_ = lean_unbox_usize(v_i_2232_);
lean_dec(v_i_2232_);
v_res_2236_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__1(v_sz_boxed_2234_, v_i_boxed_2235_, v_bs_2233_);
return v_res_2236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0(lean_object* v_a_2237_){
_start:
{
size_t v_sz_2238_; size_t v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; 
v_sz_2238_ = lean_array_size(v_a_2237_);
v___x_2239_ = ((size_t)0ULL);
v___x_2240_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__1(v_sz_2238_, v___x_2239_, v_a_2237_);
v___x_2241_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2241_, 0, v___x_2240_);
return v___x_2241_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonFrameTable_toJson(lean_object* v_x_2242_){
_start:
{
lean_object* v_address_2243_; lean_object* v_inlineDepth_2244_; lean_object* v_category_2245_; lean_object* v_subcategory_2246_; lean_object* v_func_2247_; lean_object* v_nativeSymbol_2248_; lean_object* v_innerWindowID_2249_; lean_object* v_implementation_2250_; lean_object* v_line_2251_; lean_object* v_column_2252_; lean_object* v_length_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; lean_object* v___x_2262_; lean_object* v___x_2263_; lean_object* v___x_2264_; lean_object* v___x_2265_; lean_object* v___x_2266_; lean_object* v___x_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; lean_object* v___x_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; lean_object* v___x_2291_; lean_object* v___x_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; lean_object* v___x_2295_; lean_object* v___x_2296_; lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; lean_object* v___x_2304_; lean_object* v___x_2305_; lean_object* v___x_2306_; lean_object* v___x_2307_; lean_object* v___x_2308_; lean_object* v___x_2309_; lean_object* v___x_2310_; lean_object* v___x_2311_; lean_object* v___x_2312_; lean_object* v___x_2313_; 
v_address_2243_ = lean_ctor_get(v_x_2242_, 0);
lean_inc_ref(v_address_2243_);
v_inlineDepth_2244_ = lean_ctor_get(v_x_2242_, 1);
lean_inc_ref(v_inlineDepth_2244_);
v_category_2245_ = lean_ctor_get(v_x_2242_, 2);
lean_inc_ref(v_category_2245_);
v_subcategory_2246_ = lean_ctor_get(v_x_2242_, 3);
lean_inc_ref(v_subcategory_2246_);
v_func_2247_ = lean_ctor_get(v_x_2242_, 4);
lean_inc_ref(v_func_2247_);
v_nativeSymbol_2248_ = lean_ctor_get(v_x_2242_, 5);
lean_inc_ref(v_nativeSymbol_2248_);
v_innerWindowID_2249_ = lean_ctor_get(v_x_2242_, 6);
lean_inc_ref(v_innerWindowID_2249_);
v_implementation_2250_ = lean_ctor_get(v_x_2242_, 7);
lean_inc_ref(v_implementation_2250_);
v_line_2251_ = lean_ctor_get(v_x_2242_, 8);
lean_inc_ref(v_line_2251_);
v_column_2252_ = lean_ctor_get(v_x_2242_, 9);
lean_inc_ref(v_column_2252_);
v_length_2253_ = lean_ctor_get(v_x_2242_, 10);
lean_inc(v_length_2253_);
lean_dec_ref(v_x_2242_);
v___x_2254_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__0));
v___x_2255_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonFuncTable_toJson_spec__0(v_address_2243_);
v___x_2256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2256_, 0, v___x_2254_);
lean_ctor_set(v___x_2256_, 1, v___x_2255_);
v___x_2257_ = lean_box(0);
v___x_2258_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2258_, 0, v___x_2256_);
lean_ctor_set(v___x_2258_, 1, v___x_2257_);
v___x_2259_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__9));
v___x_2260_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(v_inlineDepth_2244_);
v___x_2261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2261_, 0, v___x_2259_);
lean_ctor_set(v___x_2261_, 1, v___x_2260_);
v___x_2262_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2262_, 0, v___x_2261_);
lean_ctor_set(v___x_2262_, 1, v___x_2257_);
v___x_2263_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__9));
v___x_2264_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(v_category_2245_);
v___x_2265_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2265_, 0, v___x_2263_);
lean_ctor_set(v___x_2265_, 1, v___x_2264_);
v___x_2266_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2266_, 0, v___x_2265_);
lean_ctor_set(v___x_2266_, 1, v___x_2257_);
v___x_2267_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__14));
v___x_2268_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(v_subcategory_2246_);
v___x_2269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2269_, 0, v___x_2267_);
lean_ctor_set(v___x_2269_, 1, v___x_2268_);
v___x_2270_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2270_, 0, v___x_2269_);
lean_ctor_set(v___x_2270_, 1, v___x_2257_);
v___x_2271_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__18));
v___x_2272_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(v_func_2247_);
v___x_2273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2273_, 0, v___x_2271_);
lean_ctor_set(v___x_2273_, 1, v___x_2272_);
v___x_2274_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2274_, 0, v___x_2273_);
lean_ctor_set(v___x_2274_, 1, v___x_2257_);
v___x_2275_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__23));
v___x_2276_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0(v_nativeSymbol_2248_);
v___x_2277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2277_, 0, v___x_2275_);
lean_ctor_set(v___x_2277_, 1, v___x_2276_);
v___x_2278_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2278_, 0, v___x_2277_);
lean_ctor_set(v___x_2278_, 1, v___x_2257_);
v___x_2279_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__28));
v___x_2280_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0(v_innerWindowID_2249_);
v___x_2281_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2281_, 0, v___x_2279_);
lean_ctor_set(v___x_2281_, 1, v___x_2280_);
v___x_2282_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2282_, 0, v___x_2281_);
lean_ctor_set(v___x_2282_, 1, v___x_2257_);
v___x_2283_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__33));
v___x_2284_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0(v_implementation_2250_);
v___x_2285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2285_, 0, v___x_2283_);
lean_ctor_set(v___x_2285_, 1, v___x_2284_);
v___x_2286_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2286_, 0, v___x_2285_);
lean_ctor_set(v___x_2286_, 1, v___x_2257_);
v___x_2287_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__38));
v___x_2288_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(v_line_2251_);
v___x_2289_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2289_, 0, v___x_2287_);
lean_ctor_set(v___x_2289_, 1, v___x_2288_);
v___x_2290_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2290_, 0, v___x_2289_);
lean_ctor_set(v___x_2290_, 1, v___x_2257_);
v___x_2291_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__43));
v___x_2292_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(v_column_2252_);
v___x_2293_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2293_, 0, v___x_2291_);
lean_ctor_set(v___x_2293_, 1, v___x_2292_);
v___x_2294_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2294_, 0, v___x_2293_);
lean_ctor_set(v___x_2294_, 1, v___x_2257_);
v___x_2295_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_2296_ = l_Lean_JsonNumber_fromNat(v_length_2253_);
v___x_2297_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2297_, 0, v___x_2296_);
v___x_2298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2298_, 0, v___x_2295_);
lean_ctor_set(v___x_2298_, 1, v___x_2297_);
v___x_2299_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2299_, 0, v___x_2298_);
lean_ctor_set(v___x_2299_, 1, v___x_2257_);
v___x_2300_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2300_, 0, v___x_2299_);
lean_ctor_set(v___x_2300_, 1, v___x_2257_);
v___x_2301_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2301_, 0, v___x_2294_);
lean_ctor_set(v___x_2301_, 1, v___x_2300_);
v___x_2302_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2302_, 0, v___x_2290_);
lean_ctor_set(v___x_2302_, 1, v___x_2301_);
v___x_2303_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2303_, 0, v___x_2286_);
lean_ctor_set(v___x_2303_, 1, v___x_2302_);
v___x_2304_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2304_, 0, v___x_2282_);
lean_ctor_set(v___x_2304_, 1, v___x_2303_);
v___x_2305_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2305_, 0, v___x_2278_);
lean_ctor_set(v___x_2305_, 1, v___x_2304_);
v___x_2306_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2306_, 0, v___x_2274_);
lean_ctor_set(v___x_2306_, 1, v___x_2305_);
v___x_2307_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2307_, 0, v___x_2270_);
lean_ctor_set(v___x_2307_, 1, v___x_2306_);
v___x_2308_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2308_, 0, v___x_2266_);
lean_ctor_set(v___x_2308_, 1, v___x_2307_);
v___x_2309_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2309_, 0, v___x_2262_);
lean_ctor_set(v___x_2309_, 1, v___x_2308_);
v___x_2310_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2310_, 0, v___x_2258_);
lean_ctor_set(v___x_2310_, 1, v___x_2309_);
v___x_2311_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_2312_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_2310_, v___x_2311_);
v___x_2313_ = l_Lean_Json_mkObj(v___x_2312_);
lean_dec(v___x_2312_);
return v___x_2313_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_FrameTable_push(lean_object* v_t_2323_, lean_object* v_e_2324_){
_start:
{
lean_object* v_address_2325_; lean_object* v_inlineDepth_2326_; lean_object* v_category_2327_; lean_object* v_subcategory_2328_; lean_object* v_func_2329_; lean_object* v_nativeSymbol_2330_; lean_object* v_innerWindowID_2331_; lean_object* v_implementation_2332_; lean_object* v_line_2333_; lean_object* v_column_2334_; lean_object* v_length_2335_; lean_object* v___x_2337_; uint8_t v_isShared_2338_; uint8_t v_isSharedCheck_2364_; 
v_address_2325_ = lean_ctor_get(v_t_2323_, 0);
v_inlineDepth_2326_ = lean_ctor_get(v_t_2323_, 1);
v_category_2327_ = lean_ctor_get(v_t_2323_, 2);
v_subcategory_2328_ = lean_ctor_get(v_t_2323_, 3);
v_func_2329_ = lean_ctor_get(v_t_2323_, 4);
v_nativeSymbol_2330_ = lean_ctor_get(v_t_2323_, 5);
v_innerWindowID_2331_ = lean_ctor_get(v_t_2323_, 6);
v_implementation_2332_ = lean_ctor_get(v_t_2323_, 7);
v_line_2333_ = lean_ctor_get(v_t_2323_, 8);
v_column_2334_ = lean_ctor_get(v_t_2323_, 9);
v_length_2335_ = lean_ctor_get(v_t_2323_, 10);
v_isSharedCheck_2364_ = !lean_is_exclusive(v_t_2323_);
if (v_isSharedCheck_2364_ == 0)
{
v___x_2337_ = v_t_2323_;
v_isShared_2338_ = v_isSharedCheck_2364_;
goto v_resetjp_2336_;
}
else
{
lean_inc(v_length_2335_);
lean_inc(v_column_2334_);
lean_inc(v_line_2333_);
lean_inc(v_implementation_2332_);
lean_inc(v_innerWindowID_2331_);
lean_inc(v_nativeSymbol_2330_);
lean_inc(v_func_2329_);
lean_inc(v_subcategory_2328_);
lean_inc(v_category_2327_);
lean_inc(v_inlineDepth_2326_);
lean_inc(v_address_2325_);
lean_dec(v_t_2323_);
v___x_2337_ = lean_box(0);
v_isShared_2338_ = v_isSharedCheck_2364_;
goto v_resetjp_2336_;
}
v_resetjp_2336_:
{
lean_object* v_address_2339_; lean_object* v_inlineDepth_2340_; lean_object* v_category_2341_; lean_object* v_subcategory_2342_; lean_object* v_func_2343_; lean_object* v_nativeSymbol_2344_; lean_object* v_innerWindowID_2345_; lean_object* v_implementation_2346_; lean_object* v_line_2347_; lean_object* v_column_2348_; lean_object* v___x_2349_; lean_object* v___x_2350_; lean_object* v___x_2351_; lean_object* v___x_2352_; lean_object* v___x_2353_; lean_object* v___x_2354_; lean_object* v___x_2355_; lean_object* v___x_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v___x_2362_; 
v_address_2339_ = lean_ctor_get(v_e_2324_, 0);
lean_inc(v_address_2339_);
v_inlineDepth_2340_ = lean_ctor_get(v_e_2324_, 1);
lean_inc(v_inlineDepth_2340_);
v_category_2341_ = lean_ctor_get(v_e_2324_, 2);
lean_inc(v_category_2341_);
v_subcategory_2342_ = lean_ctor_get(v_e_2324_, 3);
lean_inc(v_subcategory_2342_);
v_func_2343_ = lean_ctor_get(v_e_2324_, 4);
lean_inc(v_func_2343_);
v_nativeSymbol_2344_ = lean_ctor_get(v_e_2324_, 5);
lean_inc(v_nativeSymbol_2344_);
v_innerWindowID_2345_ = lean_ctor_get(v_e_2324_, 6);
lean_inc(v_innerWindowID_2345_);
v_implementation_2346_ = lean_ctor_get(v_e_2324_, 7);
lean_inc(v_implementation_2346_);
v_line_2347_ = lean_ctor_get(v_e_2324_, 8);
lean_inc(v_line_2347_);
v_column_2348_ = lean_ctor_get(v_e_2324_, 9);
lean_inc(v_column_2348_);
lean_dec_ref(v_e_2324_);
v___x_2349_ = lean_array_push(v_address_2325_, v_address_2339_);
v___x_2350_ = lean_array_push(v_inlineDepth_2326_, v_inlineDepth_2340_);
v___x_2351_ = lean_array_push(v_category_2327_, v_category_2341_);
v___x_2352_ = lean_array_push(v_subcategory_2328_, v_subcategory_2342_);
v___x_2353_ = lean_array_push(v_func_2329_, v_func_2343_);
v___x_2354_ = lean_array_push(v_nativeSymbol_2330_, v_nativeSymbol_2344_);
v___x_2355_ = lean_array_push(v_innerWindowID_2331_, v_innerWindowID_2345_);
v___x_2356_ = lean_array_push(v_implementation_2332_, v_implementation_2346_);
v___x_2357_ = lean_array_push(v_line_2333_, v_line_2347_);
v___x_2358_ = lean_array_push(v_column_2334_, v_column_2348_);
v___x_2359_ = lean_unsigned_to_nat(1u);
v___x_2360_ = lean_nat_add(v_length_2335_, v___x_2359_);
lean_dec(v_length_2335_);
if (v_isShared_2338_ == 0)
{
lean_ctor_set(v___x_2337_, 10, v___x_2360_);
lean_ctor_set(v___x_2337_, 9, v___x_2358_);
lean_ctor_set(v___x_2337_, 8, v___x_2357_);
lean_ctor_set(v___x_2337_, 7, v___x_2356_);
lean_ctor_set(v___x_2337_, 6, v___x_2355_);
lean_ctor_set(v___x_2337_, 5, v___x_2354_);
lean_ctor_set(v___x_2337_, 4, v___x_2353_);
lean_ctor_set(v___x_2337_, 3, v___x_2352_);
lean_ctor_set(v___x_2337_, 2, v___x_2351_);
lean_ctor_set(v___x_2337_, 1, v___x_2350_);
lean_ctor_set(v___x_2337_, 0, v___x_2349_);
v___x_2362_ = v___x_2337_;
goto v_reusejp_2361_;
}
else
{
lean_object* v_reuseFailAlloc_2363_; 
v_reuseFailAlloc_2363_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_2363_, 0, v___x_2349_);
lean_ctor_set(v_reuseFailAlloc_2363_, 1, v___x_2350_);
lean_ctor_set(v_reuseFailAlloc_2363_, 2, v___x_2351_);
lean_ctor_set(v_reuseFailAlloc_2363_, 3, v___x_2352_);
lean_ctor_set(v_reuseFailAlloc_2363_, 4, v___x_2353_);
lean_ctor_set(v_reuseFailAlloc_2363_, 5, v___x_2354_);
lean_ctor_set(v_reuseFailAlloc_2363_, 6, v___x_2355_);
lean_ctor_set(v_reuseFailAlloc_2363_, 7, v___x_2356_);
lean_ctor_set(v_reuseFailAlloc_2363_, 8, v___x_2357_);
lean_ctor_set(v_reuseFailAlloc_2363_, 9, v___x_2358_);
lean_ctor_set(v_reuseFailAlloc_2363_, 10, v___x_2360_);
v___x_2362_ = v_reuseFailAlloc_2363_;
goto v_reusejp_2361_;
}
v_reusejp_2361_:
{
return v___x_2362_;
}
}
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__3(void){
_start:
{
uint8_t v___x_2371_; lean_object* v___x_2372_; lean_object* v___x_2373_; 
v___x_2371_ = 1;
v___x_2372_ = ((lean_object*)(l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__2));
v___x_2373_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2372_, v___x_2371_);
return v___x_2373_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4(void){
_start:
{
lean_object* v___x_2374_; lean_object* v___x_2375_; lean_object* v___x_2376_; 
v___x_2374_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_2375_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__3);
v___x_2376_ = lean_string_append(v___x_2375_, v___x_2374_);
return v___x_2376_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__6(void){
_start:
{
uint8_t v___x_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; 
v___x_2379_ = 1;
v___x_2380_ = ((lean_object*)(l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__5));
v___x_2381_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2380_, v___x_2379_);
return v___x_2381_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__7(void){
_start:
{
lean_object* v___x_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; 
v___x_2382_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__6, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__6);
v___x_2383_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4);
v___x_2384_ = lean_string_append(v___x_2383_, v___x_2382_);
return v___x_2384_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__8(void){
_start:
{
lean_object* v___x_2385_; lean_object* v___x_2386_; lean_object* v___x_2387_; 
v___x_2385_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2386_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__7, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__7);
v___x_2387_ = lean_string_append(v___x_2386_, v___x_2385_);
return v___x_2387_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__9(void){
_start:
{
lean_object* v___x_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; 
v___x_2388_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9);
v___x_2389_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4);
v___x_2390_ = lean_string_append(v___x_2389_, v___x_2388_);
return v___x_2390_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__10(void){
_start:
{
lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; 
v___x_2391_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2392_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__9, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__9_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__9);
v___x_2393_ = lean_string_append(v___x_2392_, v___x_2391_);
return v___x_2393_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__11(void){
_start:
{
lean_object* v___x_2394_; lean_object* v___x_2395_; lean_object* v___x_2396_; 
v___x_2394_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26);
v___x_2395_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4);
v___x_2396_ = lean_string_append(v___x_2395_, v___x_2394_);
return v___x_2396_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__12(void){
_start:
{
lean_object* v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; 
v___x_2397_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2398_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__11, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__11_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__11);
v___x_2399_ = lean_string_append(v___x_2398_, v___x_2397_);
return v___x_2399_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson(lean_object* v_json_2400_){
_start:
{
lean_object* v___x_2401_; lean_object* v___x_2402_; 
v___x_2401_ = ((lean_object*)(l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__0));
lean_inc(v_json_2400_);
v___x_2402_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(v_json_2400_, v___x_2401_);
if (lean_ptr_tag(v___x_2402_) == 0)
{
lean_object* v_a_2403_; lean_object* v___x_2405_; uint8_t v_isShared_2406_; uint8_t v_isSharedCheck_2412_; 
lean_dec(v_json_2400_);
v_a_2403_ = lean_ctor_get(v___x_2402_, 0);
v_isSharedCheck_2412_ = !lean_is_exclusive(v___x_2402_);
if (v_isSharedCheck_2412_ == 0)
{
v___x_2405_ = v___x_2402_;
v_isShared_2406_ = v_isSharedCheck_2412_;
goto v_resetjp_2404_;
}
else
{
lean_inc(v_a_2403_);
lean_dec(v___x_2402_);
v___x_2405_ = lean_box(0);
v_isShared_2406_ = v_isSharedCheck_2412_;
goto v_resetjp_2404_;
}
v_resetjp_2404_:
{
lean_object* v___x_2407_; lean_object* v___x_2408_; lean_object* v___x_2410_; 
v___x_2407_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__8, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__8_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__8);
v___x_2408_ = lean_string_append(v___x_2407_, v_a_2403_);
lean_dec(v_a_2403_);
if (v_isShared_2406_ == 0)
{
lean_ctor_set(v___x_2405_, 0, v___x_2408_);
v___x_2410_ = v___x_2405_;
goto v_reusejp_2409_;
}
else
{
lean_object* v_reuseFailAlloc_2411_; 
v_reuseFailAlloc_2411_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2411_, 0, v___x_2408_);
v___x_2410_ = v_reuseFailAlloc_2411_;
goto v_reusejp_2409_;
}
v_reusejp_2409_:
{
return v___x_2410_;
}
}
}
else
{
lean_object* v_a_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; 
v_a_2413_ = lean_ctor_get(v___x_2402_, 0);
lean_inc(v_a_2413_);
lean_dec_ref_known(v___x_2402_, 1);
v___x_2414_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0));
lean_inc(v_json_2400_);
v___x_2415_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(v_json_2400_, v___x_2414_);
if (lean_ptr_tag(v___x_2415_) == 0)
{
lean_object* v_a_2416_; lean_object* v___x_2418_; uint8_t v_isShared_2419_; uint8_t v_isSharedCheck_2425_; 
lean_dec(v_a_2413_);
lean_dec(v_json_2400_);
v_a_2416_ = lean_ctor_get(v___x_2415_, 0);
v_isSharedCheck_2425_ = !lean_is_exclusive(v___x_2415_);
if (v_isSharedCheck_2425_ == 0)
{
v___x_2418_ = v___x_2415_;
v_isShared_2419_ = v_isSharedCheck_2425_;
goto v_resetjp_2417_;
}
else
{
lean_inc(v_a_2416_);
lean_dec(v___x_2415_);
v___x_2418_ = lean_box(0);
v_isShared_2419_ = v_isSharedCheck_2425_;
goto v_resetjp_2417_;
}
v_resetjp_2417_:
{
lean_object* v___x_2420_; lean_object* v___x_2421_; lean_object* v___x_2423_; 
v___x_2420_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__10, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__10_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__10);
v___x_2421_ = lean_string_append(v___x_2420_, v_a_2416_);
lean_dec(v_a_2416_);
if (v_isShared_2419_ == 0)
{
lean_ctor_set(v___x_2418_, 0, v___x_2421_);
v___x_2423_ = v___x_2418_;
goto v_reusejp_2422_;
}
else
{
lean_object* v_reuseFailAlloc_2424_; 
v_reuseFailAlloc_2424_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2424_, 0, v___x_2421_);
v___x_2423_ = v_reuseFailAlloc_2424_;
goto v_reusejp_2422_;
}
v_reusejp_2422_:
{
return v___x_2423_;
}
}
}
else
{
lean_object* v_a_2426_; lean_object* v___x_2427_; lean_object* v___x_2428_; 
v_a_2426_ = lean_ctor_get(v___x_2415_, 0);
lean_inc(v_a_2426_);
lean_dec_ref_known(v___x_2415_, 1);
v___x_2427_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_2428_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(v_json_2400_, v___x_2427_);
if (lean_ptr_tag(v___x_2428_) == 0)
{
lean_object* v_a_2429_; lean_object* v___x_2431_; uint8_t v_isShared_2432_; uint8_t v_isSharedCheck_2438_; 
lean_dec(v_a_2426_);
lean_dec(v_a_2413_);
v_a_2429_ = lean_ctor_get(v___x_2428_, 0);
v_isSharedCheck_2438_ = !lean_is_exclusive(v___x_2428_);
if (v_isSharedCheck_2438_ == 0)
{
v___x_2431_ = v___x_2428_;
v_isShared_2432_ = v_isSharedCheck_2438_;
goto v_resetjp_2430_;
}
else
{
lean_inc(v_a_2429_);
lean_dec(v___x_2428_);
v___x_2431_ = lean_box(0);
v_isShared_2432_ = v_isSharedCheck_2438_;
goto v_resetjp_2430_;
}
v_resetjp_2430_:
{
lean_object* v___x_2433_; lean_object* v___x_2434_; lean_object* v___x_2436_; 
v___x_2433_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__12, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__12_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__12);
v___x_2434_ = lean_string_append(v___x_2433_, v_a_2429_);
lean_dec(v_a_2429_);
if (v_isShared_2432_ == 0)
{
lean_ctor_set(v___x_2431_, 0, v___x_2434_);
v___x_2436_ = v___x_2431_;
goto v_reusejp_2435_;
}
else
{
lean_object* v_reuseFailAlloc_2437_; 
v_reuseFailAlloc_2437_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2437_, 0, v___x_2434_);
v___x_2436_ = v_reuseFailAlloc_2437_;
goto v_reusejp_2435_;
}
v_reusejp_2435_:
{
return v___x_2436_;
}
}
}
else
{
lean_object* v_a_2439_; lean_object* v___x_2441_; uint8_t v_isShared_2442_; uint8_t v_isSharedCheck_2447_; 
v_a_2439_ = lean_ctor_get(v___x_2428_, 0);
v_isSharedCheck_2447_ = !lean_is_exclusive(v___x_2428_);
if (v_isSharedCheck_2447_ == 0)
{
v___x_2441_ = v___x_2428_;
v_isShared_2442_ = v_isSharedCheck_2447_;
goto v_resetjp_2440_;
}
else
{
lean_inc(v_a_2439_);
lean_dec(v___x_2428_);
v___x_2441_ = lean_box(0);
v_isShared_2442_ = v_isSharedCheck_2447_;
goto v_resetjp_2440_;
}
v_resetjp_2440_:
{
lean_object* v___x_2443_; lean_object* v___x_2445_; 
v___x_2443_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2443_, 0, v_a_2413_);
lean_ctor_set(v___x_2443_, 1, v_a_2426_);
lean_ctor_set(v___x_2443_, 2, v_a_2439_);
if (v_isShared_2442_ == 0)
{
lean_ctor_set(v___x_2441_, 0, v___x_2443_);
v___x_2445_ = v___x_2441_;
goto v_reusejp_2444_;
}
else
{
lean_object* v_reuseFailAlloc_2446_; 
v_reuseFailAlloc_2446_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2446_, 0, v___x_2443_);
v___x_2445_ = v_reuseFailAlloc_2446_;
goto v_reusejp_2444_;
}
v_reusejp_2444_:
{
return v___x_2445_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonRawMarkerTable_toJson(lean_object* v_x_2450_){
_start:
{
lean_object* v_data_2451_; lean_object* v_name_2452_; lean_object* v_length_2453_; lean_object* v___x_2454_; lean_object* v___x_2455_; lean_object* v___x_2456_; lean_object* v___x_2457_; lean_object* v___x_2458_; lean_object* v___x_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; 
v_data_2451_ = lean_ctor_get(v_x_2450_, 0);
lean_inc_ref(v_data_2451_);
v_name_2452_ = lean_ctor_get(v_x_2450_, 1);
lean_inc_ref(v_name_2452_);
v_length_2453_ = lean_ctor_get(v_x_2450_, 2);
lean_inc(v_length_2453_);
lean_dec_ref(v_x_2450_);
v___x_2454_ = ((lean_object*)(l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__0));
v___x_2455_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1(v_data_2451_);
v___x_2456_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2456_, 0, v___x_2454_);
lean_ctor_set(v___x_2456_, 1, v___x_2455_);
v___x_2457_ = lean_box(0);
v___x_2458_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2458_, 0, v___x_2456_);
lean_ctor_set(v___x_2458_, 1, v___x_2457_);
v___x_2459_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0));
v___x_2460_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1(v_name_2452_);
v___x_2461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2461_, 0, v___x_2459_);
lean_ctor_set(v___x_2461_, 1, v___x_2460_);
v___x_2462_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2462_, 0, v___x_2461_);
lean_ctor_set(v___x_2462_, 1, v___x_2457_);
v___x_2463_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_2464_ = l_Lean_JsonNumber_fromNat(v_length_2453_);
v___x_2465_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2465_, 0, v___x_2464_);
v___x_2466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2466_, 0, v___x_2463_);
lean_ctor_set(v___x_2466_, 1, v___x_2465_);
v___x_2467_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2467_, 0, v___x_2466_);
lean_ctor_set(v___x_2467_, 1, v___x_2457_);
v___x_2468_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2468_, 0, v___x_2467_);
lean_ctor_set(v___x_2468_, 1, v___x_2457_);
v___x_2469_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2469_, 0, v___x_2462_);
lean_ctor_set(v___x_2469_, 1, v___x_2468_);
v___x_2470_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2470_, 0, v___x_2458_);
lean_ctor_set(v___x_2470_, 1, v___x_2469_);
v___x_2471_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_2472_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_2470_, v___x_2471_);
v___x_2473_ = l_Lean_Json_mkObj(v___x_2472_);
lean_dec(v___x_2472_);
return v___x_2473_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__3(void){
_start:
{
uint8_t v___x_2482_; lean_object* v___x_2483_; lean_object* v___x_2484_; 
v___x_2482_ = 1;
v___x_2483_ = ((lean_object*)(l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__2));
v___x_2484_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2483_, v___x_2482_);
return v___x_2484_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__4(void){
_start:
{
lean_object* v___x_2485_; lean_object* v___x_2486_; lean_object* v___x_2487_; 
v___x_2485_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_2486_ = lean_obj_once(&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__3);
v___x_2487_ = lean_string_append(v___x_2486_, v___x_2485_);
return v___x_2487_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__6(void){
_start:
{
uint8_t v___x_2490_; lean_object* v___x_2491_; lean_object* v___x_2492_; 
v___x_2490_ = 1;
v___x_2491_ = ((lean_object*)(l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__5));
v___x_2492_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2491_, v___x_2490_);
return v___x_2492_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__7(void){
_start:
{
lean_object* v___x_2493_; lean_object* v___x_2494_; lean_object* v___x_2495_; 
v___x_2493_ = lean_obj_once(&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__6, &l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__6);
v___x_2494_ = lean_obj_once(&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__4);
v___x_2495_ = lean_string_append(v___x_2494_, v___x_2493_);
return v___x_2495_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__8(void){
_start:
{
lean_object* v___x_2496_; lean_object* v___x_2497_; lean_object* v___x_2498_; 
v___x_2496_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2497_ = lean_obj_once(&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__7, &l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__7);
v___x_2498_ = lean_string_append(v___x_2497_, v___x_2496_);
return v___x_2498_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__9(void){
_start:
{
lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; 
v___x_2499_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26);
v___x_2500_ = lean_obj_once(&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__4);
v___x_2501_ = lean_string_append(v___x_2500_, v___x_2499_);
return v___x_2501_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__10(void){
_start:
{
lean_object* v___x_2502_; lean_object* v___x_2503_; lean_object* v___x_2504_; 
v___x_2502_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2503_ = lean_obj_once(&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__9, &l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__9_once, _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__9);
v___x_2504_ = lean_string_append(v___x_2503_, v___x_2502_);
return v___x_2504_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonResourceTable_fromJson(lean_object* v_json_2505_){
_start:
{
lean_object* v___x_2506_; lean_object* v___x_2507_; 
v___x_2506_ = ((lean_object*)(l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__0));
lean_inc(v_json_2505_);
v___x_2507_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(v_json_2505_, v___x_2506_);
if (lean_ptr_tag(v___x_2507_) == 0)
{
lean_object* v_a_2508_; lean_object* v___x_2510_; uint8_t v_isShared_2511_; uint8_t v_isSharedCheck_2517_; 
lean_dec(v_json_2505_);
v_a_2508_ = lean_ctor_get(v___x_2507_, 0);
v_isSharedCheck_2517_ = !lean_is_exclusive(v___x_2507_);
if (v_isSharedCheck_2517_ == 0)
{
v___x_2510_ = v___x_2507_;
v_isShared_2511_ = v_isSharedCheck_2517_;
goto v_resetjp_2509_;
}
else
{
lean_inc(v_a_2508_);
lean_dec(v___x_2507_);
v___x_2510_ = lean_box(0);
v_isShared_2511_ = v_isSharedCheck_2517_;
goto v_resetjp_2509_;
}
v_resetjp_2509_:
{
lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2515_; 
v___x_2512_ = lean_obj_once(&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__8, &l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__8_once, _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__8);
v___x_2513_ = lean_string_append(v___x_2512_, v_a_2508_);
lean_dec(v_a_2508_);
if (v_isShared_2511_ == 0)
{
lean_ctor_set(v___x_2510_, 0, v___x_2513_);
v___x_2515_ = v___x_2510_;
goto v_reusejp_2514_;
}
else
{
lean_object* v_reuseFailAlloc_2516_; 
v_reuseFailAlloc_2516_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2516_, 0, v___x_2513_);
v___x_2515_ = v_reuseFailAlloc_2516_;
goto v_reusejp_2514_;
}
v_reusejp_2514_:
{
return v___x_2515_;
}
}
}
else
{
lean_object* v_a_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; 
v_a_2518_ = lean_ctor_get(v___x_2507_, 0);
lean_inc(v_a_2518_);
lean_dec_ref_known(v___x_2507_, 1);
v___x_2519_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_2520_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(v_json_2505_, v___x_2519_);
if (lean_ptr_tag(v___x_2520_) == 0)
{
lean_object* v_a_2521_; lean_object* v___x_2523_; uint8_t v_isShared_2524_; uint8_t v_isSharedCheck_2530_; 
lean_dec(v_a_2518_);
v_a_2521_ = lean_ctor_get(v___x_2520_, 0);
v_isSharedCheck_2530_ = !lean_is_exclusive(v___x_2520_);
if (v_isSharedCheck_2530_ == 0)
{
v___x_2523_ = v___x_2520_;
v_isShared_2524_ = v_isSharedCheck_2530_;
goto v_resetjp_2522_;
}
else
{
lean_inc(v_a_2521_);
lean_dec(v___x_2520_);
v___x_2523_ = lean_box(0);
v_isShared_2524_ = v_isSharedCheck_2530_;
goto v_resetjp_2522_;
}
v_resetjp_2522_:
{
lean_object* v___x_2525_; lean_object* v___x_2526_; lean_object* v___x_2528_; 
v___x_2525_ = lean_obj_once(&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__10, &l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__10_once, _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__10);
v___x_2526_ = lean_string_append(v___x_2525_, v_a_2521_);
lean_dec(v_a_2521_);
if (v_isShared_2524_ == 0)
{
lean_ctor_set(v___x_2523_, 0, v___x_2526_);
v___x_2528_ = v___x_2523_;
goto v_reusejp_2527_;
}
else
{
lean_object* v_reuseFailAlloc_2529_; 
v_reuseFailAlloc_2529_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2529_, 0, v___x_2526_);
v___x_2528_ = v_reuseFailAlloc_2529_;
goto v_reusejp_2527_;
}
v_reusejp_2527_:
{
return v___x_2528_;
}
}
}
else
{
lean_object* v_a_2531_; lean_object* v___x_2533_; uint8_t v_isShared_2534_; uint8_t v_isSharedCheck_2539_; 
v_a_2531_ = lean_ctor_get(v___x_2520_, 0);
v_isSharedCheck_2539_ = !lean_is_exclusive(v___x_2520_);
if (v_isSharedCheck_2539_ == 0)
{
v___x_2533_ = v___x_2520_;
v_isShared_2534_ = v_isSharedCheck_2539_;
goto v_resetjp_2532_;
}
else
{
lean_inc(v_a_2531_);
lean_dec(v___x_2520_);
v___x_2533_ = lean_box(0);
v_isShared_2534_ = v_isSharedCheck_2539_;
goto v_resetjp_2532_;
}
v_resetjp_2532_:
{
lean_object* v___x_2535_; lean_object* v___x_2537_; 
v___x_2535_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2535_, 0, v_a_2518_);
lean_ctor_set(v___x_2535_, 1, v_a_2531_);
if (v_isShared_2534_ == 0)
{
lean_ctor_set(v___x_2533_, 0, v___x_2535_);
v___x_2537_ = v___x_2533_;
goto v_reusejp_2536_;
}
else
{
lean_object* v_reuseFailAlloc_2538_; 
v_reuseFailAlloc_2538_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2538_, 0, v___x_2535_);
v___x_2537_ = v_reuseFailAlloc_2538_;
goto v_reusejp_2536_;
}
v_reusejp_2536_:
{
return v___x_2537_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonResourceTable_toJson(lean_object* v_x_2542_){
_start:
{
lean_object* v_type_2543_; lean_object* v_length_2544_; lean_object* v___x_2546_; uint8_t v_isShared_2547_; uint8_t v_isSharedCheck_2565_; 
v_type_2543_ = lean_ctor_get(v_x_2542_, 0);
v_length_2544_ = lean_ctor_get(v_x_2542_, 1);
v_isSharedCheck_2565_ = !lean_is_exclusive(v_x_2542_);
if (v_isSharedCheck_2565_ == 0)
{
v___x_2546_ = v_x_2542_;
v_isShared_2547_ = v_isSharedCheck_2565_;
goto v_resetjp_2545_;
}
else
{
lean_inc(v_length_2544_);
lean_inc(v_type_2543_);
lean_dec(v_x_2542_);
v___x_2546_ = lean_box(0);
v_isShared_2547_ = v_isSharedCheck_2565_;
goto v_resetjp_2545_;
}
v_resetjp_2545_:
{
lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2551_; 
v___x_2548_ = ((lean_object*)(l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__0));
v___x_2549_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1(v_type_2543_);
if (v_isShared_2547_ == 0)
{
lean_ctor_set(v___x_2546_, 1, v___x_2549_);
lean_ctor_set(v___x_2546_, 0, v___x_2548_);
v___x_2551_ = v___x_2546_;
goto v_reusejp_2550_;
}
else
{
lean_object* v_reuseFailAlloc_2564_; 
v_reuseFailAlloc_2564_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2564_, 0, v___x_2548_);
lean_ctor_set(v_reuseFailAlloc_2564_, 1, v___x_2549_);
v___x_2551_ = v_reuseFailAlloc_2564_;
goto v_reusejp_2550_;
}
v_reusejp_2550_:
{
lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; 
v___x_2552_ = lean_box(0);
v___x_2553_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2553_, 0, v___x_2551_);
lean_ctor_set(v___x_2553_, 1, v___x_2552_);
v___x_2554_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_2555_ = l_Lean_JsonNumber_fromNat(v_length_2544_);
v___x_2556_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2556_, 0, v___x_2555_);
v___x_2557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2557_, 0, v___x_2554_);
lean_ctor_set(v___x_2557_, 1, v___x_2556_);
v___x_2558_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2558_, 0, v___x_2557_);
lean_ctor_set(v___x_2558_, 1, v___x_2552_);
v___x_2559_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2559_, 0, v___x_2558_);
lean_ctor_set(v___x_2559_, 1, v___x_2552_);
v___x_2560_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2560_, 0, v___x_2553_);
lean_ctor_set(v___x_2560_, 1, v___x_2559_);
v___x_2561_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_2562_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_2560_, v___x_2561_);
v___x_2563_ = l_Lean_Json_mkObj(v___x_2562_);
lean_dec(v___x_2562_);
return v___x_2563_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__0(lean_object* v_j_2568_, lean_object* v_k_2569_){
_start:
{
lean_object* v___x_2570_; lean_object* v___x_2571_; 
v___x_2570_ = l_Lean_Json_getObjValD(v_j_2568_, v_k_2569_);
v___x_2571_ = l_Lean_Json_getBool_x3f(v___x_2570_);
lean_dec(v___x_2570_);
return v___x_2571_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__0___boxed(lean_object* v_j_2572_, lean_object* v_k_2573_){
_start:
{
lean_object* v_res_2574_; 
v_res_2574_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__0(v_j_2572_, v_k_2573_);
lean_dec_ref(v_k_2573_);
return v_res_2574_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__1(lean_object* v_j_2575_, lean_object* v_k_2576_){
_start:
{
lean_object* v___x_2577_; lean_object* v___x_2578_; 
v___x_2577_ = l_Lean_Json_getObjValD(v_j_2575_, v_k_2576_);
v___x_2578_ = l_Lean_Firefox_instFromJsonSamplesTable_fromJson(v___x_2577_);
return v___x_2578_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__1___boxed(lean_object* v_j_2579_, lean_object* v_k_2580_){
_start:
{
lean_object* v_res_2581_; 
v_res_2581_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__1(v_j_2579_, v_k_2580_);
lean_dec_ref(v_k_2580_);
return v_res_2581_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__2(lean_object* v_j_2582_, lean_object* v_k_2583_){
_start:
{
lean_object* v___x_2584_; lean_object* v___x_2585_; 
v___x_2584_ = l_Lean_Json_getObjValD(v_j_2582_, v_k_2583_);
v___x_2585_ = l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson(v___x_2584_);
return v___x_2585_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__2___boxed(lean_object* v_j_2586_, lean_object* v_k_2587_){
_start:
{
lean_object* v_res_2588_; 
v_res_2588_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__2(v_j_2586_, v_k_2587_);
lean_dec_ref(v_k_2587_);
return v_res_2588_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__3(lean_object* v_j_2589_, lean_object* v_k_2590_){
_start:
{
lean_object* v___x_2591_; lean_object* v___x_2592_; 
v___x_2591_ = l_Lean_Json_getObjValD(v_j_2589_, v_k_2590_);
v___x_2592_ = l_Lean_Firefox_instFromJsonStackTable_fromJson(v___x_2591_);
return v___x_2592_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__3___boxed(lean_object* v_j_2593_, lean_object* v_k_2594_){
_start:
{
lean_object* v_res_2595_; 
v_res_2595_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__3(v_j_2593_, v_k_2594_);
lean_dec_ref(v_k_2594_);
return v_res_2595_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__4(lean_object* v_j_2596_, lean_object* v_k_2597_){
_start:
{
lean_object* v___x_2598_; lean_object* v___x_2599_; 
v___x_2598_ = l_Lean_Json_getObjValD(v_j_2596_, v_k_2597_);
v___x_2599_ = l_Lean_Firefox_instFromJsonFrameTable_fromJson(v___x_2598_);
return v___x_2599_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__4___boxed(lean_object* v_j_2600_, lean_object* v_k_2601_){
_start:
{
lean_object* v_res_2602_; 
v_res_2602_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__4(v_j_2600_, v_k_2601_);
lean_dec_ref(v_k_2601_);
return v_res_2602_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__5(lean_object* v_j_2603_, lean_object* v_k_2604_){
_start:
{
lean_object* v___x_2605_; lean_object* v___x_2606_; 
v___x_2605_ = l_Lean_Json_getObjValD(v_j_2603_, v_k_2604_);
v___x_2606_ = l_Lean_Firefox_instFromJsonResourceTable_fromJson(v___x_2605_);
return v___x_2606_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__5___boxed(lean_object* v_j_2607_, lean_object* v_k_2608_){
_start:
{
lean_object* v_res_2609_; 
v_res_2609_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__5(v_j_2607_, v_k_2608_);
lean_dec_ref(v_k_2608_);
return v_res_2609_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__6(lean_object* v_j_2610_, lean_object* v_k_2611_){
_start:
{
lean_object* v___x_2612_; lean_object* v___x_2613_; 
v___x_2612_ = l_Lean_Json_getObjValD(v_j_2610_, v_k_2611_);
v___x_2613_ = l_Lean_Firefox_instFromJsonFuncTable_fromJson(v___x_2612_);
return v___x_2613_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__6___boxed(lean_object* v_j_2614_, lean_object* v_k_2615_){
_start:
{
lean_object* v_res_2616_; 
v_res_2616_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__6(v_j_2614_, v_k_2615_);
lean_dec_ref(v_k_2615_);
return v_res_2616_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__2(void){
_start:
{
uint8_t v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; 
v___x_2622_ = 1;
v___x_2623_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__1));
v___x_2624_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2623_, v___x_2622_);
return v___x_2624_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3(void){
_start:
{
lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2627_; 
v___x_2625_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_2626_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__2, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__2_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__2);
v___x_2627_ = lean_string_append(v___x_2626_, v___x_2625_);
return v___x_2627_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__4(void){
_start:
{
lean_object* v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; 
v___x_2628_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9);
v___x_2629_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2630_ = lean_string_append(v___x_2629_, v___x_2628_);
return v___x_2630_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__5(void){
_start:
{
lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; 
v___x_2631_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2632_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__4, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__4);
v___x_2633_ = lean_string_append(v___x_2632_, v___x_2631_);
return v___x_2633_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__6(void){
_start:
{
lean_object* v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; 
v___x_2634_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__21, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__21_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__21);
v___x_2635_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2636_ = lean_string_append(v___x_2635_, v___x_2634_);
return v___x_2636_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__7(void){
_start:
{
lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; 
v___x_2637_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2638_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__6, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__6);
v___x_2639_ = lean_string_append(v___x_2638_, v___x_2637_);
return v___x_2639_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__10(void){
_start:
{
uint8_t v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; 
v___x_2643_ = 1;
v___x_2644_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__9));
v___x_2645_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2644_, v___x_2643_);
return v___x_2645_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__11(void){
_start:
{
lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; 
v___x_2646_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__10, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__10_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__10);
v___x_2647_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2648_ = lean_string_append(v___x_2647_, v___x_2646_);
return v___x_2648_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__12(void){
_start:
{
lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; 
v___x_2649_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2650_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__11, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__11_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__11);
v___x_2651_ = lean_string_append(v___x_2650_, v___x_2649_);
return v___x_2651_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__15(void){
_start:
{
uint8_t v___x_2655_; lean_object* v___x_2656_; lean_object* v___x_2657_; 
v___x_2655_ = 1;
v___x_2656_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__14));
v___x_2657_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2656_, v___x_2655_);
return v___x_2657_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__16(void){
_start:
{
lean_object* v___x_2658_; lean_object* v___x_2659_; lean_object* v___x_2660_; 
v___x_2658_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__15, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__15_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__15);
v___x_2659_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2660_ = lean_string_append(v___x_2659_, v___x_2658_);
return v___x_2660_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__17(void){
_start:
{
lean_object* v___x_2661_; lean_object* v___x_2662_; lean_object* v___x_2663_; 
v___x_2661_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2662_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__16, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__16_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__16);
v___x_2663_ = lean_string_append(v___x_2662_, v___x_2661_);
return v___x_2663_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__20(void){
_start:
{
uint8_t v___x_2667_; lean_object* v___x_2668_; lean_object* v___x_2669_; 
v___x_2667_ = 1;
v___x_2668_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__19));
v___x_2669_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2668_, v___x_2667_);
return v___x_2669_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__21(void){
_start:
{
lean_object* v___x_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; 
v___x_2670_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__20, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__20_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__20);
v___x_2671_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2672_ = lean_string_append(v___x_2671_, v___x_2670_);
return v___x_2672_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__22(void){
_start:
{
lean_object* v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; 
v___x_2673_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2674_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__21, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__21_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__21);
v___x_2675_ = lean_string_append(v___x_2674_, v___x_2673_);
return v___x_2675_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__25(void){
_start:
{
uint8_t v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2681_; 
v___x_2679_ = 1;
v___x_2680_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__24));
v___x_2681_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2680_, v___x_2679_);
return v___x_2681_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__26(void){
_start:
{
lean_object* v___x_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; 
v___x_2682_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__25, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__25_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__25);
v___x_2683_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2684_ = lean_string_append(v___x_2683_, v___x_2682_);
return v___x_2684_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__27(void){
_start:
{
lean_object* v___x_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; 
v___x_2685_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2686_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__26, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__26_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__26);
v___x_2687_ = lean_string_append(v___x_2686_, v___x_2685_);
return v___x_2687_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__30(void){
_start:
{
uint8_t v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; 
v___x_2691_ = 1;
v___x_2692_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__29));
v___x_2693_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2692_, v___x_2691_);
return v___x_2693_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__31(void){
_start:
{
lean_object* v___x_2694_; lean_object* v___x_2695_; lean_object* v___x_2696_; 
v___x_2694_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__30, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__30_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__30);
v___x_2695_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2696_ = lean_string_append(v___x_2695_, v___x_2694_);
return v___x_2696_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__32(void){
_start:
{
lean_object* v___x_2697_; lean_object* v___x_2698_; lean_object* v___x_2699_; 
v___x_2697_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2698_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__31, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__31_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__31);
v___x_2699_ = lean_string_append(v___x_2698_, v___x_2697_);
return v___x_2699_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__35(void){
_start:
{
uint8_t v___x_2703_; lean_object* v___x_2704_; lean_object* v___x_2705_; 
v___x_2703_ = 1;
v___x_2704_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__34));
v___x_2705_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2704_, v___x_2703_);
return v___x_2705_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__36(void){
_start:
{
lean_object* v___x_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; 
v___x_2706_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__35, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__35_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__35);
v___x_2707_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2708_ = lean_string_append(v___x_2707_, v___x_2706_);
return v___x_2708_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__37(void){
_start:
{
lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; 
v___x_2709_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2710_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__36, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__36_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__36);
v___x_2711_ = lean_string_append(v___x_2710_, v___x_2709_);
return v___x_2711_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__40(void){
_start:
{
uint8_t v___x_2715_; lean_object* v___x_2716_; lean_object* v___x_2717_; 
v___x_2715_ = 1;
v___x_2716_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__39));
v___x_2717_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2716_, v___x_2715_);
return v___x_2717_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__41(void){
_start:
{
lean_object* v___x_2718_; lean_object* v___x_2719_; lean_object* v___x_2720_; 
v___x_2718_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__40, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__40_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__40);
v___x_2719_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2720_ = lean_string_append(v___x_2719_, v___x_2718_);
return v___x_2720_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__42(void){
_start:
{
lean_object* v___x_2721_; lean_object* v___x_2722_; lean_object* v___x_2723_; 
v___x_2721_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2722_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__41, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__41_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__41);
v___x_2723_ = lean_string_append(v___x_2722_, v___x_2721_);
return v___x_2723_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__45(void){
_start:
{
uint8_t v___x_2727_; lean_object* v___x_2728_; lean_object* v___x_2729_; 
v___x_2727_ = 1;
v___x_2728_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__44));
v___x_2729_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2728_, v___x_2727_);
return v___x_2729_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__46(void){
_start:
{
lean_object* v___x_2730_; lean_object* v___x_2731_; lean_object* v___x_2732_; 
v___x_2730_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__45, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__45_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__45);
v___x_2731_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2732_ = lean_string_append(v___x_2731_, v___x_2730_);
return v___x_2732_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__47(void){
_start:
{
lean_object* v___x_2733_; lean_object* v___x_2734_; lean_object* v___x_2735_; 
v___x_2733_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2734_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__46, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__46_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__46);
v___x_2735_ = lean_string_append(v___x_2734_, v___x_2733_);
return v___x_2735_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__50(void){
_start:
{
uint8_t v___x_2739_; lean_object* v___x_2740_; lean_object* v___x_2741_; 
v___x_2739_ = 1;
v___x_2740_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__49));
v___x_2741_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2740_, v___x_2739_);
return v___x_2741_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__51(void){
_start:
{
lean_object* v___x_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; 
v___x_2742_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__50, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__50_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__50);
v___x_2743_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2744_ = lean_string_append(v___x_2743_, v___x_2742_);
return v___x_2744_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__52(void){
_start:
{
lean_object* v___x_2745_; lean_object* v___x_2746_; lean_object* v___x_2747_; 
v___x_2745_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2746_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__51, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__51_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__51);
v___x_2747_ = lean_string_append(v___x_2746_, v___x_2745_);
return v___x_2747_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonThread_fromJson(lean_object* v_json_2748_){
_start:
{
lean_object* v___x_2749_; lean_object* v___x_2750_; 
v___x_2749_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0));
lean_inc(v_json_2748_);
v___x_2750_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(v_json_2748_, v___x_2749_);
if (lean_ptr_tag(v___x_2750_) == 0)
{
lean_object* v_a_2751_; lean_object* v___x_2753_; uint8_t v_isShared_2754_; uint8_t v_isSharedCheck_2760_; 
lean_dec(v_json_2748_);
v_a_2751_ = lean_ctor_get(v___x_2750_, 0);
v_isSharedCheck_2760_ = !lean_is_exclusive(v___x_2750_);
if (v_isSharedCheck_2760_ == 0)
{
v___x_2753_ = v___x_2750_;
v_isShared_2754_ = v_isSharedCheck_2760_;
goto v_resetjp_2752_;
}
else
{
lean_inc(v_a_2751_);
lean_dec(v___x_2750_);
v___x_2753_ = lean_box(0);
v_isShared_2754_ = v_isSharedCheck_2760_;
goto v_resetjp_2752_;
}
v_resetjp_2752_:
{
lean_object* v___x_2755_; lean_object* v___x_2756_; lean_object* v___x_2758_; 
v___x_2755_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__5, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__5_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__5);
v___x_2756_ = lean_string_append(v___x_2755_, v_a_2751_);
lean_dec(v_a_2751_);
if (v_isShared_2754_ == 0)
{
lean_ctor_set(v___x_2753_, 0, v___x_2756_);
v___x_2758_ = v___x_2753_;
goto v_reusejp_2757_;
}
else
{
lean_object* v_reuseFailAlloc_2759_; 
v_reuseFailAlloc_2759_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2759_, 0, v___x_2756_);
v___x_2758_ = v_reuseFailAlloc_2759_;
goto v_reusejp_2757_;
}
v_reusejp_2757_:
{
return v___x_2758_;
}
}
}
else
{
lean_object* v_a_2761_; lean_object* v___x_2762_; lean_object* v___x_2763_; 
v_a_2761_ = lean_ctor_get(v___x_2750_, 0);
lean_inc(v_a_2761_);
lean_dec_ref_known(v___x_2750_, 1);
v___x_2762_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__19));
lean_inc(v_json_2748_);
v___x_2763_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(v_json_2748_, v___x_2762_);
if (lean_ptr_tag(v___x_2763_) == 0)
{
lean_object* v_a_2764_; lean_object* v___x_2766_; uint8_t v_isShared_2767_; uint8_t v_isSharedCheck_2773_; 
lean_dec(v_a_2761_);
lean_dec(v_json_2748_);
v_a_2764_ = lean_ctor_get(v___x_2763_, 0);
v_isSharedCheck_2773_ = !lean_is_exclusive(v___x_2763_);
if (v_isSharedCheck_2773_ == 0)
{
v___x_2766_ = v___x_2763_;
v_isShared_2767_ = v_isSharedCheck_2773_;
goto v_resetjp_2765_;
}
else
{
lean_inc(v_a_2764_);
lean_dec(v___x_2763_);
v___x_2766_ = lean_box(0);
v_isShared_2767_ = v_isSharedCheck_2773_;
goto v_resetjp_2765_;
}
v_resetjp_2765_:
{
lean_object* v___x_2768_; lean_object* v___x_2769_; lean_object* v___x_2771_; 
v___x_2768_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__7, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__7);
v___x_2769_ = lean_string_append(v___x_2768_, v_a_2764_);
lean_dec(v_a_2764_);
if (v_isShared_2767_ == 0)
{
lean_ctor_set(v___x_2766_, 0, v___x_2769_);
v___x_2771_ = v___x_2766_;
goto v_reusejp_2770_;
}
else
{
lean_object* v_reuseFailAlloc_2772_; 
v_reuseFailAlloc_2772_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2772_, 0, v___x_2769_);
v___x_2771_ = v_reuseFailAlloc_2772_;
goto v_reusejp_2770_;
}
v_reusejp_2770_:
{
return v___x_2771_;
}
}
}
else
{
lean_object* v_a_2774_; lean_object* v___x_2775_; lean_object* v___x_2776_; 
v_a_2774_ = lean_ctor_get(v___x_2763_, 0);
lean_inc(v_a_2774_);
lean_dec_ref_known(v___x_2763_, 1);
v___x_2775_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__8));
lean_inc(v_json_2748_);
v___x_2776_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__0(v_json_2748_, v___x_2775_);
if (lean_ptr_tag(v___x_2776_) == 0)
{
lean_object* v_a_2777_; lean_object* v___x_2779_; uint8_t v_isShared_2780_; uint8_t v_isSharedCheck_2786_; 
lean_dec(v_a_2774_);
lean_dec(v_a_2761_);
lean_dec(v_json_2748_);
v_a_2777_ = lean_ctor_get(v___x_2776_, 0);
v_isSharedCheck_2786_ = !lean_is_exclusive(v___x_2776_);
if (v_isSharedCheck_2786_ == 0)
{
v___x_2779_ = v___x_2776_;
v_isShared_2780_ = v_isSharedCheck_2786_;
goto v_resetjp_2778_;
}
else
{
lean_inc(v_a_2777_);
lean_dec(v___x_2776_);
v___x_2779_ = lean_box(0);
v_isShared_2780_ = v_isSharedCheck_2786_;
goto v_resetjp_2778_;
}
v_resetjp_2778_:
{
lean_object* v___x_2781_; lean_object* v___x_2782_; lean_object* v___x_2784_; 
v___x_2781_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__12, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__12_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__12);
v___x_2782_ = lean_string_append(v___x_2781_, v_a_2777_);
lean_dec(v_a_2777_);
if (v_isShared_2780_ == 0)
{
lean_ctor_set(v___x_2779_, 0, v___x_2782_);
v___x_2784_ = v___x_2779_;
goto v_reusejp_2783_;
}
else
{
lean_object* v_reuseFailAlloc_2785_; 
v_reuseFailAlloc_2785_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2785_, 0, v___x_2782_);
v___x_2784_ = v_reuseFailAlloc_2785_;
goto v_reusejp_2783_;
}
v_reusejp_2783_:
{
return v___x_2784_;
}
}
}
else
{
lean_object* v_a_2787_; lean_object* v___x_2788_; lean_object* v___x_2789_; 
v_a_2787_ = lean_ctor_get(v___x_2776_, 0);
lean_inc(v_a_2787_);
lean_dec_ref_known(v___x_2776_, 1);
v___x_2788_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__13));
lean_inc(v_json_2748_);
v___x_2789_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__1(v_json_2748_, v___x_2788_);
if (lean_ptr_tag(v___x_2789_) == 0)
{
lean_object* v_a_2790_; lean_object* v___x_2792_; uint8_t v_isShared_2793_; uint8_t v_isSharedCheck_2799_; 
lean_dec(v_a_2787_);
lean_dec(v_a_2774_);
lean_dec(v_a_2761_);
lean_dec(v_json_2748_);
v_a_2790_ = lean_ctor_get(v___x_2789_, 0);
v_isSharedCheck_2799_ = !lean_is_exclusive(v___x_2789_);
if (v_isSharedCheck_2799_ == 0)
{
v___x_2792_ = v___x_2789_;
v_isShared_2793_ = v_isSharedCheck_2799_;
goto v_resetjp_2791_;
}
else
{
lean_inc(v_a_2790_);
lean_dec(v___x_2789_);
v___x_2792_ = lean_box(0);
v_isShared_2793_ = v_isSharedCheck_2799_;
goto v_resetjp_2791_;
}
v_resetjp_2791_:
{
lean_object* v___x_2794_; lean_object* v___x_2795_; lean_object* v___x_2797_; 
v___x_2794_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__17, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__17_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__17);
v___x_2795_ = lean_string_append(v___x_2794_, v_a_2790_);
lean_dec(v_a_2790_);
if (v_isShared_2793_ == 0)
{
lean_ctor_set(v___x_2792_, 0, v___x_2795_);
v___x_2797_ = v___x_2792_;
goto v_reusejp_2796_;
}
else
{
lean_object* v_reuseFailAlloc_2798_; 
v_reuseFailAlloc_2798_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2798_, 0, v___x_2795_);
v___x_2797_ = v_reuseFailAlloc_2798_;
goto v_reusejp_2796_;
}
v_reusejp_2796_:
{
return v___x_2797_;
}
}
}
else
{
lean_object* v_a_2800_; lean_object* v___x_2801_; lean_object* v___x_2802_; 
v_a_2800_ = lean_ctor_get(v___x_2789_, 0);
lean_inc(v_a_2800_);
lean_dec_ref_known(v___x_2789_, 1);
v___x_2801_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__18));
lean_inc(v_json_2748_);
v___x_2802_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__2(v_json_2748_, v___x_2801_);
if (lean_ptr_tag(v___x_2802_) == 0)
{
lean_object* v_a_2803_; lean_object* v___x_2805_; uint8_t v_isShared_2806_; uint8_t v_isSharedCheck_2812_; 
lean_dec(v_a_2800_);
lean_dec(v_a_2787_);
lean_dec(v_a_2774_);
lean_dec(v_a_2761_);
lean_dec(v_json_2748_);
v_a_2803_ = lean_ctor_get(v___x_2802_, 0);
v_isSharedCheck_2812_ = !lean_is_exclusive(v___x_2802_);
if (v_isSharedCheck_2812_ == 0)
{
v___x_2805_ = v___x_2802_;
v_isShared_2806_ = v_isSharedCheck_2812_;
goto v_resetjp_2804_;
}
else
{
lean_inc(v_a_2803_);
lean_dec(v___x_2802_);
v___x_2805_ = lean_box(0);
v_isShared_2806_ = v_isSharedCheck_2812_;
goto v_resetjp_2804_;
}
v_resetjp_2804_:
{
lean_object* v___x_2807_; lean_object* v___x_2808_; lean_object* v___x_2810_; 
v___x_2807_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__22, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__22_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__22);
v___x_2808_ = lean_string_append(v___x_2807_, v_a_2803_);
lean_dec(v_a_2803_);
if (v_isShared_2806_ == 0)
{
lean_ctor_set(v___x_2805_, 0, v___x_2808_);
v___x_2810_ = v___x_2805_;
goto v_reusejp_2809_;
}
else
{
lean_object* v_reuseFailAlloc_2811_; 
v_reuseFailAlloc_2811_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2811_, 0, v___x_2808_);
v___x_2810_ = v_reuseFailAlloc_2811_;
goto v_reusejp_2809_;
}
v_reusejp_2809_:
{
return v___x_2810_;
}
}
}
else
{
lean_object* v_a_2813_; lean_object* v___x_2814_; lean_object* v___x_2815_; 
v_a_2813_ = lean_ctor_get(v___x_2802_, 0);
lean_inc(v_a_2813_);
lean_dec_ref_known(v___x_2802_, 1);
v___x_2814_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__23));
lean_inc(v_json_2748_);
v___x_2815_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__3(v_json_2748_, v___x_2814_);
if (lean_ptr_tag(v___x_2815_) == 0)
{
lean_object* v_a_2816_; lean_object* v___x_2818_; uint8_t v_isShared_2819_; uint8_t v_isSharedCheck_2825_; 
lean_dec(v_a_2813_);
lean_dec(v_a_2800_);
lean_dec(v_a_2787_);
lean_dec(v_a_2774_);
lean_dec(v_a_2761_);
lean_dec(v_json_2748_);
v_a_2816_ = lean_ctor_get(v___x_2815_, 0);
v_isSharedCheck_2825_ = !lean_is_exclusive(v___x_2815_);
if (v_isSharedCheck_2825_ == 0)
{
v___x_2818_ = v___x_2815_;
v_isShared_2819_ = v_isSharedCheck_2825_;
goto v_resetjp_2817_;
}
else
{
lean_inc(v_a_2816_);
lean_dec(v___x_2815_);
v___x_2818_ = lean_box(0);
v_isShared_2819_ = v_isSharedCheck_2825_;
goto v_resetjp_2817_;
}
v_resetjp_2817_:
{
lean_object* v___x_2820_; lean_object* v___x_2821_; lean_object* v___x_2823_; 
v___x_2820_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__27, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__27_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__27);
v___x_2821_ = lean_string_append(v___x_2820_, v_a_2816_);
lean_dec(v_a_2816_);
if (v_isShared_2819_ == 0)
{
lean_ctor_set(v___x_2818_, 0, v___x_2821_);
v___x_2823_ = v___x_2818_;
goto v_reusejp_2822_;
}
else
{
lean_object* v_reuseFailAlloc_2824_; 
v_reuseFailAlloc_2824_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2824_, 0, v___x_2821_);
v___x_2823_ = v_reuseFailAlloc_2824_;
goto v_reusejp_2822_;
}
v_reusejp_2822_:
{
return v___x_2823_;
}
}
}
else
{
lean_object* v_a_2826_; lean_object* v___x_2827_; lean_object* v___x_2828_; 
v_a_2826_ = lean_ctor_get(v___x_2815_, 0);
lean_inc(v_a_2826_);
lean_dec_ref_known(v___x_2815_, 1);
v___x_2827_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__28));
lean_inc(v_json_2748_);
v___x_2828_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__4(v_json_2748_, v___x_2827_);
if (lean_ptr_tag(v___x_2828_) == 0)
{
lean_object* v_a_2829_; lean_object* v___x_2831_; uint8_t v_isShared_2832_; uint8_t v_isSharedCheck_2838_; 
lean_dec(v_a_2826_);
lean_dec(v_a_2813_);
lean_dec(v_a_2800_);
lean_dec(v_a_2787_);
lean_dec(v_a_2774_);
lean_dec(v_a_2761_);
lean_dec(v_json_2748_);
v_a_2829_ = lean_ctor_get(v___x_2828_, 0);
v_isSharedCheck_2838_ = !lean_is_exclusive(v___x_2828_);
if (v_isSharedCheck_2838_ == 0)
{
v___x_2831_ = v___x_2828_;
v_isShared_2832_ = v_isSharedCheck_2838_;
goto v_resetjp_2830_;
}
else
{
lean_inc(v_a_2829_);
lean_dec(v___x_2828_);
v___x_2831_ = lean_box(0);
v_isShared_2832_ = v_isSharedCheck_2838_;
goto v_resetjp_2830_;
}
v_resetjp_2830_:
{
lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___x_2836_; 
v___x_2833_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__32, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__32_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__32);
v___x_2834_ = lean_string_append(v___x_2833_, v_a_2829_);
lean_dec(v_a_2829_);
if (v_isShared_2832_ == 0)
{
lean_ctor_set(v___x_2831_, 0, v___x_2834_);
v___x_2836_ = v___x_2831_;
goto v_reusejp_2835_;
}
else
{
lean_object* v_reuseFailAlloc_2837_; 
v_reuseFailAlloc_2837_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2837_, 0, v___x_2834_);
v___x_2836_ = v_reuseFailAlloc_2837_;
goto v_reusejp_2835_;
}
v_reusejp_2835_:
{
return v___x_2836_;
}
}
}
else
{
lean_object* v_a_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; 
v_a_2839_ = lean_ctor_get(v___x_2828_, 0);
lean_inc(v_a_2839_);
lean_dec_ref_known(v___x_2828_, 1);
v___x_2840_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__33));
lean_inc(v_json_2748_);
v___x_2841_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__5(v_json_2748_, v___x_2840_);
if (lean_ptr_tag(v___x_2841_) == 0)
{
lean_object* v_a_2842_; lean_object* v___x_2844_; uint8_t v_isShared_2845_; uint8_t v_isSharedCheck_2851_; 
lean_dec(v_a_2839_);
lean_dec(v_a_2826_);
lean_dec(v_a_2813_);
lean_dec(v_a_2800_);
lean_dec(v_a_2787_);
lean_dec(v_a_2774_);
lean_dec(v_a_2761_);
lean_dec(v_json_2748_);
v_a_2842_ = lean_ctor_get(v___x_2841_, 0);
v_isSharedCheck_2851_ = !lean_is_exclusive(v___x_2841_);
if (v_isSharedCheck_2851_ == 0)
{
v___x_2844_ = v___x_2841_;
v_isShared_2845_ = v_isSharedCheck_2851_;
goto v_resetjp_2843_;
}
else
{
lean_inc(v_a_2842_);
lean_dec(v___x_2841_);
v___x_2844_ = lean_box(0);
v_isShared_2845_ = v_isSharedCheck_2851_;
goto v_resetjp_2843_;
}
v_resetjp_2843_:
{
lean_object* v___x_2846_; lean_object* v___x_2847_; lean_object* v___x_2849_; 
v___x_2846_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__37, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__37_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__37);
v___x_2847_ = lean_string_append(v___x_2846_, v_a_2842_);
lean_dec(v_a_2842_);
if (v_isShared_2845_ == 0)
{
lean_ctor_set(v___x_2844_, 0, v___x_2847_);
v___x_2849_ = v___x_2844_;
goto v_reusejp_2848_;
}
else
{
lean_object* v_reuseFailAlloc_2850_; 
v_reuseFailAlloc_2850_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2850_, 0, v___x_2847_);
v___x_2849_ = v_reuseFailAlloc_2850_;
goto v_reusejp_2848_;
}
v_reusejp_2848_:
{
return v___x_2849_;
}
}
}
else
{
lean_object* v_a_2852_; lean_object* v___x_2853_; lean_object* v___x_2854_; 
v_a_2852_ = lean_ctor_get(v___x_2841_, 0);
lean_inc(v_a_2852_);
lean_dec_ref_known(v___x_2841_, 1);
v___x_2853_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__38));
lean_inc(v_json_2748_);
v___x_2854_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__5(v_json_2748_, v___x_2853_);
if (lean_ptr_tag(v___x_2854_) == 0)
{
lean_object* v_a_2855_; lean_object* v___x_2857_; uint8_t v_isShared_2858_; uint8_t v_isSharedCheck_2864_; 
lean_dec(v_a_2852_);
lean_dec(v_a_2839_);
lean_dec(v_a_2826_);
lean_dec(v_a_2813_);
lean_dec(v_a_2800_);
lean_dec(v_a_2787_);
lean_dec(v_a_2774_);
lean_dec(v_a_2761_);
lean_dec(v_json_2748_);
v_a_2855_ = lean_ctor_get(v___x_2854_, 0);
v_isSharedCheck_2864_ = !lean_is_exclusive(v___x_2854_);
if (v_isSharedCheck_2864_ == 0)
{
v___x_2857_ = v___x_2854_;
v_isShared_2858_ = v_isSharedCheck_2864_;
goto v_resetjp_2856_;
}
else
{
lean_inc(v_a_2855_);
lean_dec(v___x_2854_);
v___x_2857_ = lean_box(0);
v_isShared_2858_ = v_isSharedCheck_2864_;
goto v_resetjp_2856_;
}
v_resetjp_2856_:
{
lean_object* v___x_2859_; lean_object* v___x_2860_; lean_object* v___x_2862_; 
v___x_2859_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__42, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__42_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__42);
v___x_2860_ = lean_string_append(v___x_2859_, v_a_2855_);
lean_dec(v_a_2855_);
if (v_isShared_2858_ == 0)
{
lean_ctor_set(v___x_2857_, 0, v___x_2860_);
v___x_2862_ = v___x_2857_;
goto v_reusejp_2861_;
}
else
{
lean_object* v_reuseFailAlloc_2863_; 
v_reuseFailAlloc_2863_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2863_, 0, v___x_2860_);
v___x_2862_ = v_reuseFailAlloc_2863_;
goto v_reusejp_2861_;
}
v_reusejp_2861_:
{
return v___x_2862_;
}
}
}
else
{
lean_object* v_a_2865_; lean_object* v___x_2866_; lean_object* v___x_2867_; 
v_a_2865_ = lean_ctor_get(v___x_2854_, 0);
lean_inc(v_a_2865_);
lean_dec_ref_known(v___x_2854_, 1);
v___x_2866_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__43));
lean_inc(v_json_2748_);
v___x_2867_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2(v_json_2748_, v___x_2866_);
if (lean_ptr_tag(v___x_2867_) == 0)
{
lean_object* v_a_2868_; lean_object* v___x_2870_; uint8_t v_isShared_2871_; uint8_t v_isSharedCheck_2877_; 
lean_dec(v_a_2865_);
lean_dec(v_a_2852_);
lean_dec(v_a_2839_);
lean_dec(v_a_2826_);
lean_dec(v_a_2813_);
lean_dec(v_a_2800_);
lean_dec(v_a_2787_);
lean_dec(v_a_2774_);
lean_dec(v_a_2761_);
lean_dec(v_json_2748_);
v_a_2868_ = lean_ctor_get(v___x_2867_, 0);
v_isSharedCheck_2877_ = !lean_is_exclusive(v___x_2867_);
if (v_isSharedCheck_2877_ == 0)
{
v___x_2870_ = v___x_2867_;
v_isShared_2871_ = v_isSharedCheck_2877_;
goto v_resetjp_2869_;
}
else
{
lean_inc(v_a_2868_);
lean_dec(v___x_2867_);
v___x_2870_ = lean_box(0);
v_isShared_2871_ = v_isSharedCheck_2877_;
goto v_resetjp_2869_;
}
v_resetjp_2869_:
{
lean_object* v___x_2872_; lean_object* v___x_2873_; lean_object* v___x_2875_; 
v___x_2872_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__47, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__47_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__47);
v___x_2873_ = lean_string_append(v___x_2872_, v_a_2868_);
lean_dec(v_a_2868_);
if (v_isShared_2871_ == 0)
{
lean_ctor_set(v___x_2870_, 0, v___x_2873_);
v___x_2875_ = v___x_2870_;
goto v_reusejp_2874_;
}
else
{
lean_object* v_reuseFailAlloc_2876_; 
v_reuseFailAlloc_2876_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2876_, 0, v___x_2873_);
v___x_2875_ = v_reuseFailAlloc_2876_;
goto v_reusejp_2874_;
}
v_reusejp_2874_:
{
return v___x_2875_;
}
}
}
else
{
lean_object* v_a_2878_; lean_object* v___x_2879_; lean_object* v___x_2880_; 
v_a_2878_ = lean_ctor_get(v___x_2867_, 0);
lean_inc(v_a_2878_);
lean_dec_ref_known(v___x_2867_, 1);
v___x_2879_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__48));
v___x_2880_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__6(v_json_2748_, v___x_2879_);
if (lean_ptr_tag(v___x_2880_) == 0)
{
lean_object* v_a_2881_; lean_object* v___x_2883_; uint8_t v_isShared_2884_; uint8_t v_isSharedCheck_2890_; 
lean_dec(v_a_2878_);
lean_dec(v_a_2865_);
lean_dec(v_a_2852_);
lean_dec(v_a_2839_);
lean_dec(v_a_2826_);
lean_dec(v_a_2813_);
lean_dec(v_a_2800_);
lean_dec(v_a_2787_);
lean_dec(v_a_2774_);
lean_dec(v_a_2761_);
v_a_2881_ = lean_ctor_get(v___x_2880_, 0);
v_isSharedCheck_2890_ = !lean_is_exclusive(v___x_2880_);
if (v_isSharedCheck_2890_ == 0)
{
v___x_2883_ = v___x_2880_;
v_isShared_2884_ = v_isSharedCheck_2890_;
goto v_resetjp_2882_;
}
else
{
lean_inc(v_a_2881_);
lean_dec(v___x_2880_);
v___x_2883_ = lean_box(0);
v_isShared_2884_ = v_isSharedCheck_2890_;
goto v_resetjp_2882_;
}
v_resetjp_2882_:
{
lean_object* v___x_2885_; lean_object* v___x_2886_; lean_object* v___x_2888_; 
v___x_2885_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__52, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__52_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__52);
v___x_2886_ = lean_string_append(v___x_2885_, v_a_2881_);
lean_dec(v_a_2881_);
if (v_isShared_2884_ == 0)
{
lean_ctor_set(v___x_2883_, 0, v___x_2886_);
v___x_2888_ = v___x_2883_;
goto v_reusejp_2887_;
}
else
{
lean_object* v_reuseFailAlloc_2889_; 
v_reuseFailAlloc_2889_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2889_, 0, v___x_2886_);
v___x_2888_ = v_reuseFailAlloc_2889_;
goto v_reusejp_2887_;
}
v_reusejp_2887_:
{
return v___x_2888_;
}
}
}
else
{
lean_object* v_a_2891_; lean_object* v___x_2893_; uint8_t v_isShared_2894_; uint8_t v_isSharedCheck_2900_; 
v_a_2891_ = lean_ctor_get(v___x_2880_, 0);
v_isSharedCheck_2900_ = !lean_is_exclusive(v___x_2880_);
if (v_isSharedCheck_2900_ == 0)
{
v___x_2893_ = v___x_2880_;
v_isShared_2894_ = v_isSharedCheck_2900_;
goto v_resetjp_2892_;
}
else
{
lean_inc(v_a_2891_);
lean_dec(v___x_2880_);
v___x_2893_ = lean_box(0);
v_isShared_2894_ = v_isSharedCheck_2900_;
goto v_resetjp_2892_;
}
v_resetjp_2892_:
{
lean_object* v___x_2895_; uint8_t v___x_2896_; lean_object* v___x_2898_; 
v___x_2895_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v___x_2895_, 0, v_a_2761_);
lean_ctor_set(v___x_2895_, 1, v_a_2774_);
lean_ctor_set(v___x_2895_, 2, v_a_2800_);
lean_ctor_set(v___x_2895_, 3, v_a_2813_);
lean_ctor_set(v___x_2895_, 4, v_a_2826_);
lean_ctor_set(v___x_2895_, 5, v_a_2839_);
lean_ctor_set(v___x_2895_, 6, v_a_2852_);
lean_ctor_set(v___x_2895_, 7, v_a_2865_);
lean_ctor_set(v___x_2895_, 8, v_a_2878_);
lean_ctor_set(v___x_2895_, 9, v_a_2891_);
v___x_2896_ = lean_unbox(v_a_2787_);
lean_dec(v_a_2787_);
lean_ctor_set_uint8(v___x_2895_, sizeof(void*)*10, v___x_2896_);
if (v_isShared_2894_ == 0)
{
lean_ctor_set(v___x_2893_, 0, v___x_2895_);
v___x_2898_ = v___x_2893_;
goto v_reusejp_2897_;
}
else
{
lean_object* v_reuseFailAlloc_2899_; 
v_reuseFailAlloc_2899_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2899_, 0, v___x_2895_);
v___x_2898_ = v_reuseFailAlloc_2899_;
goto v_reusejp_2897_;
}
v_reusejp_2897_:
{
return v___x_2898_;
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
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonThread_toJson(lean_object* v_x_2903_){
_start:
{
lean_object* v_name_2904_; lean_object* v_processType_2905_; uint8_t v_isMainThread_2906_; lean_object* v_samples_2907_; lean_object* v_markers_2908_; lean_object* v_stackTable_2909_; lean_object* v_frameTable_2910_; lean_object* v_resourceTable_2911_; lean_object* v_nativeSymbols_2912_; lean_object* v_stringArray_2913_; lean_object* v_funcTable_2914_; lean_object* v___x_2915_; lean_object* v___x_2916_; lean_object* v___x_2917_; lean_object* v___x_2918_; lean_object* v___x_2919_; lean_object* v___x_2920_; lean_object* v___x_2921_; lean_object* v___x_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; lean_object* v___x_2925_; lean_object* v___x_2926_; lean_object* v___x_2927_; lean_object* v___x_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2931_; lean_object* v___x_2932_; lean_object* v___x_2933_; lean_object* v___x_2934_; lean_object* v___x_2935_; lean_object* v___x_2936_; lean_object* v___x_2937_; lean_object* v___x_2938_; lean_object* v___x_2939_; lean_object* v___x_2940_; lean_object* v___x_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; lean_object* v___x_2946_; lean_object* v___x_2947_; lean_object* v___x_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; lean_object* v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; lean_object* v___x_2962_; lean_object* v___x_2963_; lean_object* v___x_2964_; lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___x_2967_; lean_object* v___x_2968_; lean_object* v___x_2969_; lean_object* v___x_2970_; lean_object* v___x_2971_; lean_object* v___x_2972_; lean_object* v___x_2973_; 
v_name_2904_ = lean_ctor_get(v_x_2903_, 0);
lean_inc_ref(v_name_2904_);
v_processType_2905_ = lean_ctor_get(v_x_2903_, 1);
lean_inc_ref(v_processType_2905_);
v_isMainThread_2906_ = lean_ctor_get_uint8(v_x_2903_, sizeof(void*)*10);
v_samples_2907_ = lean_ctor_get(v_x_2903_, 2);
lean_inc_ref(v_samples_2907_);
v_markers_2908_ = lean_ctor_get(v_x_2903_, 3);
lean_inc_ref(v_markers_2908_);
v_stackTable_2909_ = lean_ctor_get(v_x_2903_, 4);
lean_inc_ref(v_stackTable_2909_);
v_frameTable_2910_ = lean_ctor_get(v_x_2903_, 5);
lean_inc_ref(v_frameTable_2910_);
v_resourceTable_2911_ = lean_ctor_get(v_x_2903_, 6);
lean_inc_ref(v_resourceTable_2911_);
v_nativeSymbols_2912_ = lean_ctor_get(v_x_2903_, 7);
lean_inc_ref(v_nativeSymbols_2912_);
v_stringArray_2913_ = lean_ctor_get(v_x_2903_, 8);
lean_inc_ref(v_stringArray_2913_);
v_funcTable_2914_ = lean_ctor_get(v_x_2903_, 9);
lean_inc_ref(v_funcTable_2914_);
lean_dec_ref(v_x_2903_);
v___x_2915_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0));
v___x_2916_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2916_, 0, v_name_2904_);
v___x_2917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2917_, 0, v___x_2915_);
lean_ctor_set(v___x_2917_, 1, v___x_2916_);
v___x_2918_ = lean_box(0);
v___x_2919_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2919_, 0, v___x_2917_);
lean_ctor_set(v___x_2919_, 1, v___x_2918_);
v___x_2920_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__19));
v___x_2921_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2921_, 0, v_processType_2905_);
v___x_2922_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2922_, 0, v___x_2920_);
lean_ctor_set(v___x_2922_, 1, v___x_2921_);
v___x_2923_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2923_, 0, v___x_2922_);
lean_ctor_set(v___x_2923_, 1, v___x_2918_);
v___x_2924_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__8));
v___x_2925_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_2925_, 0, v_isMainThread_2906_);
v___x_2926_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2926_, 0, v___x_2924_);
lean_ctor_set(v___x_2926_, 1, v___x_2925_);
v___x_2927_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2927_, 0, v___x_2926_);
lean_ctor_set(v___x_2927_, 1, v___x_2918_);
v___x_2928_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__13));
v___x_2929_ = l_Lean_Firefox_instToJsonSamplesTable_toJson(v_samples_2907_);
v___x_2930_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2930_, 0, v___x_2928_);
lean_ctor_set(v___x_2930_, 1, v___x_2929_);
v___x_2931_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2931_, 0, v___x_2930_);
lean_ctor_set(v___x_2931_, 1, v___x_2918_);
v___x_2932_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__18));
v___x_2933_ = l_Lean_Firefox_instToJsonRawMarkerTable_toJson(v_markers_2908_);
v___x_2934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2934_, 0, v___x_2932_);
lean_ctor_set(v___x_2934_, 1, v___x_2933_);
v___x_2935_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2935_, 0, v___x_2934_);
lean_ctor_set(v___x_2935_, 1, v___x_2918_);
v___x_2936_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__23));
v___x_2937_ = l_Lean_Firefox_instToJsonStackTable_toJson(v_stackTable_2909_);
v___x_2938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2938_, 0, v___x_2936_);
lean_ctor_set(v___x_2938_, 1, v___x_2937_);
v___x_2939_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2939_, 0, v___x_2938_);
lean_ctor_set(v___x_2939_, 1, v___x_2918_);
v___x_2940_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__28));
v___x_2941_ = l_Lean_Firefox_instToJsonFrameTable_toJson(v_frameTable_2910_);
v___x_2942_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2942_, 0, v___x_2940_);
lean_ctor_set(v___x_2942_, 1, v___x_2941_);
v___x_2943_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2943_, 0, v___x_2942_);
lean_ctor_set(v___x_2943_, 1, v___x_2918_);
v___x_2944_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__33));
v___x_2945_ = l_Lean_Firefox_instToJsonResourceTable_toJson(v_resourceTable_2911_);
v___x_2946_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2946_, 0, v___x_2944_);
lean_ctor_set(v___x_2946_, 1, v___x_2945_);
v___x_2947_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2947_, 0, v___x_2946_);
lean_ctor_set(v___x_2947_, 1, v___x_2918_);
v___x_2948_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__38));
v___x_2949_ = l_Lean_Firefox_instToJsonResourceTable_toJson(v_nativeSymbols_2912_);
v___x_2950_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2950_, 0, v___x_2948_);
lean_ctor_set(v___x_2950_, 1, v___x_2949_);
v___x_2951_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2951_, 0, v___x_2950_);
lean_ctor_set(v___x_2951_, 1, v___x_2918_);
v___x_2952_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__43));
v___x_2953_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonCategory_toJson_spec__0(v_stringArray_2913_);
v___x_2954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2954_, 0, v___x_2952_);
lean_ctor_set(v___x_2954_, 1, v___x_2953_);
v___x_2955_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2955_, 0, v___x_2954_);
lean_ctor_set(v___x_2955_, 1, v___x_2918_);
v___x_2956_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__48));
v___x_2957_ = l_Lean_Firefox_instToJsonFuncTable_toJson(v_funcTable_2914_);
v___x_2958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2958_, 0, v___x_2956_);
lean_ctor_set(v___x_2958_, 1, v___x_2957_);
v___x_2959_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2959_, 0, v___x_2958_);
lean_ctor_set(v___x_2959_, 1, v___x_2918_);
v___x_2960_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2960_, 0, v___x_2959_);
lean_ctor_set(v___x_2960_, 1, v___x_2918_);
v___x_2961_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2961_, 0, v___x_2955_);
lean_ctor_set(v___x_2961_, 1, v___x_2960_);
v___x_2962_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2962_, 0, v___x_2951_);
lean_ctor_set(v___x_2962_, 1, v___x_2961_);
v___x_2963_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2963_, 0, v___x_2947_);
lean_ctor_set(v___x_2963_, 1, v___x_2962_);
v___x_2964_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2964_, 0, v___x_2943_);
lean_ctor_set(v___x_2964_, 1, v___x_2963_);
v___x_2965_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2965_, 0, v___x_2939_);
lean_ctor_set(v___x_2965_, 1, v___x_2964_);
v___x_2966_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2966_, 0, v___x_2935_);
lean_ctor_set(v___x_2966_, 1, v___x_2965_);
v___x_2967_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2967_, 0, v___x_2931_);
lean_ctor_set(v___x_2967_, 1, v___x_2966_);
v___x_2968_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2968_, 0, v___x_2927_);
lean_ctor_set(v___x_2968_, 1, v___x_2967_);
v___x_2969_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2969_, 0, v___x_2923_);
lean_ctor_set(v___x_2969_, 1, v___x_2968_);
v___x_2970_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2970_, 0, v___x_2919_);
lean_ctor_set(v___x_2970_, 1, v___x_2969_);
v___x_2971_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_2972_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_2970_, v___x_2971_);
v___x_2973_ = l_Lean_Json_mkObj(v___x_2972_);
lean_dec(v___x_2972_);
return v___x_2973_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__0(lean_object* v_j_2976_, lean_object* v_k_2977_){
_start:
{
lean_object* v___x_2978_; lean_object* v___x_2979_; 
v___x_2978_ = l_Lean_Json_getObjValD(v_j_2976_, v_k_2977_);
v___x_2979_ = l_Lean_Firefox_instFromJsonProfileMeta_fromJson(v___x_2978_);
return v___x_2979_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__0___boxed(lean_object* v_j_2980_, lean_object* v_k_2981_){
_start:
{
lean_object* v_res_2982_; 
v_res_2982_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__0(v_j_2980_, v_k_2981_);
lean_dec_ref(v_k_2981_);
return v_res_2982_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1_spec__1_spec__2(size_t v_sz_2983_, size_t v_i_2984_, lean_object* v_bs_2985_){
_start:
{
uint8_t v___x_2986_; 
v___x_2986_ = lean_usize_dec_lt(v_i_2984_, v_sz_2983_);
if (v___x_2986_ == 0)
{
lean_object* v___x_2987_; 
v___x_2987_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2987_, 0, v_bs_2985_);
return v___x_2987_;
}
else
{
lean_object* v_v_2988_; lean_object* v___x_2989_; 
v_v_2988_ = lean_array_uget_borrowed(v_bs_2985_, v_i_2984_);
lean_inc(v_v_2988_);
v___x_2989_ = l_Lean_Firefox_instFromJsonThread_fromJson(v_v_2988_);
if (lean_ptr_tag(v___x_2989_) == 0)
{
lean_object* v_a_2990_; lean_object* v___x_2992_; uint8_t v_isShared_2993_; uint8_t v_isSharedCheck_2997_; 
lean_dec_ref(v_bs_2985_);
v_a_2990_ = lean_ctor_get(v___x_2989_, 0);
v_isSharedCheck_2997_ = !lean_is_exclusive(v___x_2989_);
if (v_isSharedCheck_2997_ == 0)
{
v___x_2992_ = v___x_2989_;
v_isShared_2993_ = v_isSharedCheck_2997_;
goto v_resetjp_2991_;
}
else
{
lean_inc(v_a_2990_);
lean_dec(v___x_2989_);
v___x_2992_ = lean_box(0);
v_isShared_2993_ = v_isSharedCheck_2997_;
goto v_resetjp_2991_;
}
v_resetjp_2991_:
{
lean_object* v___x_2995_; 
if (v_isShared_2993_ == 0)
{
v___x_2995_ = v___x_2992_;
goto v_reusejp_2994_;
}
else
{
lean_object* v_reuseFailAlloc_2996_; 
v_reuseFailAlloc_2996_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2996_, 0, v_a_2990_);
v___x_2995_ = v_reuseFailAlloc_2996_;
goto v_reusejp_2994_;
}
v_reusejp_2994_:
{
return v___x_2995_;
}
}
}
else
{
lean_object* v_a_2998_; lean_object* v___x_2999_; lean_object* v_bs_x27_3000_; size_t v___x_3001_; size_t v___x_3002_; lean_object* v___x_3003_; 
v_a_2998_ = lean_ctor_get(v___x_2989_, 0);
lean_inc(v_a_2998_);
lean_dec_ref_known(v___x_2989_, 1);
v___x_2999_ = lean_unsigned_to_nat(0u);
v_bs_x27_3000_ = lean_array_uset(v_bs_2985_, v_i_2984_, v___x_2999_);
v___x_3001_ = ((size_t)1ULL);
v___x_3002_ = lean_usize_add(v_i_2984_, v___x_3001_);
v___x_3003_ = lean_array_uset(v_bs_x27_3000_, v_i_2984_, v_a_2998_);
v_i_2984_ = v___x_3002_;
v_bs_2985_ = v___x_3003_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1_spec__1_spec__2___boxed(lean_object* v_sz_3005_, lean_object* v_i_3006_, lean_object* v_bs_3007_){
_start:
{
size_t v_sz_boxed_3008_; size_t v_i_boxed_3009_; lean_object* v_res_3010_; 
v_sz_boxed_3008_ = lean_unbox_usize(v_sz_3005_);
lean_dec(v_sz_3005_);
v_i_boxed_3009_ = lean_unbox_usize(v_i_3006_);
lean_dec(v_i_3006_);
v_res_3010_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1_spec__1_spec__2(v_sz_boxed_3008_, v_i_boxed_3009_, v_bs_3007_);
return v_res_3010_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1_spec__1(lean_object* v_x_3011_){
_start:
{
if (lean_obj_tag(v_x_3011_) == 4)
{
lean_object* v_elems_3012_; size_t v_sz_3013_; size_t v___x_3014_; lean_object* v___x_3015_; 
v_elems_3012_ = lean_ctor_get(v_x_3011_, 0);
lean_inc_ref(v_elems_3012_);
lean_dec_ref_known(v_x_3011_, 1);
v_sz_3013_ = lean_array_size(v_elems_3012_);
v___x_3014_ = ((size_t)0ULL);
v___x_3015_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1_spec__1_spec__2(v_sz_3013_, v___x_3014_, v_elems_3012_);
return v___x_3015_;
}
else
{
lean_object* v___x_3016_; lean_object* v___x_3017_; lean_object* v___x_3018_; lean_object* v___x_3019_; lean_object* v___x_3020_; lean_object* v___x_3021_; lean_object* v___x_3022_; 
v___x_3016_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_3017_ = lean_unsigned_to_nat(80u);
v___x_3018_ = l_Lean_Json_pretty(v_x_3011_, v___x_3017_);
v___x_3019_ = lean_string_append(v___x_3016_, v___x_3018_);
lean_dec_ref(v___x_3018_);
v___x_3020_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_3021_ = lean_string_append(v___x_3019_, v___x_3020_);
v___x_3022_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3022_, 0, v___x_3021_);
return v___x_3022_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1(lean_object* v_j_3023_, lean_object* v_k_3024_){
_start:
{
lean_object* v___x_3025_; lean_object* v___x_3026_; 
v___x_3025_ = l_Lean_Json_getObjValD(v_j_3023_, v_k_3024_);
v___x_3026_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1_spec__1(v___x_3025_);
return v___x_3026_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1___boxed(lean_object* v_j_3027_, lean_object* v_k_3028_){
_start:
{
lean_object* v_res_3029_; 
v_res_3029_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1(v_j_3027_, v_k_3028_);
lean_dec_ref(v_k_3028_);
return v_res_3029_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__3(void){
_start:
{
uint8_t v___x_3036_; lean_object* v___x_3037_; lean_object* v___x_3038_; 
v___x_3036_ = 1;
v___x_3037_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__2));
v___x_3038_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3037_, v___x_3036_);
return v___x_3038_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4(void){
_start:
{
lean_object* v___x_3039_; lean_object* v___x_3040_; lean_object* v___x_3041_; 
v___x_3039_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_3040_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__3, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__3);
v___x_3041_ = lean_string_append(v___x_3040_, v___x_3039_);
return v___x_3041_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__6(void){
_start:
{
uint8_t v___x_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; 
v___x_3044_ = 1;
v___x_3045_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__5));
v___x_3046_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3045_, v___x_3044_);
return v___x_3046_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__7(void){
_start:
{
lean_object* v___x_3047_; lean_object* v___x_3048_; lean_object* v___x_3049_; 
v___x_3047_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__6, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__6);
v___x_3048_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4);
v___x_3049_ = lean_string_append(v___x_3048_, v___x_3047_);
return v___x_3049_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__8(void){
_start:
{
lean_object* v___x_3050_; lean_object* v___x_3051_; lean_object* v___x_3052_; 
v___x_3050_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_3051_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__7, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__7);
v___x_3052_ = lean_string_append(v___x_3051_, v___x_3050_);
return v___x_3052_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__11(void){
_start:
{
uint8_t v___x_3056_; lean_object* v___x_3057_; lean_object* v___x_3058_; 
v___x_3056_ = 1;
v___x_3057_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__10));
v___x_3058_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3057_, v___x_3056_);
return v___x_3058_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__12(void){
_start:
{
lean_object* v___x_3059_; lean_object* v___x_3060_; lean_object* v___x_3061_; 
v___x_3059_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__11, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__11_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__11);
v___x_3060_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4);
v___x_3061_ = lean_string_append(v___x_3060_, v___x_3059_);
return v___x_3061_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__13(void){
_start:
{
lean_object* v___x_3062_; lean_object* v___x_3063_; lean_object* v___x_3064_; 
v___x_3062_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_3063_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__12, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__12_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__12);
v___x_3064_ = lean_string_append(v___x_3063_, v___x_3062_);
return v___x_3064_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__16(void){
_start:
{
uint8_t v___x_3068_; lean_object* v___x_3069_; lean_object* v___x_3070_; 
v___x_3068_ = 1;
v___x_3069_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__15));
v___x_3070_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3069_, v___x_3068_);
return v___x_3070_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__17(void){
_start:
{
lean_object* v___x_3071_; lean_object* v___x_3072_; lean_object* v___x_3073_; 
v___x_3071_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__16, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__16_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__16);
v___x_3072_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4);
v___x_3073_ = lean_string_append(v___x_3072_, v___x_3071_);
return v___x_3073_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__18(void){
_start:
{
lean_object* v___x_3074_; lean_object* v___x_3075_; lean_object* v___x_3076_; 
v___x_3074_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_3075_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__17, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__17_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__17);
v___x_3076_ = lean_string_append(v___x_3075_, v___x_3074_);
return v___x_3076_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonProfile_fromJson(lean_object* v_json_3077_){
_start:
{
lean_object* v___x_3078_; lean_object* v___x_3079_; 
v___x_3078_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__0));
lean_inc(v_json_3077_);
v___x_3079_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__0(v_json_3077_, v___x_3078_);
if (lean_ptr_tag(v___x_3079_) == 0)
{
lean_object* v_a_3080_; lean_object* v___x_3082_; uint8_t v_isShared_3083_; uint8_t v_isSharedCheck_3089_; 
lean_dec(v_json_3077_);
v_a_3080_ = lean_ctor_get(v___x_3079_, 0);
v_isSharedCheck_3089_ = !lean_is_exclusive(v___x_3079_);
if (v_isSharedCheck_3089_ == 0)
{
v___x_3082_ = v___x_3079_;
v_isShared_3083_ = v_isSharedCheck_3089_;
goto v_resetjp_3081_;
}
else
{
lean_inc(v_a_3080_);
lean_dec(v___x_3079_);
v___x_3082_ = lean_box(0);
v_isShared_3083_ = v_isSharedCheck_3089_;
goto v_resetjp_3081_;
}
v_resetjp_3081_:
{
lean_object* v___x_3084_; lean_object* v___x_3085_; lean_object* v___x_3087_; 
v___x_3084_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__8, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__8_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__8);
v___x_3085_ = lean_string_append(v___x_3084_, v_a_3080_);
lean_dec(v_a_3080_);
if (v_isShared_3083_ == 0)
{
lean_ctor_set(v___x_3082_, 0, v___x_3085_);
v___x_3087_ = v___x_3082_;
goto v_reusejp_3086_;
}
else
{
lean_object* v_reuseFailAlloc_3088_; 
v_reuseFailAlloc_3088_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3088_, 0, v___x_3085_);
v___x_3087_ = v_reuseFailAlloc_3088_;
goto v_reusejp_3086_;
}
v_reusejp_3086_:
{
return v___x_3087_;
}
}
}
else
{
lean_object* v_a_3090_; lean_object* v___x_3091_; lean_object* v___x_3092_; 
v_a_3090_ = lean_ctor_get(v___x_3079_, 0);
lean_inc(v_a_3090_);
lean_dec_ref_known(v___x_3079_, 1);
v___x_3091_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__9));
lean_inc(v_json_3077_);
v___x_3092_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(v_json_3077_, v___x_3091_);
if (lean_ptr_tag(v___x_3092_) == 0)
{
lean_object* v_a_3093_; lean_object* v___x_3095_; uint8_t v_isShared_3096_; uint8_t v_isSharedCheck_3102_; 
lean_dec(v_a_3090_);
lean_dec(v_json_3077_);
v_a_3093_ = lean_ctor_get(v___x_3092_, 0);
v_isSharedCheck_3102_ = !lean_is_exclusive(v___x_3092_);
if (v_isSharedCheck_3102_ == 0)
{
v___x_3095_ = v___x_3092_;
v_isShared_3096_ = v_isSharedCheck_3102_;
goto v_resetjp_3094_;
}
else
{
lean_inc(v_a_3093_);
lean_dec(v___x_3092_);
v___x_3095_ = lean_box(0);
v_isShared_3096_ = v_isSharedCheck_3102_;
goto v_resetjp_3094_;
}
v_resetjp_3094_:
{
lean_object* v___x_3097_; lean_object* v___x_3098_; lean_object* v___x_3100_; 
v___x_3097_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__13, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__13_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__13);
v___x_3098_ = lean_string_append(v___x_3097_, v_a_3093_);
lean_dec(v_a_3093_);
if (v_isShared_3096_ == 0)
{
lean_ctor_set(v___x_3095_, 0, v___x_3098_);
v___x_3100_ = v___x_3095_;
goto v_reusejp_3099_;
}
else
{
lean_object* v_reuseFailAlloc_3101_; 
v_reuseFailAlloc_3101_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3101_, 0, v___x_3098_);
v___x_3100_ = v_reuseFailAlloc_3101_;
goto v_reusejp_3099_;
}
v_reusejp_3099_:
{
return v___x_3100_;
}
}
}
else
{
lean_object* v_a_3103_; lean_object* v___x_3104_; lean_object* v___x_3105_; 
v_a_3103_ = lean_ctor_get(v___x_3092_, 0);
lean_inc(v_a_3103_);
lean_dec_ref_known(v___x_3092_, 1);
v___x_3104_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__14));
v___x_3105_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1(v_json_3077_, v___x_3104_);
if (lean_ptr_tag(v___x_3105_) == 0)
{
lean_object* v_a_3106_; lean_object* v___x_3108_; uint8_t v_isShared_3109_; uint8_t v_isSharedCheck_3115_; 
lean_dec(v_a_3103_);
lean_dec(v_a_3090_);
v_a_3106_ = lean_ctor_get(v___x_3105_, 0);
v_isSharedCheck_3115_ = !lean_is_exclusive(v___x_3105_);
if (v_isSharedCheck_3115_ == 0)
{
v___x_3108_ = v___x_3105_;
v_isShared_3109_ = v_isSharedCheck_3115_;
goto v_resetjp_3107_;
}
else
{
lean_inc(v_a_3106_);
lean_dec(v___x_3105_);
v___x_3108_ = lean_box(0);
v_isShared_3109_ = v_isSharedCheck_3115_;
goto v_resetjp_3107_;
}
v_resetjp_3107_:
{
lean_object* v___x_3110_; lean_object* v___x_3111_; lean_object* v___x_3113_; 
v___x_3110_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__18, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__18_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__18);
v___x_3111_ = lean_string_append(v___x_3110_, v_a_3106_);
lean_dec(v_a_3106_);
if (v_isShared_3109_ == 0)
{
lean_ctor_set(v___x_3108_, 0, v___x_3111_);
v___x_3113_ = v___x_3108_;
goto v_reusejp_3112_;
}
else
{
lean_object* v_reuseFailAlloc_3114_; 
v_reuseFailAlloc_3114_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3114_, 0, v___x_3111_);
v___x_3113_ = v_reuseFailAlloc_3114_;
goto v_reusejp_3112_;
}
v_reusejp_3112_:
{
return v___x_3113_;
}
}
}
else
{
lean_object* v_a_3116_; lean_object* v___x_3118_; uint8_t v_isShared_3119_; uint8_t v_isSharedCheck_3124_; 
v_a_3116_ = lean_ctor_get(v___x_3105_, 0);
v_isSharedCheck_3124_ = !lean_is_exclusive(v___x_3105_);
if (v_isSharedCheck_3124_ == 0)
{
v___x_3118_ = v___x_3105_;
v_isShared_3119_ = v_isSharedCheck_3124_;
goto v_resetjp_3117_;
}
else
{
lean_inc(v_a_3116_);
lean_dec(v___x_3105_);
v___x_3118_ = lean_box(0);
v_isShared_3119_ = v_isSharedCheck_3124_;
goto v_resetjp_3117_;
}
v_resetjp_3117_:
{
lean_object* v___x_3120_; lean_object* v___x_3122_; 
v___x_3120_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3120_, 0, v_a_3090_);
lean_ctor_set(v___x_3120_, 1, v_a_3103_);
lean_ctor_set(v___x_3120_, 2, v_a_3116_);
if (v_isShared_3119_ == 0)
{
lean_ctor_set(v___x_3118_, 0, v___x_3120_);
v___x_3122_ = v___x_3118_;
goto v_reusejp_3121_;
}
else
{
lean_object* v_reuseFailAlloc_3123_; 
v_reuseFailAlloc_3123_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3123_, 0, v___x_3120_);
v___x_3122_ = v_reuseFailAlloc_3123_;
goto v_reusejp_3121_;
}
v_reusejp_3121_:
{
return v___x_3122_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfile_toJson_spec__0_spec__0(size_t v_sz_3127_, size_t v_i_3128_, lean_object* v_bs_3129_){
_start:
{
uint8_t v___x_3130_; 
v___x_3130_ = lean_usize_dec_lt(v_i_3128_, v_sz_3127_);
if (v___x_3130_ == 0)
{
return v_bs_3129_;
}
else
{
lean_object* v_v_3131_; lean_object* v___x_3132_; lean_object* v_bs_x27_3133_; lean_object* v___x_3134_; size_t v___x_3135_; size_t v___x_3136_; lean_object* v___x_3137_; 
v_v_3131_ = lean_array_uget(v_bs_3129_, v_i_3128_);
v___x_3132_ = lean_unsigned_to_nat(0u);
v_bs_x27_3133_ = lean_array_uset(v_bs_3129_, v_i_3128_, v___x_3132_);
v___x_3134_ = l_Lean_Firefox_instToJsonThread_toJson(v_v_3131_);
v___x_3135_ = ((size_t)1ULL);
v___x_3136_ = lean_usize_add(v_i_3128_, v___x_3135_);
v___x_3137_ = lean_array_uset(v_bs_x27_3133_, v_i_3128_, v___x_3134_);
v_i_3128_ = v___x_3136_;
v_bs_3129_ = v___x_3137_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfile_toJson_spec__0_spec__0___boxed(lean_object* v_sz_3139_, lean_object* v_i_3140_, lean_object* v_bs_3141_){
_start:
{
size_t v_sz_boxed_3142_; size_t v_i_boxed_3143_; lean_object* v_res_3144_; 
v_sz_boxed_3142_ = lean_unbox_usize(v_sz_3139_);
lean_dec(v_sz_3139_);
v_i_boxed_3143_ = lean_unbox_usize(v_i_3140_);
lean_dec(v_i_3140_);
v_res_3144_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfile_toJson_spec__0_spec__0(v_sz_boxed_3142_, v_i_boxed_3143_, v_bs_3141_);
return v_res_3144_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfile_toJson_spec__0(lean_object* v_a_3145_){
_start:
{
size_t v_sz_3146_; size_t v___x_3147_; lean_object* v___x_3148_; lean_object* v___x_3149_; 
v_sz_3146_ = lean_array_size(v_a_3145_);
v___x_3147_ = ((size_t)0ULL);
v___x_3148_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfile_toJson_spec__0_spec__0(v_sz_3146_, v___x_3147_, v_a_3145_);
v___x_3149_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3149_, 0, v___x_3148_);
return v___x_3149_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonProfile_toJson(lean_object* v_x_3150_){
_start:
{
lean_object* v_meta_3151_; lean_object* v_libs_3152_; lean_object* v_threads_3153_; lean_object* v___x_3154_; lean_object* v___x_3155_; lean_object* v___x_3156_; lean_object* v___x_3157_; lean_object* v___x_3158_; lean_object* v___x_3159_; lean_object* v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; lean_object* v___x_3165_; lean_object* v___x_3166_; lean_object* v___x_3167_; lean_object* v___x_3168_; lean_object* v___x_3169_; lean_object* v___x_3170_; lean_object* v___x_3171_; lean_object* v___x_3172_; 
v_meta_3151_ = lean_ctor_get(v_x_3150_, 0);
lean_inc_ref(v_meta_3151_);
v_libs_3152_ = lean_ctor_get(v_x_3150_, 1);
lean_inc_ref(v_libs_3152_);
v_threads_3153_ = lean_ctor_get(v_x_3150_, 2);
lean_inc_ref(v_threads_3153_);
lean_dec_ref(v_x_3150_);
v___x_3154_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__0));
v___x_3155_ = l_Lean_Firefox_instToJsonProfileMeta_toJson(v_meta_3151_);
v___x_3156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3156_, 0, v___x_3154_);
lean_ctor_set(v___x_3156_, 1, v___x_3155_);
v___x_3157_ = lean_box(0);
v___x_3158_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3158_, 0, v___x_3156_);
lean_ctor_set(v___x_3158_, 1, v___x_3157_);
v___x_3159_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__9));
v___x_3160_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1(v_libs_3152_);
v___x_3161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3161_, 0, v___x_3159_);
lean_ctor_set(v___x_3161_, 1, v___x_3160_);
v___x_3162_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3162_, 0, v___x_3161_);
lean_ctor_set(v___x_3162_, 1, v___x_3157_);
v___x_3163_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__14));
v___x_3164_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfile_toJson_spec__0(v_threads_3153_);
v___x_3165_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3165_, 0, v___x_3163_);
lean_ctor_set(v___x_3165_, 1, v___x_3164_);
v___x_3166_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3166_, 0, v___x_3165_);
lean_ctor_set(v___x_3166_, 1, v___x_3157_);
v___x_3167_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3167_, 0, v___x_3166_);
lean_ctor_set(v___x_3167_, 1, v___x_3157_);
v___x_3168_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3168_, 0, v___x_3162_);
lean_ctor_set(v___x_3168_, 1, v___x_3167_);
v___x_3169_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3169_, 0, v___x_3158_);
lean_ctor_set(v___x_3169_, 1, v___x_3168_);
v___x_3170_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_3171_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_3169_, v___x_3170_);
v___x_3172_ = l_Lean_Json_mkObj(v___x_3171_);
lean_dec(v___x_3171_);
return v___x_3172_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f(lean_object* v_x_3244_){
_start:
{
switch(lean_ptr_tag(v_x_3244_))
{
case 9:
{
lean_object* v_data_3245_; lean_object* v_children_3246_; double v_startTime_3247_; double v___x_3248_; uint8_t v___x_3249_; 
v_data_3245_ = lean_ctor_get(v_x_3244_, 0);
v_children_3246_ = lean_ctor_get(v_x_3244_, 2);
v_startTime_3247_ = lean_ctor_get_float(v_data_3245_, sizeof(void*)*3);
v___x_3248_ = lean_float_of_bits(0ULL);
v___x_3249_ = lean_float_beq(v_startTime_3247_, v___x_3248_);
if (v___x_3249_ == 0)
{
lean_object* v___x_3250_; lean_object* v___x_3251_; 
v___x_3250_ = lean_box_float(v_startTime_3247_);
v___x_3251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3251_, 0, v___x_3250_);
return v___x_3251_;
}
else
{
lean_object* v___x_3252_; lean_object* v___x_3253_; size_t v_sz_3254_; size_t v___x_3255_; lean_object* v___x_3256_; lean_object* v_fst_3257_; 
v___x_3252_ = lean_box(0);
v___x_3253_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f_spec__0___closed__0));
v_sz_3254_ = lean_array_size(v_children_3246_);
v___x_3255_ = ((size_t)0ULL);
v___x_3256_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f_spec__0(v_children_3246_, v_sz_3254_, v___x_3255_, v___x_3253_);
v_fst_3257_ = lean_ctor_get(v___x_3256_, 0);
lean_inc(v_fst_3257_);
lean_dec_ref(v___x_3256_);
if (!lean_is_scalar(v_fst_3257_))
{
lean_object* v_val_3258_; 
v_val_3258_ = lean_ctor_get(v_fst_3257_, 0);
lean_inc(v_val_3258_);
lean_dec_ref_known(v_fst_3257_, 1);
if (lean_obj_tag(v_val_3258_) == 1)
{
return v_val_3258_;
}
else
{
lean_dec(v_val_3258_);
return v___x_3252_;
}
}
else
{
return v___x_3252_;
}
}
}
case 3:
{
lean_object* v_a_3259_; 
v_a_3259_ = lean_ctor_get(v_x_3244_, 1);
v_x_3244_ = v_a_3259_;
goto _start;
}
default: 
{
lean_object* v___x_3261_; 
v___x_3261_ = lean_box(0);
return v___x_3261_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f_spec__0(lean_object* v_as_3262_, size_t v_sz_3263_, size_t v_i_3264_, lean_object* v_b_3265_){
_start:
{
uint8_t v___x_3266_; 
v___x_3266_ = lean_usize_dec_lt(v_i_3264_, v_sz_3263_);
if (v___x_3266_ == 0)
{
lean_inc_ref(v_b_3265_);
return v_b_3265_;
}
else
{
lean_object* v___x_3267_; lean_object* v_a_3268_; lean_object* v___x_3269_; 
v___x_3267_ = lean_box(0);
v_a_3268_ = lean_array_uget_borrowed(v_as_3262_, v_i_3264_);
v___x_3269_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f(v_a_3268_);
if (!lean_is_scalar(v___x_3269_))
{
lean_object* v___x_3274_; lean_object* v___x_3275_; 
v___x_3274_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3274_, 0, v___x_3269_);
v___x_3275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3275_, 0, v___x_3274_);
lean_ctor_set(v___x_3275_, 1, v___x_3267_);
return v___x_3275_;
}
else
{
lean_object* v___x_3270_; size_t v___x_3271_; size_t v___x_3272_; 
v___x_3270_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f_spec__0___closed__0));
v___x_3271_ = ((size_t)1ULL);
v___x_3272_ = lean_usize_add(v_i_3264_, v___x_3271_);
v_i_3264_ = v___x_3272_;
v_b_3265_ = v___x_3270_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f_spec__0___boxed(lean_object* v_as_3276_, lean_object* v_sz_3277_, lean_object* v_i_3278_, lean_object* v_b_3279_){
_start:
{
size_t v_sz_boxed_3280_; size_t v_i_boxed_3281_; lean_object* v_res_3282_; 
v_sz_boxed_3280_ = lean_unbox_usize(v_sz_3277_);
lean_dec(v_sz_3277_);
v_i_boxed_3281_ = lean_unbox_usize(v_i_3278_);
lean_dec(v_i_3278_);
v_res_3282_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f_spec__0(v_as_3276_, v_sz_boxed_3280_, v_i_boxed_3281_, v_b_3279_);
lean_dec_ref(v_b_3279_);
lean_dec_ref(v_as_3276_);
return v_res_3282_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f___boxed(lean_object* v_x_3283_){
_start:
{
lean_object* v_res_3284_; 
v_res_3284_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f(v_x_3283_);
lean_dec_ref(v_x_3283_);
return v_res_3284_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7___redArg(lean_object* v_a_3285_, lean_object* v_x_3286_){
_start:
{
if (!lean_is_scalar(v_x_3286_))
{
lean_object* v_key_3288_; lean_object* v_value_3289_; lean_object* v_tail_3290_; uint8_t v___x_3291_; 
v_key_3288_ = lean_ctor_get(v_x_3286_, 0);
v_value_3289_ = lean_ctor_get(v_x_3286_, 1);
v_tail_3290_ = lean_ctor_get(v_x_3286_, 2);
v___x_3291_ = lean_nat_dec_eq(v_key_3288_, v_a_3285_);
if (v___x_3291_ == 0)
{
v_x_3286_ = v_tail_3290_;
goto _start;
}
else
{
lean_object* v___x_3293_; 
lean_inc(v_value_3289_);
v___x_3293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3293_, 0, v_value_3289_);
return v___x_3293_;
}
}
else
{
lean_object* v___x_3287_; 
v___x_3287_ = lean_box(0);
return v___x_3287_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7___redArg___boxed(lean_object* v_a_3294_, lean_object* v_x_3295_){
_start:
{
lean_object* v_res_3296_; 
v_res_3296_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7___redArg(v_a_3294_, v_x_3295_);
lean_dec(v_x_3295_);
lean_dec(v_a_3294_);
return v_res_3296_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3___redArg(lean_object* v_m_3297_, lean_object* v_a_3298_){
_start:
{
lean_object* v_buckets_3299_; lean_object* v___x_3300_; uint64_t v___x_3301_; uint64_t v___x_3302_; uint64_t v___x_3303_; uint64_t v_fold_3304_; uint64_t v___x_3305_; uint64_t v___x_3306_; uint64_t v___x_3307_; size_t v___x_3308_; size_t v___x_3309_; size_t v___x_3310_; size_t v___x_3311_; size_t v___x_3312_; lean_object* v___x_3313_; lean_object* v___x_3314_; 
v_buckets_3299_ = lean_ctor_get(v_m_3297_, 1);
v___x_3300_ = lean_array_get_size(v_buckets_3299_);
v___x_3301_ = lean_uint64_of_nat(v_a_3298_);
v___x_3302_ = 32ULL;
v___x_3303_ = lean_uint64_shift_right(v___x_3301_, v___x_3302_);
v_fold_3304_ = lean_uint64_xor(v___x_3301_, v___x_3303_);
v___x_3305_ = 16ULL;
v___x_3306_ = lean_uint64_shift_right(v_fold_3304_, v___x_3305_);
v___x_3307_ = lean_uint64_xor(v_fold_3304_, v___x_3306_);
v___x_3308_ = lean_uint64_to_usize(v___x_3307_);
v___x_3309_ = lean_usize_of_nat(v___x_3300_);
v___x_3310_ = ((size_t)1ULL);
v___x_3311_ = lean_usize_sub(v___x_3309_, v___x_3310_);
v___x_3312_ = lean_usize_land(v___x_3308_, v___x_3311_);
v___x_3313_ = lean_array_uget_borrowed(v_buckets_3299_, v___x_3312_);
v___x_3314_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7___redArg(v_a_3298_, v___x_3313_);
return v___x_3314_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3___redArg___boxed(lean_object* v_m_3315_, lean_object* v_a_3316_){
_start:
{
lean_object* v_res_3317_; 
v_res_3317_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3___redArg(v_m_3315_, v_a_3316_);
lean_dec(v_a_3316_);
lean_dec_ref(v_m_3315_);
return v_res_3317_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__5(lean_object* v___x_3318_, lean_object* v_as_3319_, lean_object* v_j_3320_){
_start:
{
lean_object* v___x_3321_; uint8_t v___x_3322_; 
v___x_3321_ = lean_array_get_size(v_as_3319_);
v___x_3322_ = lean_nat_dec_lt(v_j_3320_, v___x_3321_);
if (v___x_3322_ == 0)
{
lean_object* v___x_3323_; 
lean_dec(v_j_3320_);
v___x_3323_ = lean_box(0);
return v___x_3323_;
}
else
{
lean_object* v___x_3324_; lean_object* v_name_3325_; uint8_t v___x_3326_; 
v___x_3324_ = lean_array_fget_borrowed(v_as_3319_, v_j_3320_);
v_name_3325_ = lean_ctor_get(v___x_3324_, 0);
v___x_3326_ = l_Lean_Name_isPrefixOf(v_name_3325_, v___x_3318_);
if (v___x_3326_ == 0)
{
lean_object* v___x_3327_; lean_object* v___x_3328_; 
v___x_3327_ = lean_unsigned_to_nat(1u);
v___x_3328_ = lean_nat_add(v_j_3320_, v___x_3327_);
lean_dec(v_j_3320_);
v_j_3320_ = v___x_3328_;
goto _start;
}
else
{
lean_object* v___x_3330_; 
v___x_3330_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3330_, 0, v_j_3320_);
return v___x_3330_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__5___boxed(lean_object* v___x_3331_, lean_object* v_as_3332_, lean_object* v_j_3333_){
_start:
{
lean_object* v_res_3334_; 
v_res_3334_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__5(v___x_3331_, v_as_3332_, v_j_3333_);
lean_dec_ref(v_as_3332_);
lean_dec(v___x_3331_);
return v_res_3334_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1_spec__2(lean_object* v_x_3335_, lean_object* v_x_3336_){
_start:
{
if (!lean_is_scalar(v_x_3335_))
{
if (!lean_is_scalar(v_x_3336_))
{
lean_object* v_val_3340_; lean_object* v_val_3341_; uint8_t v___x_3342_; 
v_val_3340_ = lean_ctor_get(v_x_3335_, 0);
v_val_3341_ = lean_ctor_get(v_x_3336_, 0);
v___x_3342_ = lean_nat_dec_eq(v_val_3340_, v_val_3341_);
return v___x_3342_;
}
else
{
uint8_t v___x_3339_; 
v___x_3339_ = 0;
return v___x_3339_;
}
}
else
{
if (!lean_is_scalar(v_x_3336_))
{
uint8_t v___x_3338_; 
v___x_3338_ = 0;
return v___x_3338_;
}
else
{
uint8_t v___x_3337_; 
v___x_3337_ = 1;
return v___x_3337_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1_spec__2___boxed(lean_object* v_x_3343_, lean_object* v_x_3344_){
_start:
{
uint8_t v_res_3345_; lean_object* v_r_3346_; 
v_res_3345_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1_spec__2(v_x_3343_, v_x_3344_);
lean_dec(v_x_3344_);
lean_dec(v_x_3343_);
v_r_3346_ = lean_box(v_res_3345_);
return v_r_3346_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__5___redArg(lean_object* v_a_3347_, lean_object* v_b_3348_, lean_object* v_x_3349_){
_start:
{
if (!lean_is_scalar(v_x_3349_))
{
lean_object* v_key_3350_; lean_object* v_value_3351_; lean_object* v_tail_3352_; lean_object* v___x_3354_; uint8_t v_isShared_3355_; uint8_t v_isSharedCheck_3368_; 
v_key_3350_ = lean_ctor_get(v_x_3349_, 0);
v_value_3351_ = lean_ctor_get(v_x_3349_, 1);
v_tail_3352_ = lean_ctor_get(v_x_3349_, 2);
v_isSharedCheck_3368_ = !lean_is_exclusive(v_x_3349_);
if (v_isSharedCheck_3368_ == 0)
{
v___x_3354_ = v_x_3349_;
v_isShared_3355_ = v_isSharedCheck_3368_;
goto v_resetjp_3353_;
}
else
{
lean_inc(v_tail_3352_);
lean_inc(v_value_3351_);
lean_inc(v_key_3350_);
lean_dec(v_x_3349_);
v___x_3354_ = lean_box(0);
v_isShared_3355_ = v_isSharedCheck_3368_;
goto v_resetjp_3353_;
}
v_resetjp_3353_:
{
lean_object* v_fst_3361_; lean_object* v_snd_3362_; lean_object* v_fst_3363_; lean_object* v_snd_3364_; uint8_t v___x_3365_; 
v_fst_3361_ = lean_ctor_get(v_key_3350_, 0);
v_snd_3362_ = lean_ctor_get(v_key_3350_, 1);
v_fst_3363_ = lean_ctor_get(v_a_3347_, 0);
v_snd_3364_ = lean_ctor_get(v_a_3347_, 1);
v___x_3365_ = lean_nat_dec_eq(v_fst_3361_, v_fst_3363_);
if (v___x_3365_ == 0)
{
goto v___jp_3356_;
}
else
{
uint8_t v___x_3366_; 
v___x_3366_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1_spec__2(v_snd_3362_, v_snd_3364_);
if (v___x_3366_ == 0)
{
goto v___jp_3356_;
}
else
{
lean_object* v___x_3367_; 
lean_del_object(v___x_3354_);
lean_dec(v_value_3351_);
lean_dec(v_key_3350_);
v___x_3367_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3367_, 0, v_a_3347_);
lean_ctor_set(v___x_3367_, 1, v_b_3348_);
lean_ctor_set(v___x_3367_, 2, v_tail_3352_);
return v___x_3367_;
}
}
v___jp_3356_:
{
lean_object* v___x_3357_; lean_object* v___x_3359_; 
v___x_3357_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__5___redArg(v_a_3347_, v_b_3348_, v_tail_3352_);
if (v_isShared_3355_ == 0)
{
lean_ctor_set(v___x_3354_, 2, v___x_3357_);
v___x_3359_ = v___x_3354_;
goto v_reusejp_3358_;
}
else
{
lean_object* v_reuseFailAlloc_3360_; 
v_reuseFailAlloc_3360_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3360_, 0, v_key_3350_);
lean_ctor_set(v_reuseFailAlloc_3360_, 1, v_value_3351_);
lean_ctor_set(v_reuseFailAlloc_3360_, 2, v___x_3357_);
v___x_3359_ = v_reuseFailAlloc_3360_;
goto v_reusejp_3358_;
}
v_reusejp_3358_:
{
return v___x_3359_;
}
}
}
}
else
{
lean_dec(v_b_3348_);
lean_dec_ref(v_a_3347_);
return v_x_3349_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6_spec__12___redArg(lean_object* v_x_3369_, lean_object* v_x_3370_){
_start:
{
if (!lean_is_scalar(v_x_3370_))
{
lean_object* v_key_3371_; lean_object* v_value_3372_; lean_object* v_tail_3373_; lean_object* v___x_3375_; uint8_t v_isShared_3376_; uint8_t v_isSharedCheck_3406_; 
v_key_3371_ = lean_ctor_get(v_x_3370_, 0);
v_value_3372_ = lean_ctor_get(v_x_3370_, 1);
v_tail_3373_ = lean_ctor_get(v_x_3370_, 2);
v_isSharedCheck_3406_ = !lean_is_exclusive(v_x_3370_);
if (v_isSharedCheck_3406_ == 0)
{
v___x_3375_ = v_x_3370_;
v_isShared_3376_ = v_isSharedCheck_3406_;
goto v_resetjp_3374_;
}
else
{
lean_inc(v_tail_3373_);
lean_inc(v_value_3372_);
lean_inc(v_key_3371_);
lean_dec(v_x_3370_);
v___x_3375_ = lean_box(0);
v_isShared_3376_ = v_isSharedCheck_3406_;
goto v_resetjp_3374_;
}
v_resetjp_3374_:
{
lean_object* v_fst_3377_; lean_object* v_snd_3378_; lean_object* v___x_3379_; uint64_t v___x_3380_; uint64_t v___y_3382_; 
v_fst_3377_ = lean_ctor_get(v_key_3371_, 0);
v_snd_3378_ = lean_ctor_get(v_key_3371_, 1);
v___x_3379_ = lean_array_get_size(v_x_3369_);
v___x_3380_ = lean_uint64_of_nat(v_fst_3377_);
if (!lean_is_scalar(v_snd_3378_))
{
lean_object* v_val_3402_; uint64_t v___x_3403_; uint64_t v___x_3404_; uint64_t v___x_3405_; 
v_val_3402_ = lean_ctor_get(v_snd_3378_, 0);
v___x_3403_ = lean_uint64_of_nat(v_val_3402_);
v___x_3404_ = 13ULL;
v___x_3405_ = lean_uint64_mix_hash(v___x_3403_, v___x_3404_);
v___y_3382_ = v___x_3405_;
goto v___jp_3381_;
}
else
{
uint64_t v___x_3401_; 
v___x_3401_ = 11ULL;
v___y_3382_ = v___x_3401_;
goto v___jp_3381_;
}
v___jp_3381_:
{
uint64_t v___x_3383_; uint64_t v___x_3384_; uint64_t v___x_3385_; uint64_t v_fold_3386_; uint64_t v___x_3387_; uint64_t v___x_3388_; uint64_t v___x_3389_; size_t v___x_3390_; size_t v___x_3391_; size_t v___x_3392_; size_t v___x_3393_; size_t v___x_3394_; lean_object* v___x_3395_; lean_object* v___x_3397_; 
v___x_3383_ = lean_uint64_mix_hash(v___x_3380_, v___y_3382_);
v___x_3384_ = 32ULL;
v___x_3385_ = lean_uint64_shift_right(v___x_3383_, v___x_3384_);
v_fold_3386_ = lean_uint64_xor(v___x_3383_, v___x_3385_);
v___x_3387_ = 16ULL;
v___x_3388_ = lean_uint64_shift_right(v_fold_3386_, v___x_3387_);
v___x_3389_ = lean_uint64_xor(v_fold_3386_, v___x_3388_);
v___x_3390_ = lean_uint64_to_usize(v___x_3389_);
v___x_3391_ = lean_usize_of_nat(v___x_3379_);
v___x_3392_ = ((size_t)1ULL);
v___x_3393_ = lean_usize_sub(v___x_3391_, v___x_3392_);
v___x_3394_ = lean_usize_land(v___x_3390_, v___x_3393_);
v___x_3395_ = lean_array_uget_borrowed(v_x_3369_, v___x_3394_);
lean_inc(v___x_3395_);
if (v_isShared_3376_ == 0)
{
lean_ctor_set(v___x_3375_, 2, v___x_3395_);
v___x_3397_ = v___x_3375_;
goto v_reusejp_3396_;
}
else
{
lean_object* v_reuseFailAlloc_3400_; 
v_reuseFailAlloc_3400_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3400_, 0, v_key_3371_);
lean_ctor_set(v_reuseFailAlloc_3400_, 1, v_value_3372_);
lean_ctor_set(v_reuseFailAlloc_3400_, 2, v___x_3395_);
v___x_3397_ = v_reuseFailAlloc_3400_;
goto v_reusejp_3396_;
}
v_reusejp_3396_:
{
lean_object* v___x_3398_; 
v___x_3398_ = lean_array_uset(v_x_3369_, v___x_3394_, v___x_3397_);
v_x_3369_ = v___x_3398_;
v_x_3370_ = v_tail_3373_;
goto _start;
}
}
}
}
else
{
return v_x_3369_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6___redArg(lean_object* v_i_3407_, lean_object* v_source_3408_, lean_object* v_target_3409_){
_start:
{
lean_object* v___x_3410_; uint8_t v___x_3411_; 
v___x_3410_ = lean_array_get_size(v_source_3408_);
v___x_3411_ = lean_nat_dec_lt(v_i_3407_, v___x_3410_);
if (v___x_3411_ == 0)
{
lean_dec_ref(v_source_3408_);
lean_dec(v_i_3407_);
return v_target_3409_;
}
else
{
lean_object* v_xs_3412_; lean_object* v_es_3413_; lean_object* v___x_3414_; lean_object* v_source_3415_; lean_object* v_target_3416_; lean_object* v___x_3417_; lean_object* v___x_3418_; 
v_xs_3412_ = lean_ensure_exclusive_array(v_source_3408_);
v_es_3413_ = lean_array_fget_borrowed(v_xs_3412_, v_i_3407_);
v___x_3414_ = lean_box(0);
v_source_3415_ = lean_array_fset_exclusive_no_dec(v_xs_3412_, v_i_3407_, v___x_3414_);
v_target_3416_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6_spec__12___redArg(v_target_3409_, v_es_3413_);
v___x_3417_ = lean_unsigned_to_nat(1u);
v___x_3418_ = lean_nat_add(v_i_3407_, v___x_3417_);
lean_dec(v_i_3407_);
v_i_3407_ = v___x_3418_;
v_source_3408_ = v_source_3415_;
v_target_3409_ = v_target_3416_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4___redArg(lean_object* v_data_3420_){
_start:
{
lean_object* v___x_3421_; lean_object* v___x_3422_; lean_object* v_nbuckets_3423_; lean_object* v___x_3424_; lean_object* v___x_3425_; lean_object* v___x_3426_; lean_object* v___x_3427_; lean_object* v___x_3428_; 
v___x_3421_ = lean_array_get_size(v_data_3420_);
v___x_3422_ = lean_unsigned_to_nat(2u);
v_nbuckets_3423_ = lean_nat_mul(v___x_3421_, v___x_3422_);
v___x_3424_ = lean_unsigned_to_nat(0u);
v___x_3425_ = lean_box(0);
v___x_3426_ = lean_mk_array(v_nbuckets_3423_, v___x_3425_);
v___x_3427_ = lean_array_propagate_mark(v_data_3420_, v___x_3426_);
v___x_3428_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6___redArg(v___x_3424_, v_data_3420_, v___x_3427_);
return v___x_3428_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3___redArg(lean_object* v_a_3429_, lean_object* v_x_3430_){
_start:
{
if (!lean_is_scalar(v_x_3430_))
{
lean_object* v_key_3432_; lean_object* v_tail_3433_; lean_object* v_fst_3434_; lean_object* v_snd_3435_; lean_object* v_fst_3436_; lean_object* v_snd_3437_; uint8_t v___x_3438_; 
v_key_3432_ = lean_ctor_get(v_x_3430_, 0);
v_tail_3433_ = lean_ctor_get(v_x_3430_, 2);
v_fst_3434_ = lean_ctor_get(v_key_3432_, 0);
v_snd_3435_ = lean_ctor_get(v_key_3432_, 1);
v_fst_3436_ = lean_ctor_get(v_a_3429_, 0);
v_snd_3437_ = lean_ctor_get(v_a_3429_, 1);
v___x_3438_ = lean_nat_dec_eq(v_fst_3434_, v_fst_3436_);
if (v___x_3438_ == 0)
{
v_x_3430_ = v_tail_3433_;
goto _start;
}
else
{
uint8_t v___x_3440_; 
v___x_3440_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1_spec__2(v_snd_3435_, v_snd_3437_);
if (v___x_3440_ == 0)
{
v_x_3430_ = v_tail_3433_;
goto _start;
}
else
{
return v___x_3440_;
}
}
}
else
{
uint8_t v___x_3431_; 
v___x_3431_ = 0;
return v___x_3431_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3___redArg___boxed(lean_object* v_a_3442_, lean_object* v_x_3443_){
_start:
{
uint8_t v_res_3444_; lean_object* v_r_3445_; 
v_res_3444_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3___redArg(v_a_3442_, v_x_3443_);
lean_dec(v_x_3443_);
lean_dec_ref(v_a_3442_);
v_r_3445_ = lean_box(v_res_3444_);
return v_r_3445_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2___redArg(lean_object* v_m_3446_, lean_object* v_a_3447_, lean_object* v_b_3448_){
_start:
{
lean_object* v_size_3449_; lean_object* v_buckets_3450_; lean_object* v___x_3452_; uint8_t v_isShared_3453_; uint8_t v_isSharedCheck_3503_; 
v_size_3449_ = lean_ctor_get(v_m_3446_, 0);
v_buckets_3450_ = lean_ctor_get(v_m_3446_, 1);
v_isSharedCheck_3503_ = !lean_is_exclusive(v_m_3446_);
if (v_isSharedCheck_3503_ == 0)
{
v___x_3452_ = v_m_3446_;
v_isShared_3453_ = v_isSharedCheck_3503_;
goto v_resetjp_3451_;
}
else
{
lean_inc(v_buckets_3450_);
lean_inc(v_size_3449_);
lean_dec(v_m_3446_);
v___x_3452_ = lean_box(0);
v_isShared_3453_ = v_isSharedCheck_3503_;
goto v_resetjp_3451_;
}
v_resetjp_3451_:
{
lean_object* v_fst_3454_; lean_object* v_snd_3455_; lean_object* v___x_3456_; uint64_t v___x_3457_; uint64_t v___y_3459_; 
v_fst_3454_ = lean_ctor_get(v_a_3447_, 0);
v_snd_3455_ = lean_ctor_get(v_a_3447_, 1);
v___x_3456_ = lean_array_get_size(v_buckets_3450_);
v___x_3457_ = lean_uint64_of_nat(v_fst_3454_);
if (!lean_is_scalar(v_snd_3455_))
{
lean_object* v_val_3499_; uint64_t v___x_3500_; uint64_t v___x_3501_; uint64_t v___x_3502_; 
v_val_3499_ = lean_ctor_get(v_snd_3455_, 0);
v___x_3500_ = lean_uint64_of_nat(v_val_3499_);
v___x_3501_ = 13ULL;
v___x_3502_ = lean_uint64_mix_hash(v___x_3500_, v___x_3501_);
v___y_3459_ = v___x_3502_;
goto v___jp_3458_;
}
else
{
uint64_t v___x_3498_; 
v___x_3498_ = 11ULL;
v___y_3459_ = v___x_3498_;
goto v___jp_3458_;
}
v___jp_3458_:
{
uint64_t v___x_3460_; uint64_t v___x_3461_; uint64_t v___x_3462_; uint64_t v_fold_3463_; uint64_t v___x_3464_; uint64_t v___x_3465_; uint64_t v___x_3466_; size_t v___x_3467_; size_t v___x_3468_; size_t v___x_3469_; size_t v___x_3470_; size_t v___x_3471_; lean_object* v_bkt_3472_; uint8_t v___x_3473_; 
v___x_3460_ = lean_uint64_mix_hash(v___x_3457_, v___y_3459_);
v___x_3461_ = 32ULL;
v___x_3462_ = lean_uint64_shift_right(v___x_3460_, v___x_3461_);
v_fold_3463_ = lean_uint64_xor(v___x_3460_, v___x_3462_);
v___x_3464_ = 16ULL;
v___x_3465_ = lean_uint64_shift_right(v_fold_3463_, v___x_3464_);
v___x_3466_ = lean_uint64_xor(v_fold_3463_, v___x_3465_);
v___x_3467_ = lean_uint64_to_usize(v___x_3466_);
v___x_3468_ = lean_usize_of_nat(v___x_3456_);
v___x_3469_ = ((size_t)1ULL);
v___x_3470_ = lean_usize_sub(v___x_3468_, v___x_3469_);
v___x_3471_ = lean_usize_land(v___x_3467_, v___x_3470_);
v_bkt_3472_ = lean_array_uget_borrowed(v_buckets_3450_, v___x_3471_);
v___x_3473_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3___redArg(v_a_3447_, v_bkt_3472_);
if (v___x_3473_ == 0)
{
lean_object* v___x_3474_; lean_object* v_size_x27_3475_; lean_object* v___x_3476_; lean_object* v_buckets_x27_3477_; lean_object* v___x_3478_; lean_object* v___x_3479_; lean_object* v___x_3480_; lean_object* v___x_3481_; lean_object* v___x_3482_; uint8_t v___x_3483_; 
v___x_3474_ = lean_unsigned_to_nat(1u);
v_size_x27_3475_ = lean_nat_add(v_size_3449_, v___x_3474_);
lean_dec(v_size_3449_);
lean_inc(v_bkt_3472_);
v___x_3476_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3476_, 0, v_a_3447_);
lean_ctor_set(v___x_3476_, 1, v_b_3448_);
lean_ctor_set(v___x_3476_, 2, v_bkt_3472_);
v_buckets_x27_3477_ = lean_array_uset(v_buckets_3450_, v___x_3471_, v___x_3476_);
v___x_3478_ = lean_unsigned_to_nat(4u);
v___x_3479_ = lean_nat_mul(v_size_x27_3475_, v___x_3478_);
v___x_3480_ = lean_unsigned_to_nat(3u);
v___x_3481_ = lean_nat_div(v___x_3479_, v___x_3480_);
lean_dec(v___x_3479_);
v___x_3482_ = lean_array_get_size(v_buckets_x27_3477_);
v___x_3483_ = lean_nat_dec_le(v___x_3481_, v___x_3482_);
lean_dec(v___x_3481_);
if (v___x_3483_ == 0)
{
lean_object* v_val_3484_; lean_object* v___x_3486_; 
v_val_3484_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4___redArg(v_buckets_x27_3477_);
if (v_isShared_3453_ == 0)
{
lean_ctor_set(v___x_3452_, 1, v_val_3484_);
lean_ctor_set(v___x_3452_, 0, v_size_x27_3475_);
v___x_3486_ = v___x_3452_;
goto v_reusejp_3485_;
}
else
{
lean_object* v_reuseFailAlloc_3487_; 
v_reuseFailAlloc_3487_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3487_, 0, v_size_x27_3475_);
lean_ctor_set(v_reuseFailAlloc_3487_, 1, v_val_3484_);
v___x_3486_ = v_reuseFailAlloc_3487_;
goto v_reusejp_3485_;
}
v_reusejp_3485_:
{
return v___x_3486_;
}
}
else
{
lean_object* v___x_3489_; 
if (v_isShared_3453_ == 0)
{
lean_ctor_set(v___x_3452_, 1, v_buckets_x27_3477_);
lean_ctor_set(v___x_3452_, 0, v_size_x27_3475_);
v___x_3489_ = v___x_3452_;
goto v_reusejp_3488_;
}
else
{
lean_object* v_reuseFailAlloc_3490_; 
v_reuseFailAlloc_3490_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3490_, 0, v_size_x27_3475_);
lean_ctor_set(v_reuseFailAlloc_3490_, 1, v_buckets_x27_3477_);
v___x_3489_ = v_reuseFailAlloc_3490_;
goto v_reusejp_3488_;
}
v_reusejp_3488_:
{
return v___x_3489_;
}
}
}
else
{
lean_object* v___x_3491_; lean_object* v_buckets_x27_3492_; lean_object* v___x_3493_; lean_object* v___x_3494_; lean_object* v___x_3496_; 
lean_inc(v_bkt_3472_);
v___x_3491_ = lean_box(0);
v_buckets_x27_3492_ = lean_array_uset(v_buckets_3450_, v___x_3471_, v___x_3491_);
v___x_3493_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__5___redArg(v_a_3447_, v_b_3448_, v_bkt_3472_);
v___x_3494_ = lean_array_uset(v_buckets_x27_3492_, v___x_3471_, v___x_3493_);
if (v_isShared_3453_ == 0)
{
lean_ctor_set(v___x_3452_, 1, v___x_3494_);
v___x_3496_ = v___x_3452_;
goto v_reusejp_3495_;
}
else
{
lean_object* v_reuseFailAlloc_3497_; 
v_reuseFailAlloc_3497_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3497_, 0, v_size_3449_);
lean_ctor_set(v_reuseFailAlloc_3497_, 1, v___x_3494_);
v___x_3496_ = v_reuseFailAlloc_3497_;
goto v_reusejp_3495_;
}
v_reusejp_3495_:
{
return v___x_3496_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14___redArg(lean_object* v_a_3504_, lean_object* v_x_3505_){
_start:
{
if (!lean_is_scalar(v_x_3505_))
{
lean_object* v_key_3507_; lean_object* v_value_3508_; lean_object* v_tail_3509_; uint8_t v___x_3510_; 
v_key_3507_ = lean_ctor_get(v_x_3505_, 0);
v_value_3508_ = lean_ctor_get(v_x_3505_, 1);
v_tail_3509_ = lean_ctor_get(v_x_3505_, 2);
v___x_3510_ = lean_string_dec_eq(v_key_3507_, v_a_3504_);
if (v___x_3510_ == 0)
{
v_x_3505_ = v_tail_3509_;
goto _start;
}
else
{
lean_object* v___x_3512_; 
lean_inc(v_value_3508_);
v___x_3512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3512_, 0, v_value_3508_);
return v___x_3512_;
}
}
else
{
lean_object* v___x_3506_; 
v___x_3506_ = lean_box(0);
return v___x_3506_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14___redArg___boxed(lean_object* v_a_3513_, lean_object* v_x_3514_){
_start:
{
lean_object* v_res_3515_; 
v_res_3515_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14___redArg(v_a_3513_, v_x_3514_);
lean_dec(v_x_3514_);
lean_dec_ref(v_a_3513_);
return v_res_3515_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6___redArg(lean_object* v_m_3516_, lean_object* v_a_3517_){
_start:
{
lean_object* v_buckets_3518_; lean_object* v___x_3519_; uint64_t v___x_3520_; uint64_t v___x_3521_; uint64_t v___x_3522_; uint64_t v_fold_3523_; uint64_t v___x_3524_; uint64_t v___x_3525_; uint64_t v___x_3526_; size_t v___x_3527_; size_t v___x_3528_; size_t v___x_3529_; size_t v___x_3530_; size_t v___x_3531_; lean_object* v___x_3532_; lean_object* v___x_3533_; 
v_buckets_3518_ = lean_ctor_get(v_m_3516_, 1);
v___x_3519_ = lean_array_get_size(v_buckets_3518_);
v___x_3520_ = lean_string_hash(v_a_3517_);
v___x_3521_ = 32ULL;
v___x_3522_ = lean_uint64_shift_right(v___x_3520_, v___x_3521_);
v_fold_3523_ = lean_uint64_xor(v___x_3520_, v___x_3522_);
v___x_3524_ = 16ULL;
v___x_3525_ = lean_uint64_shift_right(v_fold_3523_, v___x_3524_);
v___x_3526_ = lean_uint64_xor(v_fold_3523_, v___x_3525_);
v___x_3527_ = lean_uint64_to_usize(v___x_3526_);
v___x_3528_ = lean_usize_of_nat(v___x_3519_);
v___x_3529_ = ((size_t)1ULL);
v___x_3530_ = lean_usize_sub(v___x_3528_, v___x_3529_);
v___x_3531_ = lean_usize_land(v___x_3527_, v___x_3530_);
v___x_3532_ = lean_array_uget_borrowed(v_buckets_3518_, v___x_3531_);
v___x_3533_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14___redArg(v_a_3517_, v___x_3532_);
return v___x_3533_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6___redArg___boxed(lean_object* v_m_3534_, lean_object* v_a_3535_){
_start:
{
lean_object* v_res_3536_; 
v_res_3536_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6___redArg(v_m_3534_, v_a_3535_);
lean_dec_ref(v_a_3535_);
lean_dec_ref(v_m_3534_);
return v_res_3536_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1___redArg(lean_object* v_a_3537_, lean_object* v_x_3538_){
_start:
{
if (!lean_is_scalar(v_x_3538_))
{
lean_object* v_key_3540_; lean_object* v_value_3541_; lean_object* v_tail_3542_; lean_object* v_fst_3543_; lean_object* v_snd_3544_; lean_object* v_fst_3545_; lean_object* v_snd_3546_; uint8_t v___x_3547_; 
v_key_3540_ = lean_ctor_get(v_x_3538_, 0);
v_value_3541_ = lean_ctor_get(v_x_3538_, 1);
v_tail_3542_ = lean_ctor_get(v_x_3538_, 2);
v_fst_3543_ = lean_ctor_get(v_key_3540_, 0);
v_snd_3544_ = lean_ctor_get(v_key_3540_, 1);
v_fst_3545_ = lean_ctor_get(v_a_3537_, 0);
v_snd_3546_ = lean_ctor_get(v_a_3537_, 1);
v___x_3547_ = lean_nat_dec_eq(v_fst_3543_, v_fst_3545_);
if (v___x_3547_ == 0)
{
v_x_3538_ = v_tail_3542_;
goto _start;
}
else
{
uint8_t v___x_3549_; 
v___x_3549_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1_spec__2(v_snd_3544_, v_snd_3546_);
if (v___x_3549_ == 0)
{
v_x_3538_ = v_tail_3542_;
goto _start;
}
else
{
lean_object* v___x_3551_; 
lean_inc(v_value_3541_);
v___x_3551_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3551_, 0, v_value_3541_);
return v___x_3551_;
}
}
}
else
{
lean_object* v___x_3539_; 
v___x_3539_ = lean_box(0);
return v___x_3539_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1___redArg___boxed(lean_object* v_a_3552_, lean_object* v_x_3553_){
_start:
{
lean_object* v_res_3554_; 
v_res_3554_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1___redArg(v_a_3552_, v_x_3553_);
lean_dec(v_x_3553_);
lean_dec_ref(v_a_3552_);
return v_res_3554_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1___redArg(lean_object* v_m_3555_, lean_object* v_a_3556_){
_start:
{
lean_object* v_buckets_3557_; lean_object* v_fst_3558_; lean_object* v_snd_3559_; lean_object* v___x_3560_; uint64_t v___x_3561_; uint64_t v___y_3563_; 
v_buckets_3557_ = lean_ctor_get(v_m_3555_, 1);
v_fst_3558_ = lean_ctor_get(v_a_3556_, 0);
v_snd_3559_ = lean_ctor_get(v_a_3556_, 1);
v___x_3560_ = lean_array_get_size(v_buckets_3557_);
v___x_3561_ = lean_uint64_of_nat(v_fst_3558_);
if (!lean_is_scalar(v_snd_3559_))
{
lean_object* v_val_3579_; uint64_t v___x_3580_; uint64_t v___x_3581_; uint64_t v___x_3582_; 
v_val_3579_ = lean_ctor_get(v_snd_3559_, 0);
v___x_3580_ = lean_uint64_of_nat(v_val_3579_);
v___x_3581_ = 13ULL;
v___x_3582_ = lean_uint64_mix_hash(v___x_3580_, v___x_3581_);
v___y_3563_ = v___x_3582_;
goto v___jp_3562_;
}
else
{
uint64_t v___x_3578_; 
v___x_3578_ = 11ULL;
v___y_3563_ = v___x_3578_;
goto v___jp_3562_;
}
v___jp_3562_:
{
uint64_t v___x_3564_; uint64_t v___x_3565_; uint64_t v___x_3566_; uint64_t v_fold_3567_; uint64_t v___x_3568_; uint64_t v___x_3569_; uint64_t v___x_3570_; size_t v___x_3571_; size_t v___x_3572_; size_t v___x_3573_; size_t v___x_3574_; size_t v___x_3575_; lean_object* v___x_3576_; lean_object* v___x_3577_; 
v___x_3564_ = lean_uint64_mix_hash(v___x_3561_, v___y_3563_);
v___x_3565_ = 32ULL;
v___x_3566_ = lean_uint64_shift_right(v___x_3564_, v___x_3565_);
v_fold_3567_ = lean_uint64_xor(v___x_3564_, v___x_3566_);
v___x_3568_ = 16ULL;
v___x_3569_ = lean_uint64_shift_right(v_fold_3567_, v___x_3568_);
v___x_3570_ = lean_uint64_xor(v_fold_3567_, v___x_3569_);
v___x_3571_ = lean_uint64_to_usize(v___x_3570_);
v___x_3572_ = lean_usize_of_nat(v___x_3560_);
v___x_3573_ = ((size_t)1ULL);
v___x_3574_ = lean_usize_sub(v___x_3572_, v___x_3573_);
v___x_3575_ = lean_usize_land(v___x_3571_, v___x_3574_);
v___x_3576_ = lean_array_uget_borrowed(v_buckets_3557_, v___x_3575_);
v___x_3577_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1___redArg(v_a_3556_, v___x_3576_);
return v___x_3577_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1___redArg___boxed(lean_object* v_m_3583_, lean_object* v_a_3584_){
_start:
{
lean_object* v_res_3585_; 
v_res_3585_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1___redArg(v_m_3583_, v_a_3584_);
lean_dec_ref(v_a_3584_);
lean_dec_ref(v_m_3583_);
return v_res_3585_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16___redArg(lean_object* v_a_3586_, lean_object* v_x_3587_){
_start:
{
if (!lean_is_scalar(v_x_3587_))
{
lean_object* v_key_3589_; lean_object* v_tail_3590_; uint8_t v___x_3591_; 
v_key_3589_ = lean_ctor_get(v_x_3587_, 0);
v_tail_3590_ = lean_ctor_get(v_x_3587_, 2);
v___x_3591_ = lean_string_dec_eq(v_key_3589_, v_a_3586_);
if (v___x_3591_ == 0)
{
v_x_3587_ = v_tail_3590_;
goto _start;
}
else
{
return v___x_3591_;
}
}
else
{
uint8_t v___x_3588_; 
v___x_3588_ = 0;
return v___x_3588_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16___redArg___boxed(lean_object* v_a_3593_, lean_object* v_x_3594_){
_start:
{
uint8_t v_res_3595_; lean_object* v_r_3596_; 
v_res_3595_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16___redArg(v_a_3593_, v_x_3594_);
lean_dec(v_x_3594_);
lean_dec_ref(v_a_3593_);
v_r_3596_ = lean_box(v_res_3595_);
return v_r_3596_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__18___redArg(lean_object* v_a_3597_, lean_object* v_b_3598_, lean_object* v_x_3599_){
_start:
{
if (!lean_is_scalar(v_x_3599_))
{
lean_object* v_key_3600_; lean_object* v_value_3601_; lean_object* v_tail_3602_; lean_object* v___x_3604_; uint8_t v_isShared_3605_; uint8_t v_isSharedCheck_3614_; 
v_key_3600_ = lean_ctor_get(v_x_3599_, 0);
v_value_3601_ = lean_ctor_get(v_x_3599_, 1);
v_tail_3602_ = lean_ctor_get(v_x_3599_, 2);
v_isSharedCheck_3614_ = !lean_is_exclusive(v_x_3599_);
if (v_isSharedCheck_3614_ == 0)
{
v___x_3604_ = v_x_3599_;
v_isShared_3605_ = v_isSharedCheck_3614_;
goto v_resetjp_3603_;
}
else
{
lean_inc(v_tail_3602_);
lean_inc(v_value_3601_);
lean_inc(v_key_3600_);
lean_dec(v_x_3599_);
v___x_3604_ = lean_box(0);
v_isShared_3605_ = v_isSharedCheck_3614_;
goto v_resetjp_3603_;
}
v_resetjp_3603_:
{
uint8_t v___x_3606_; 
v___x_3606_ = lean_string_dec_eq(v_key_3600_, v_a_3597_);
if (v___x_3606_ == 0)
{
lean_object* v___x_3607_; lean_object* v___x_3609_; 
v___x_3607_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__18___redArg(v_a_3597_, v_b_3598_, v_tail_3602_);
if (v_isShared_3605_ == 0)
{
lean_ctor_set(v___x_3604_, 2, v___x_3607_);
v___x_3609_ = v___x_3604_;
goto v_reusejp_3608_;
}
else
{
lean_object* v_reuseFailAlloc_3610_; 
v_reuseFailAlloc_3610_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3610_, 0, v_key_3600_);
lean_ctor_set(v_reuseFailAlloc_3610_, 1, v_value_3601_);
lean_ctor_set(v_reuseFailAlloc_3610_, 2, v___x_3607_);
v___x_3609_ = v_reuseFailAlloc_3610_;
goto v_reusejp_3608_;
}
v_reusejp_3608_:
{
return v___x_3609_;
}
}
else
{
lean_object* v___x_3612_; 
lean_dec(v_value_3601_);
lean_dec(v_key_3600_);
if (v_isShared_3605_ == 0)
{
lean_ctor_set(v___x_3604_, 1, v_b_3598_);
lean_ctor_set(v___x_3604_, 0, v_a_3597_);
v___x_3612_ = v___x_3604_;
goto v_reusejp_3611_;
}
else
{
lean_object* v_reuseFailAlloc_3613_; 
v_reuseFailAlloc_3613_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3613_, 0, v_a_3597_);
lean_ctor_set(v_reuseFailAlloc_3613_, 1, v_b_3598_);
lean_ctor_set(v_reuseFailAlloc_3613_, 2, v_tail_3602_);
v___x_3612_ = v_reuseFailAlloc_3613_;
goto v_reusejp_3611_;
}
v_reusejp_3611_:
{
return v___x_3612_;
}
}
}
}
else
{
lean_dec(v_b_3598_);
lean_dec_ref(v_a_3597_);
return v_x_3599_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21_spec__24___redArg(lean_object* v_x_3615_, lean_object* v_x_3616_){
_start:
{
if (!lean_is_scalar(v_x_3616_))
{
lean_object* v_key_3617_; lean_object* v_value_3618_; lean_object* v_tail_3619_; lean_object* v___x_3621_; uint8_t v_isShared_3622_; uint8_t v_isSharedCheck_3642_; 
v_key_3617_ = lean_ctor_get(v_x_3616_, 0);
v_value_3618_ = lean_ctor_get(v_x_3616_, 1);
v_tail_3619_ = lean_ctor_get(v_x_3616_, 2);
v_isSharedCheck_3642_ = !lean_is_exclusive(v_x_3616_);
if (v_isSharedCheck_3642_ == 0)
{
v___x_3621_ = v_x_3616_;
v_isShared_3622_ = v_isSharedCheck_3642_;
goto v_resetjp_3620_;
}
else
{
lean_inc(v_tail_3619_);
lean_inc(v_value_3618_);
lean_inc(v_key_3617_);
lean_dec(v_x_3616_);
v___x_3621_ = lean_box(0);
v_isShared_3622_ = v_isSharedCheck_3642_;
goto v_resetjp_3620_;
}
v_resetjp_3620_:
{
lean_object* v___x_3623_; uint64_t v___x_3624_; uint64_t v___x_3625_; uint64_t v___x_3626_; uint64_t v_fold_3627_; uint64_t v___x_3628_; uint64_t v___x_3629_; uint64_t v___x_3630_; size_t v___x_3631_; size_t v___x_3632_; size_t v___x_3633_; size_t v___x_3634_; size_t v___x_3635_; lean_object* v___x_3636_; lean_object* v___x_3638_; 
v___x_3623_ = lean_array_get_size(v_x_3615_);
v___x_3624_ = lean_string_hash(v_key_3617_);
v___x_3625_ = 32ULL;
v___x_3626_ = lean_uint64_shift_right(v___x_3624_, v___x_3625_);
v_fold_3627_ = lean_uint64_xor(v___x_3624_, v___x_3626_);
v___x_3628_ = 16ULL;
v___x_3629_ = lean_uint64_shift_right(v_fold_3627_, v___x_3628_);
v___x_3630_ = lean_uint64_xor(v_fold_3627_, v___x_3629_);
v___x_3631_ = lean_uint64_to_usize(v___x_3630_);
v___x_3632_ = lean_usize_of_nat(v___x_3623_);
v___x_3633_ = ((size_t)1ULL);
v___x_3634_ = lean_usize_sub(v___x_3632_, v___x_3633_);
v___x_3635_ = lean_usize_land(v___x_3631_, v___x_3634_);
v___x_3636_ = lean_array_uget_borrowed(v_x_3615_, v___x_3635_);
lean_inc(v___x_3636_);
if (v_isShared_3622_ == 0)
{
lean_ctor_set(v___x_3621_, 2, v___x_3636_);
v___x_3638_ = v___x_3621_;
goto v_reusejp_3637_;
}
else
{
lean_object* v_reuseFailAlloc_3641_; 
v_reuseFailAlloc_3641_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3641_, 0, v_key_3617_);
lean_ctor_set(v_reuseFailAlloc_3641_, 1, v_value_3618_);
lean_ctor_set(v_reuseFailAlloc_3641_, 2, v___x_3636_);
v___x_3638_ = v_reuseFailAlloc_3641_;
goto v_reusejp_3637_;
}
v_reusejp_3637_:
{
lean_object* v___x_3639_; 
v___x_3639_ = lean_array_uset(v_x_3615_, v___x_3635_, v___x_3638_);
v_x_3615_ = v___x_3639_;
v_x_3616_ = v_tail_3619_;
goto _start;
}
}
}
else
{
return v_x_3615_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21___redArg(lean_object* v_i_3643_, lean_object* v_source_3644_, lean_object* v_target_3645_){
_start:
{
lean_object* v___x_3646_; uint8_t v___x_3647_; 
v___x_3646_ = lean_array_get_size(v_source_3644_);
v___x_3647_ = lean_nat_dec_lt(v_i_3643_, v___x_3646_);
if (v___x_3647_ == 0)
{
lean_dec_ref(v_source_3644_);
lean_dec(v_i_3643_);
return v_target_3645_;
}
else
{
lean_object* v_xs_3648_; lean_object* v_es_3649_; lean_object* v___x_3650_; lean_object* v_source_3651_; lean_object* v_target_3652_; lean_object* v___x_3653_; lean_object* v___x_3654_; 
v_xs_3648_ = lean_ensure_exclusive_array(v_source_3644_);
v_es_3649_ = lean_array_fget_borrowed(v_xs_3648_, v_i_3643_);
v___x_3650_ = lean_box(0);
v_source_3651_ = lean_array_fset_exclusive_no_dec(v_xs_3648_, v_i_3643_, v___x_3650_);
v_target_3652_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21_spec__24___redArg(v_target_3645_, v_es_3649_);
v___x_3653_ = lean_unsigned_to_nat(1u);
v___x_3654_ = lean_nat_add(v_i_3643_, v___x_3653_);
lean_dec(v_i_3643_);
v_i_3643_ = v___x_3654_;
v_source_3644_ = v_source_3651_;
v_target_3645_ = v_target_3652_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17___redArg(lean_object* v_data_3656_){
_start:
{
lean_object* v___x_3657_; lean_object* v___x_3658_; lean_object* v_nbuckets_3659_; lean_object* v___x_3660_; lean_object* v___x_3661_; lean_object* v___x_3662_; lean_object* v___x_3663_; lean_object* v___x_3664_; 
v___x_3657_ = lean_array_get_size(v_data_3656_);
v___x_3658_ = lean_unsigned_to_nat(2u);
v_nbuckets_3659_ = lean_nat_mul(v___x_3657_, v___x_3658_);
v___x_3660_ = lean_unsigned_to_nat(0u);
v___x_3661_ = lean_box(0);
v___x_3662_ = lean_mk_array(v_nbuckets_3659_, v___x_3661_);
v___x_3663_ = lean_array_propagate_mark(v_data_3656_, v___x_3662_);
v___x_3664_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21___redArg(v___x_3660_, v_data_3656_, v___x_3663_);
return v___x_3664_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7___redArg(lean_object* v_m_3665_, lean_object* v_a_3666_, lean_object* v_b_3667_){
_start:
{
lean_object* v_size_3668_; lean_object* v_buckets_3669_; lean_object* v___x_3671_; uint8_t v_isShared_3672_; uint8_t v_isSharedCheck_3712_; 
v_size_3668_ = lean_ctor_get(v_m_3665_, 0);
v_buckets_3669_ = lean_ctor_get(v_m_3665_, 1);
v_isSharedCheck_3712_ = !lean_is_exclusive(v_m_3665_);
if (v_isSharedCheck_3712_ == 0)
{
v___x_3671_ = v_m_3665_;
v_isShared_3672_ = v_isSharedCheck_3712_;
goto v_resetjp_3670_;
}
else
{
lean_inc(v_buckets_3669_);
lean_inc(v_size_3668_);
lean_dec(v_m_3665_);
v___x_3671_ = lean_box(0);
v_isShared_3672_ = v_isSharedCheck_3712_;
goto v_resetjp_3670_;
}
v_resetjp_3670_:
{
lean_object* v___x_3673_; uint64_t v___x_3674_; uint64_t v___x_3675_; uint64_t v___x_3676_; uint64_t v_fold_3677_; uint64_t v___x_3678_; uint64_t v___x_3679_; uint64_t v___x_3680_; size_t v___x_3681_; size_t v___x_3682_; size_t v___x_3683_; size_t v___x_3684_; size_t v___x_3685_; lean_object* v_bkt_3686_; uint8_t v___x_3687_; 
v___x_3673_ = lean_array_get_size(v_buckets_3669_);
v___x_3674_ = lean_string_hash(v_a_3666_);
v___x_3675_ = 32ULL;
v___x_3676_ = lean_uint64_shift_right(v___x_3674_, v___x_3675_);
v_fold_3677_ = lean_uint64_xor(v___x_3674_, v___x_3676_);
v___x_3678_ = 16ULL;
v___x_3679_ = lean_uint64_shift_right(v_fold_3677_, v___x_3678_);
v___x_3680_ = lean_uint64_xor(v_fold_3677_, v___x_3679_);
v___x_3681_ = lean_uint64_to_usize(v___x_3680_);
v___x_3682_ = lean_usize_of_nat(v___x_3673_);
v___x_3683_ = ((size_t)1ULL);
v___x_3684_ = lean_usize_sub(v___x_3682_, v___x_3683_);
v___x_3685_ = lean_usize_land(v___x_3681_, v___x_3684_);
v_bkt_3686_ = lean_array_uget_borrowed(v_buckets_3669_, v___x_3685_);
v___x_3687_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16___redArg(v_a_3666_, v_bkt_3686_);
if (v___x_3687_ == 0)
{
lean_object* v___x_3688_; lean_object* v_size_x27_3689_; lean_object* v___x_3690_; lean_object* v_buckets_x27_3691_; lean_object* v___x_3692_; lean_object* v___x_3693_; lean_object* v___x_3694_; lean_object* v___x_3695_; lean_object* v___x_3696_; uint8_t v___x_3697_; 
v___x_3688_ = lean_unsigned_to_nat(1u);
v_size_x27_3689_ = lean_nat_add(v_size_3668_, v___x_3688_);
lean_dec(v_size_3668_);
lean_inc(v_bkt_3686_);
v___x_3690_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3690_, 0, v_a_3666_);
lean_ctor_set(v___x_3690_, 1, v_b_3667_);
lean_ctor_set(v___x_3690_, 2, v_bkt_3686_);
v_buckets_x27_3691_ = lean_array_uset(v_buckets_3669_, v___x_3685_, v___x_3690_);
v___x_3692_ = lean_unsigned_to_nat(4u);
v___x_3693_ = lean_nat_mul(v_size_x27_3689_, v___x_3692_);
v___x_3694_ = lean_unsigned_to_nat(3u);
v___x_3695_ = lean_nat_div(v___x_3693_, v___x_3694_);
lean_dec(v___x_3693_);
v___x_3696_ = lean_array_get_size(v_buckets_x27_3691_);
v___x_3697_ = lean_nat_dec_le(v___x_3695_, v___x_3696_);
lean_dec(v___x_3695_);
if (v___x_3697_ == 0)
{
lean_object* v_val_3698_; lean_object* v___x_3700_; 
v_val_3698_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17___redArg(v_buckets_x27_3691_);
if (v_isShared_3672_ == 0)
{
lean_ctor_set(v___x_3671_, 1, v_val_3698_);
lean_ctor_set(v___x_3671_, 0, v_size_x27_3689_);
v___x_3700_ = v___x_3671_;
goto v_reusejp_3699_;
}
else
{
lean_object* v_reuseFailAlloc_3701_; 
v_reuseFailAlloc_3701_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3701_, 0, v_size_x27_3689_);
lean_ctor_set(v_reuseFailAlloc_3701_, 1, v_val_3698_);
v___x_3700_ = v_reuseFailAlloc_3701_;
goto v_reusejp_3699_;
}
v_reusejp_3699_:
{
return v___x_3700_;
}
}
else
{
lean_object* v___x_3703_; 
if (v_isShared_3672_ == 0)
{
lean_ctor_set(v___x_3671_, 1, v_buckets_x27_3691_);
lean_ctor_set(v___x_3671_, 0, v_size_x27_3689_);
v___x_3703_ = v___x_3671_;
goto v_reusejp_3702_;
}
else
{
lean_object* v_reuseFailAlloc_3704_; 
v_reuseFailAlloc_3704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3704_, 0, v_size_x27_3689_);
lean_ctor_set(v_reuseFailAlloc_3704_, 1, v_buckets_x27_3691_);
v___x_3703_ = v_reuseFailAlloc_3704_;
goto v_reusejp_3702_;
}
v_reusejp_3702_:
{
return v___x_3703_;
}
}
}
else
{
lean_object* v___x_3705_; lean_object* v_buckets_x27_3706_; lean_object* v___x_3707_; lean_object* v___x_3708_; lean_object* v___x_3710_; 
lean_inc(v_bkt_3686_);
v___x_3705_ = lean_box(0);
v_buckets_x27_3706_ = lean_array_uset(v_buckets_3669_, v___x_3685_, v___x_3705_);
v___x_3707_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__18___redArg(v_a_3666_, v_b_3667_, v_bkt_3686_);
v___x_3708_ = lean_array_uset(v_buckets_x27_3706_, v___x_3685_, v___x_3707_);
if (v_isShared_3672_ == 0)
{
lean_ctor_set(v___x_3671_, 1, v___x_3708_);
v___x_3710_ = v___x_3671_;
goto v_reusejp_3709_;
}
else
{
lean_object* v_reuseFailAlloc_3711_; 
v_reuseFailAlloc_3711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3711_, 0, v_size_3668_);
lean_ctor_set(v_reuseFailAlloc_3711_, 1, v___x_3708_);
v___x_3710_ = v_reuseFailAlloc_3711_;
goto v_reusejp_3709_;
}
v_reusejp_3709_:
{
return v___x_3710_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13_spec__18___redArg(lean_object* v_x_3713_, lean_object* v_x_3714_){
_start:
{
if (!lean_is_scalar(v_x_3714_))
{
lean_object* v_key_3715_; lean_object* v_value_3716_; lean_object* v_tail_3717_; lean_object* v___x_3719_; uint8_t v_isShared_3720_; uint8_t v_isSharedCheck_3740_; 
v_key_3715_ = lean_ctor_get(v_x_3714_, 0);
v_value_3716_ = lean_ctor_get(v_x_3714_, 1);
v_tail_3717_ = lean_ctor_get(v_x_3714_, 2);
v_isSharedCheck_3740_ = !lean_is_exclusive(v_x_3714_);
if (v_isSharedCheck_3740_ == 0)
{
v___x_3719_ = v_x_3714_;
v_isShared_3720_ = v_isSharedCheck_3740_;
goto v_resetjp_3718_;
}
else
{
lean_inc(v_tail_3717_);
lean_inc(v_value_3716_);
lean_inc(v_key_3715_);
lean_dec(v_x_3714_);
v___x_3719_ = lean_box(0);
v_isShared_3720_ = v_isSharedCheck_3740_;
goto v_resetjp_3718_;
}
v_resetjp_3718_:
{
lean_object* v___x_3721_; uint64_t v___x_3722_; uint64_t v___x_3723_; uint64_t v___x_3724_; uint64_t v_fold_3725_; uint64_t v___x_3726_; uint64_t v___x_3727_; uint64_t v___x_3728_; size_t v___x_3729_; size_t v___x_3730_; size_t v___x_3731_; size_t v___x_3732_; size_t v___x_3733_; lean_object* v___x_3734_; lean_object* v___x_3736_; 
v___x_3721_ = lean_array_get_size(v_x_3713_);
v___x_3722_ = lean_uint64_of_nat(v_key_3715_);
v___x_3723_ = 32ULL;
v___x_3724_ = lean_uint64_shift_right(v___x_3722_, v___x_3723_);
v_fold_3725_ = lean_uint64_xor(v___x_3722_, v___x_3724_);
v___x_3726_ = 16ULL;
v___x_3727_ = lean_uint64_shift_right(v_fold_3725_, v___x_3726_);
v___x_3728_ = lean_uint64_xor(v_fold_3725_, v___x_3727_);
v___x_3729_ = lean_uint64_to_usize(v___x_3728_);
v___x_3730_ = lean_usize_of_nat(v___x_3721_);
v___x_3731_ = ((size_t)1ULL);
v___x_3732_ = lean_usize_sub(v___x_3730_, v___x_3731_);
v___x_3733_ = lean_usize_land(v___x_3729_, v___x_3732_);
v___x_3734_ = lean_array_uget_borrowed(v_x_3713_, v___x_3733_);
lean_inc(v___x_3734_);
if (v_isShared_3720_ == 0)
{
lean_ctor_set(v___x_3719_, 2, v___x_3734_);
v___x_3736_ = v___x_3719_;
goto v_reusejp_3735_;
}
else
{
lean_object* v_reuseFailAlloc_3739_; 
v_reuseFailAlloc_3739_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3739_, 0, v_key_3715_);
lean_ctor_set(v_reuseFailAlloc_3739_, 1, v_value_3716_);
lean_ctor_set(v_reuseFailAlloc_3739_, 2, v___x_3734_);
v___x_3736_ = v_reuseFailAlloc_3739_;
goto v_reusejp_3735_;
}
v_reusejp_3735_:
{
lean_object* v___x_3737_; 
v___x_3737_ = lean_array_uset(v_x_3713_, v___x_3733_, v___x_3736_);
v_x_3713_ = v___x_3737_;
v_x_3714_ = v_tail_3717_;
goto _start;
}
}
}
else
{
return v_x_3713_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13___redArg(lean_object* v_i_3741_, lean_object* v_source_3742_, lean_object* v_target_3743_){
_start:
{
lean_object* v___x_3744_; uint8_t v___x_3745_; 
v___x_3744_ = lean_array_get_size(v_source_3742_);
v___x_3745_ = lean_nat_dec_lt(v_i_3741_, v___x_3744_);
if (v___x_3745_ == 0)
{
lean_dec_ref(v_source_3742_);
lean_dec(v_i_3741_);
return v_target_3743_;
}
else
{
lean_object* v_xs_3746_; lean_object* v_es_3747_; lean_object* v___x_3748_; lean_object* v_source_3749_; lean_object* v_target_3750_; lean_object* v___x_3751_; lean_object* v___x_3752_; 
v_xs_3746_ = lean_ensure_exclusive_array(v_source_3742_);
v_es_3747_ = lean_array_fget_borrowed(v_xs_3746_, v_i_3741_);
v___x_3748_ = lean_box(0);
v_source_3749_ = lean_array_fset_exclusive_no_dec(v_xs_3746_, v_i_3741_, v___x_3748_);
v_target_3750_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13_spec__18___redArg(v_target_3743_, v_es_3747_);
v___x_3751_ = lean_unsigned_to_nat(1u);
v___x_3752_ = lean_nat_add(v_i_3741_, v___x_3751_);
lean_dec(v_i_3741_);
v_i_3741_ = v___x_3752_;
v_source_3742_ = v_source_3749_;
v_target_3743_ = v_target_3750_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10___redArg(lean_object* v_data_3754_){
_start:
{
lean_object* v___x_3755_; lean_object* v___x_3756_; lean_object* v_nbuckets_3757_; lean_object* v___x_3758_; lean_object* v___x_3759_; lean_object* v___x_3760_; lean_object* v___x_3761_; lean_object* v___x_3762_; 
v___x_3755_ = lean_array_get_size(v_data_3754_);
v___x_3756_ = lean_unsigned_to_nat(2u);
v_nbuckets_3757_ = lean_nat_mul(v___x_3755_, v___x_3756_);
v___x_3758_ = lean_unsigned_to_nat(0u);
v___x_3759_ = lean_box(0);
v___x_3760_ = lean_mk_array(v_nbuckets_3757_, v___x_3759_);
v___x_3761_ = lean_array_propagate_mark(v_data_3754_, v___x_3760_);
v___x_3762_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13___redArg(v___x_3758_, v_data_3754_, v___x_3761_);
return v___x_3762_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9___redArg(lean_object* v_a_3763_, lean_object* v_x_3764_){
_start:
{
if (!lean_is_scalar(v_x_3764_))
{
lean_object* v_key_3766_; lean_object* v_tail_3767_; uint8_t v___x_3768_; 
v_key_3766_ = lean_ctor_get(v_x_3764_, 0);
v_tail_3767_ = lean_ctor_get(v_x_3764_, 2);
v___x_3768_ = lean_nat_dec_eq(v_key_3766_, v_a_3763_);
if (v___x_3768_ == 0)
{
v_x_3764_ = v_tail_3767_;
goto _start;
}
else
{
return v___x_3768_;
}
}
else
{
uint8_t v___x_3765_; 
v___x_3765_ = 0;
return v___x_3765_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9___redArg___boxed(lean_object* v_a_3770_, lean_object* v_x_3771_){
_start:
{
uint8_t v_res_3772_; lean_object* v_r_3773_; 
v_res_3772_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9___redArg(v_a_3770_, v_x_3771_);
lean_dec(v_x_3771_);
lean_dec(v_a_3770_);
v_r_3773_ = lean_box(v_res_3772_);
return v_r_3773_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__11___redArg(lean_object* v_a_3774_, lean_object* v_b_3775_, lean_object* v_x_3776_){
_start:
{
if (!lean_is_scalar(v_x_3776_))
{
lean_object* v_key_3777_; lean_object* v_value_3778_; lean_object* v_tail_3779_; lean_object* v___x_3781_; uint8_t v_isShared_3782_; uint8_t v_isSharedCheck_3791_; 
v_key_3777_ = lean_ctor_get(v_x_3776_, 0);
v_value_3778_ = lean_ctor_get(v_x_3776_, 1);
v_tail_3779_ = lean_ctor_get(v_x_3776_, 2);
v_isSharedCheck_3791_ = !lean_is_exclusive(v_x_3776_);
if (v_isSharedCheck_3791_ == 0)
{
v___x_3781_ = v_x_3776_;
v_isShared_3782_ = v_isSharedCheck_3791_;
goto v_resetjp_3780_;
}
else
{
lean_inc(v_tail_3779_);
lean_inc(v_value_3778_);
lean_inc(v_key_3777_);
lean_dec(v_x_3776_);
v___x_3781_ = lean_box(0);
v_isShared_3782_ = v_isSharedCheck_3791_;
goto v_resetjp_3780_;
}
v_resetjp_3780_:
{
uint8_t v___x_3783_; 
v___x_3783_ = lean_nat_dec_eq(v_key_3777_, v_a_3774_);
if (v___x_3783_ == 0)
{
lean_object* v___x_3784_; lean_object* v___x_3786_; 
v___x_3784_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__11___redArg(v_a_3774_, v_b_3775_, v_tail_3779_);
if (v_isShared_3782_ == 0)
{
lean_ctor_set(v___x_3781_, 2, v___x_3784_);
v___x_3786_ = v___x_3781_;
goto v_reusejp_3785_;
}
else
{
lean_object* v_reuseFailAlloc_3787_; 
v_reuseFailAlloc_3787_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3787_, 0, v_key_3777_);
lean_ctor_set(v_reuseFailAlloc_3787_, 1, v_value_3778_);
lean_ctor_set(v_reuseFailAlloc_3787_, 2, v___x_3784_);
v___x_3786_ = v_reuseFailAlloc_3787_;
goto v_reusejp_3785_;
}
v_reusejp_3785_:
{
return v___x_3786_;
}
}
else
{
lean_object* v___x_3789_; 
lean_dec(v_value_3778_);
lean_dec(v_key_3777_);
if (v_isShared_3782_ == 0)
{
lean_ctor_set(v___x_3781_, 1, v_b_3775_);
lean_ctor_set(v___x_3781_, 0, v_a_3774_);
v___x_3789_ = v___x_3781_;
goto v_reusejp_3788_;
}
else
{
lean_object* v_reuseFailAlloc_3790_; 
v_reuseFailAlloc_3790_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3790_, 0, v_a_3774_);
lean_ctor_set(v_reuseFailAlloc_3790_, 1, v_b_3775_);
lean_ctor_set(v_reuseFailAlloc_3790_, 2, v_tail_3779_);
v___x_3789_ = v_reuseFailAlloc_3790_;
goto v_reusejp_3788_;
}
v_reusejp_3788_:
{
return v___x_3789_;
}
}
}
}
else
{
lean_dec(v_b_3775_);
lean_dec(v_a_3774_);
return v_x_3776_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4___redArg(lean_object* v_m_3792_, lean_object* v_a_3793_, lean_object* v_b_3794_){
_start:
{
lean_object* v_size_3795_; lean_object* v_buckets_3796_; lean_object* v___x_3798_; uint8_t v_isShared_3799_; uint8_t v_isSharedCheck_3839_; 
v_size_3795_ = lean_ctor_get(v_m_3792_, 0);
v_buckets_3796_ = lean_ctor_get(v_m_3792_, 1);
v_isSharedCheck_3839_ = !lean_is_exclusive(v_m_3792_);
if (v_isSharedCheck_3839_ == 0)
{
v___x_3798_ = v_m_3792_;
v_isShared_3799_ = v_isSharedCheck_3839_;
goto v_resetjp_3797_;
}
else
{
lean_inc(v_buckets_3796_);
lean_inc(v_size_3795_);
lean_dec(v_m_3792_);
v___x_3798_ = lean_box(0);
v_isShared_3799_ = v_isSharedCheck_3839_;
goto v_resetjp_3797_;
}
v_resetjp_3797_:
{
lean_object* v___x_3800_; uint64_t v___x_3801_; uint64_t v___x_3802_; uint64_t v___x_3803_; uint64_t v_fold_3804_; uint64_t v___x_3805_; uint64_t v___x_3806_; uint64_t v___x_3807_; size_t v___x_3808_; size_t v___x_3809_; size_t v___x_3810_; size_t v___x_3811_; size_t v___x_3812_; lean_object* v_bkt_3813_; uint8_t v___x_3814_; 
v___x_3800_ = lean_array_get_size(v_buckets_3796_);
v___x_3801_ = lean_uint64_of_nat(v_a_3793_);
v___x_3802_ = 32ULL;
v___x_3803_ = lean_uint64_shift_right(v___x_3801_, v___x_3802_);
v_fold_3804_ = lean_uint64_xor(v___x_3801_, v___x_3803_);
v___x_3805_ = 16ULL;
v___x_3806_ = lean_uint64_shift_right(v_fold_3804_, v___x_3805_);
v___x_3807_ = lean_uint64_xor(v_fold_3804_, v___x_3806_);
v___x_3808_ = lean_uint64_to_usize(v___x_3807_);
v___x_3809_ = lean_usize_of_nat(v___x_3800_);
v___x_3810_ = ((size_t)1ULL);
v___x_3811_ = lean_usize_sub(v___x_3809_, v___x_3810_);
v___x_3812_ = lean_usize_land(v___x_3808_, v___x_3811_);
v_bkt_3813_ = lean_array_uget_borrowed(v_buckets_3796_, v___x_3812_);
v___x_3814_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9___redArg(v_a_3793_, v_bkt_3813_);
if (v___x_3814_ == 0)
{
lean_object* v___x_3815_; lean_object* v_size_x27_3816_; lean_object* v___x_3817_; lean_object* v_buckets_x27_3818_; lean_object* v___x_3819_; lean_object* v___x_3820_; lean_object* v___x_3821_; lean_object* v___x_3822_; lean_object* v___x_3823_; uint8_t v___x_3824_; 
v___x_3815_ = lean_unsigned_to_nat(1u);
v_size_x27_3816_ = lean_nat_add(v_size_3795_, v___x_3815_);
lean_dec(v_size_3795_);
lean_inc(v_bkt_3813_);
v___x_3817_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3817_, 0, v_a_3793_);
lean_ctor_set(v___x_3817_, 1, v_b_3794_);
lean_ctor_set(v___x_3817_, 2, v_bkt_3813_);
v_buckets_x27_3818_ = lean_array_uset(v_buckets_3796_, v___x_3812_, v___x_3817_);
v___x_3819_ = lean_unsigned_to_nat(4u);
v___x_3820_ = lean_nat_mul(v_size_x27_3816_, v___x_3819_);
v___x_3821_ = lean_unsigned_to_nat(3u);
v___x_3822_ = lean_nat_div(v___x_3820_, v___x_3821_);
lean_dec(v___x_3820_);
v___x_3823_ = lean_array_get_size(v_buckets_x27_3818_);
v___x_3824_ = lean_nat_dec_le(v___x_3822_, v___x_3823_);
lean_dec(v___x_3822_);
if (v___x_3824_ == 0)
{
lean_object* v_val_3825_; lean_object* v___x_3827_; 
v_val_3825_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10___redArg(v_buckets_x27_3818_);
if (v_isShared_3799_ == 0)
{
lean_ctor_set(v___x_3798_, 1, v_val_3825_);
lean_ctor_set(v___x_3798_, 0, v_size_x27_3816_);
v___x_3827_ = v___x_3798_;
goto v_reusejp_3826_;
}
else
{
lean_object* v_reuseFailAlloc_3828_; 
v_reuseFailAlloc_3828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3828_, 0, v_size_x27_3816_);
lean_ctor_set(v_reuseFailAlloc_3828_, 1, v_val_3825_);
v___x_3827_ = v_reuseFailAlloc_3828_;
goto v_reusejp_3826_;
}
v_reusejp_3826_:
{
return v___x_3827_;
}
}
else
{
lean_object* v___x_3830_; 
if (v_isShared_3799_ == 0)
{
lean_ctor_set(v___x_3798_, 1, v_buckets_x27_3818_);
lean_ctor_set(v___x_3798_, 0, v_size_x27_3816_);
v___x_3830_ = v___x_3798_;
goto v_reusejp_3829_;
}
else
{
lean_object* v_reuseFailAlloc_3831_; 
v_reuseFailAlloc_3831_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3831_, 0, v_size_x27_3816_);
lean_ctor_set(v_reuseFailAlloc_3831_, 1, v_buckets_x27_3818_);
v___x_3830_ = v_reuseFailAlloc_3831_;
goto v_reusejp_3829_;
}
v_reusejp_3829_:
{
return v___x_3830_;
}
}
}
else
{
lean_object* v___x_3832_; lean_object* v_buckets_x27_3833_; lean_object* v___x_3834_; lean_object* v___x_3835_; lean_object* v___x_3837_; 
lean_inc(v_bkt_3813_);
v___x_3832_ = lean_box(0);
v_buckets_x27_3833_ = lean_array_uset(v_buckets_3796_, v___x_3812_, v___x_3832_);
v___x_3834_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__11___redArg(v_a_3793_, v_b_3794_, v_bkt_3813_);
v___x_3835_ = lean_array_uset(v_buckets_x27_3833_, v___x_3812_, v___x_3834_);
if (v_isShared_3799_ == 0)
{
lean_ctor_set(v___x_3798_, 1, v___x_3835_);
v___x_3837_ = v___x_3798_;
goto v_reusejp_3836_;
}
else
{
lean_object* v_reuseFailAlloc_3838_; 
v_reuseFailAlloc_3838_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3838_, 0, v_size_3795_);
lean_ctor_set(v_reuseFailAlloc_3838_, 1, v___x_3835_);
v___x_3837_ = v_reuseFailAlloc_3838_;
goto v_reusejp_3836_;
}
v_reusejp_3836_:
{
return v___x_3837_;
}
}
}
}
}
static lean_object* _init_l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__0(void){
_start:
{
lean_object* v___x_3843_; lean_object* v___x_3844_; 
v___x_3843_ = lean_unsigned_to_nat(1u);
v___x_3844_ = lean_nat_to_int(v___x_3843_);
return v___x_3844_;
}
}
static lean_object* _init_l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__1(void){
_start:
{
lean_object* v___x_3845_; lean_object* v___x_3846_; 
v___x_3845_ = lean_obj_once(&l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__0, &l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__0_once, _init_l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__0);
v___x_3846_ = lean_int_neg(v___x_3845_);
return v___x_3846_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go(uint8_t v_pp_3849_, lean_object* v_parentStackIdx_x3f_3850_, lean_object* v_ctx_x3f_3851_, lean_object* v_a_3852_, lean_object* v_a_3853_){
_start:
{
switch(lean_ptr_tag(v_a_3852_))
{
case 9:
{
lean_object* v_data_3855_; lean_object* v_msg_3856_; lean_object* v_children_3857_; lean_object* v_cls_3858_; double v_startTime_3859_; double v_stopTime_3860_; lean_object* v_tag_3861_; lean_object* v_fst_3863_; lean_object* v_toThread_3864_; lean_object* v_stringMap_3865_; lean_object* v_funcMap_3866_; lean_object* v_stackMap_3867_; double v___x_3959_; uint8_t v___x_3960_; 
v_data_3855_ = lean_ctor_get(v_a_3852_, 0);
lean_inc_ref(v_data_3855_);
v_msg_3856_ = lean_ctor_get(v_a_3852_, 1);
lean_inc_ref(v_msg_3856_);
v_children_3857_ = lean_ctor_get(v_a_3852_, 2);
lean_inc_ref(v_children_3857_);
lean_dec_ref_known(v_a_3852_, 3);
v_cls_3858_ = lean_ctor_get(v_data_3855_, 0);
lean_inc(v_cls_3858_);
v_startTime_3859_ = lean_ctor_get_float(v_data_3855_, sizeof(void*)*3);
v_stopTime_3860_ = lean_ctor_get_float(v_data_3855_, sizeof(void*)*3 + 8);
v_tag_3861_ = lean_ctor_get(v_data_3855_, 2);
lean_inc_ref(v_tag_3861_);
lean_dec_ref(v_data_3855_);
v___x_3959_ = lean_float_of_bits(0ULL);
v___x_3960_ = lean_float_beq(v_startTime_3859_, v___x_3959_);
if (v___x_3960_ == 0)
{
lean_object* v___x_3961_; lean_object* v___y_3963_; lean_object* v_fst_3964_; lean_object* v_toThread_3965_; lean_object* v_stringMap_3966_; lean_object* v_funcMap_3967_; lean_object* v_stackMap_3968_; double v_lastTime_3969_; lean_object* v___y_4013_; lean_object* v___y_4014_; lean_object* v___y_4015_; lean_object* v_fst_4072_; lean_object* v_snd_4073_; lean_object* v_funcName_4078_; lean_object* v___y_4079_; lean_object* v_funcName_4120_; lean_object* v___y_4121_; uint8_t v___x_4128_; lean_object* v_funcName_4129_; lean_object* v___x_4130_; uint8_t v___x_4131_; 
v___x_3961_ = lean_unsigned_to_nat(0u);
v___x_4128_ = 1;
lean_inc(v_cls_3858_);
v_funcName_4129_ = l_Lean_Name_toString(v_cls_3858_, v___x_4128_);
v___x_4130_ = lean_string_utf8_byte_size(v_tag_3861_);
v___x_4131_ = lean_nat_dec_eq(v___x_4130_, v___x_3961_);
if (v___x_4131_ == 0)
{
lean_object* v___x_4132_; lean_object* v___x_4133_; lean_object* v_funcName_4134_; 
v___x_4132_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_4133_ = lean_string_append(v_funcName_4129_, v___x_4132_);
v_funcName_4134_ = lean_string_append(v___x_4133_, v_tag_3861_);
lean_dec_ref(v_tag_3861_);
v_funcName_4120_ = v_funcName_4134_;
v___y_4121_ = v_a_3853_;
goto v___jp_4119_;
}
else
{
lean_dec_ref(v_tag_3861_);
v_funcName_4120_ = v_funcName_4129_;
v___y_4121_ = v_a_3853_;
goto v___jp_4119_;
}
v___jp_3962_:
{
lean_object* v___x_3970_; lean_object* v___x_3971_; 
lean_inc(v_parentStackIdx_x3f_3850_);
lean_inc(v_fst_3964_);
v___x_3970_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3970_, 0, v_fst_3964_);
lean_ctor_set(v___x_3970_, 1, v_parentStackIdx_x3f_3850_);
v___x_3971_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1___redArg(v_stackMap_3968_, v___x_3970_);
if (lean_obj_tag(v___x_3971_) == 1)
{
lean_object* v_val_3972_; 
lean_dec_ref_known(v___x_3970_, 2);
lean_dec(v_fst_3964_);
lean_dec(v___y_3963_);
lean_dec(v_parentStackIdx_x3f_3850_);
v_val_3972_ = lean_ctor_get(v___x_3971_, 0);
lean_inc(v_val_3972_);
lean_dec_ref_known(v___x_3971_, 1);
v_fst_3863_ = v_val_3972_;
v_toThread_3864_ = v_toThread_3965_;
v_stringMap_3865_ = v_stringMap_3966_;
v_funcMap_3866_ = v_funcMap_3967_;
v_stackMap_3867_ = v_stackMap_3968_;
goto v___jp_3862_;
}
else
{
lean_object* v_stackTable_3973_; lean_object* v_size_3974_; lean_object* v_name_3975_; lean_object* v_processType_3976_; uint8_t v_isMainThread_3977_; lean_object* v_samples_3978_; lean_object* v_markers_3979_; lean_object* v_frameTable_3980_; lean_object* v_resourceTable_3981_; lean_object* v_nativeSymbols_3982_; lean_object* v_stringArray_3983_; lean_object* v_funcTable_3984_; lean_object* v___x_3986_; uint8_t v_isShared_3987_; uint8_t v_isSharedCheck_4010_; 
lean_dec(v___x_3971_);
v_stackTable_3973_ = lean_ctor_get(v_toThread_3965_, 4);
lean_inc_ref(v_stackTable_3973_);
v_size_3974_ = lean_ctor_get(v_stackMap_3968_, 0);
lean_inc(v_size_3974_);
v_name_3975_ = lean_ctor_get(v_toThread_3965_, 0);
v_processType_3976_ = lean_ctor_get(v_toThread_3965_, 1);
v_isMainThread_3977_ = lean_ctor_get_uint8(v_toThread_3965_, sizeof(void*)*10);
v_samples_3978_ = lean_ctor_get(v_toThread_3965_, 2);
v_markers_3979_ = lean_ctor_get(v_toThread_3965_, 3);
v_frameTable_3980_ = lean_ctor_get(v_toThread_3965_, 5);
v_resourceTable_3981_ = lean_ctor_get(v_toThread_3965_, 6);
v_nativeSymbols_3982_ = lean_ctor_get(v_toThread_3965_, 7);
v_stringArray_3983_ = lean_ctor_get(v_toThread_3965_, 8);
v_funcTable_3984_ = lean_ctor_get(v_toThread_3965_, 9);
v_isSharedCheck_4010_ = !lean_is_exclusive(v_toThread_3965_);
if (v_isSharedCheck_4010_ == 0)
{
lean_object* v_unused_4011_; 
v_unused_4011_ = lean_ctor_get(v_toThread_3965_, 4);
lean_dec(v_unused_4011_);
v___x_3986_ = v_toThread_3965_;
v_isShared_3987_ = v_isSharedCheck_4010_;
goto v_resetjp_3985_;
}
else
{
lean_inc(v_funcTable_3984_);
lean_inc(v_stringArray_3983_);
lean_inc(v_nativeSymbols_3982_);
lean_inc(v_resourceTable_3981_);
lean_inc(v_frameTable_3980_);
lean_inc(v_markers_3979_);
lean_inc(v_samples_3978_);
lean_inc(v_processType_3976_);
lean_inc(v_name_3975_);
lean_dec(v_toThread_3965_);
v___x_3986_ = lean_box(0);
v_isShared_3987_ = v_isSharedCheck_4010_;
goto v_resetjp_3985_;
}
v_resetjp_3985_:
{
lean_object* v_frame_3988_; lean_object* v_category_3989_; lean_object* v_subcategory_3990_; lean_object* v_prefix_3991_; lean_object* v_length_3992_; lean_object* v___x_3994_; uint8_t v_isShared_3995_; uint8_t v_isSharedCheck_4009_; 
v_frame_3988_ = lean_ctor_get(v_stackTable_3973_, 0);
v_category_3989_ = lean_ctor_get(v_stackTable_3973_, 1);
v_subcategory_3990_ = lean_ctor_get(v_stackTable_3973_, 2);
v_prefix_3991_ = lean_ctor_get(v_stackTable_3973_, 3);
v_length_3992_ = lean_ctor_get(v_stackTable_3973_, 4);
v_isSharedCheck_4009_ = !lean_is_exclusive(v_stackTable_3973_);
if (v_isSharedCheck_4009_ == 0)
{
v___x_3994_ = v_stackTable_3973_;
v_isShared_3995_ = v_isSharedCheck_4009_;
goto v_resetjp_3993_;
}
else
{
lean_inc(v_length_3992_);
lean_inc(v_prefix_3991_);
lean_inc(v_subcategory_3990_);
lean_inc(v_category_3989_);
lean_inc(v_frame_3988_);
lean_dec(v_stackTable_3973_);
v___x_3994_ = lean_box(0);
v_isShared_3995_ = v_isSharedCheck_4009_;
goto v_resetjp_3993_;
}
v_resetjp_3993_:
{
lean_object* v___x_3996_; lean_object* v___x_3997_; lean_object* v___x_3998_; lean_object* v___x_3999_; lean_object* v___x_4000_; lean_object* v___x_4001_; lean_object* v___x_4003_; 
v___x_3996_ = lean_array_push(v_frame_3988_, v_fst_3964_);
v___x_3997_ = lean_array_push(v_category_3989_, v___y_3963_);
v___x_3998_ = lean_array_push(v_subcategory_3990_, v___x_3961_);
v___x_3999_ = lean_array_push(v_prefix_3991_, v_parentStackIdx_x3f_3850_);
v___x_4000_ = lean_unsigned_to_nat(1u);
v___x_4001_ = lean_nat_add(v_length_3992_, v___x_4000_);
lean_dec(v_length_3992_);
if (v_isShared_3995_ == 0)
{
lean_ctor_set(v___x_3994_, 4, v___x_4001_);
lean_ctor_set(v___x_3994_, 3, v___x_3999_);
lean_ctor_set(v___x_3994_, 2, v___x_3998_);
lean_ctor_set(v___x_3994_, 1, v___x_3997_);
lean_ctor_set(v___x_3994_, 0, v___x_3996_);
v___x_4003_ = v___x_3994_;
goto v_reusejp_4002_;
}
else
{
lean_object* v_reuseFailAlloc_4008_; 
v_reuseFailAlloc_4008_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4008_, 0, v___x_3996_);
lean_ctor_set(v_reuseFailAlloc_4008_, 1, v___x_3997_);
lean_ctor_set(v_reuseFailAlloc_4008_, 2, v___x_3998_);
lean_ctor_set(v_reuseFailAlloc_4008_, 3, v___x_3999_);
lean_ctor_set(v_reuseFailAlloc_4008_, 4, v___x_4001_);
v___x_4003_ = v_reuseFailAlloc_4008_;
goto v_reusejp_4002_;
}
v_reusejp_4002_:
{
lean_object* v___x_4005_; 
if (v_isShared_3987_ == 0)
{
lean_ctor_set(v___x_3986_, 4, v___x_4003_);
v___x_4005_ = v___x_3986_;
goto v_reusejp_4004_;
}
else
{
lean_object* v_reuseFailAlloc_4007_; 
v_reuseFailAlloc_4007_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_4007_, 0, v_name_3975_);
lean_ctor_set(v_reuseFailAlloc_4007_, 1, v_processType_3976_);
lean_ctor_set(v_reuseFailAlloc_4007_, 2, v_samples_3978_);
lean_ctor_set(v_reuseFailAlloc_4007_, 3, v_markers_3979_);
lean_ctor_set(v_reuseFailAlloc_4007_, 4, v___x_4003_);
lean_ctor_set(v_reuseFailAlloc_4007_, 5, v_frameTable_3980_);
lean_ctor_set(v_reuseFailAlloc_4007_, 6, v_resourceTable_3981_);
lean_ctor_set(v_reuseFailAlloc_4007_, 7, v_nativeSymbols_3982_);
lean_ctor_set(v_reuseFailAlloc_4007_, 8, v_stringArray_3983_);
lean_ctor_set(v_reuseFailAlloc_4007_, 9, v_funcTable_3984_);
lean_ctor_set_uint8(v_reuseFailAlloc_4007_, sizeof(void*)*10, v_isMainThread_3977_);
v___x_4005_ = v_reuseFailAlloc_4007_;
goto v_reusejp_4004_;
}
v_reusejp_4004_:
{
lean_object* v___x_4006_; 
lean_inc(v_size_3974_);
v___x_4006_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2___redArg(v_stackMap_3968_, v___x_3970_, v_size_3974_);
v_fst_3863_ = v_size_3974_;
v_toThread_3864_ = v___x_4005_;
v_stringMap_3865_ = v_stringMap_3966_;
v_funcMap_3866_ = v_funcMap_3967_;
v_stackMap_3867_ = v___x_4006_;
goto v___jp_3862_;
}
}
}
}
}
}
v___jp_4012_:
{
lean_object* v_toThread_4016_; lean_object* v_stringMap_4017_; lean_object* v_funcMap_4018_; lean_object* v_stackMap_4019_; double v_lastTime_4020_; lean_object* v___x_4021_; 
v_toThread_4016_ = lean_ctor_get(v___y_4013_, 0);
lean_inc_ref(v_toThread_4016_);
v_stringMap_4017_ = lean_ctor_get(v___y_4013_, 1);
lean_inc_ref(v_stringMap_4017_);
v_funcMap_4018_ = lean_ctor_get(v___y_4013_, 2);
lean_inc_ref(v_funcMap_4018_);
v_stackMap_4019_ = lean_ctor_get(v___y_4013_, 3);
lean_inc_ref(v_stackMap_4019_);
v_lastTime_4020_ = lean_ctor_get_float(v___y_4013_, sizeof(void*)*4);
lean_dec_ref(v___y_4013_);
v___x_4021_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3___redArg(v_funcMap_4018_, v___y_4014_);
if (lean_obj_tag(v___x_4021_) == 1)
{
lean_object* v_val_4022_; 
lean_dec(v___y_4014_);
v_val_4022_ = lean_ctor_get(v___x_4021_, 0);
lean_inc(v_val_4022_);
lean_dec_ref_known(v___x_4021_, 1);
v___y_3963_ = v___y_4015_;
v_fst_3964_ = v_val_4022_;
v_toThread_3965_ = v_toThread_4016_;
v_stringMap_3966_ = v_stringMap_4017_;
v_funcMap_3967_ = v_funcMap_4018_;
v_stackMap_3968_ = v_stackMap_4019_;
v_lastTime_3969_ = v_lastTime_4020_;
goto v___jp_3962_;
}
else
{
lean_object* v_size_4023_; lean_object* v_name_4024_; lean_object* v_processType_4025_; uint8_t v_isMainThread_4026_; lean_object* v_samples_4027_; lean_object* v_markers_4028_; lean_object* v_stackTable_4029_; lean_object* v_frameTable_4030_; lean_object* v_resourceTable_4031_; lean_object* v_nativeSymbols_4032_; lean_object* v_stringArray_4033_; lean_object* v_funcTable_4034_; lean_object* v___x_4036_; uint8_t v_isShared_4037_; uint8_t v_isSharedCheck_4070_; 
lean_dec(v___x_4021_);
v_size_4023_ = lean_ctor_get(v_funcMap_4018_, 0);
lean_inc(v_size_4023_);
v_name_4024_ = lean_ctor_get(v_toThread_4016_, 0);
v_processType_4025_ = lean_ctor_get(v_toThread_4016_, 1);
v_isMainThread_4026_ = lean_ctor_get_uint8(v_toThread_4016_, sizeof(void*)*10);
v_samples_4027_ = lean_ctor_get(v_toThread_4016_, 2);
v_markers_4028_ = lean_ctor_get(v_toThread_4016_, 3);
v_stackTable_4029_ = lean_ctor_get(v_toThread_4016_, 4);
v_frameTable_4030_ = lean_ctor_get(v_toThread_4016_, 5);
v_resourceTable_4031_ = lean_ctor_get(v_toThread_4016_, 6);
v_nativeSymbols_4032_ = lean_ctor_get(v_toThread_4016_, 7);
v_stringArray_4033_ = lean_ctor_get(v_toThread_4016_, 8);
v_funcTable_4034_ = lean_ctor_get(v_toThread_4016_, 9);
v_isSharedCheck_4070_ = !lean_is_exclusive(v_toThread_4016_);
if (v_isSharedCheck_4070_ == 0)
{
v___x_4036_ = v_toThread_4016_;
v_isShared_4037_ = v_isSharedCheck_4070_;
goto v_resetjp_4035_;
}
else
{
lean_inc(v_funcTable_4034_);
lean_inc(v_stringArray_4033_);
lean_inc(v_nativeSymbols_4032_);
lean_inc(v_resourceTable_4031_);
lean_inc(v_frameTable_4030_);
lean_inc(v_stackTable_4029_);
lean_inc(v_markers_4028_);
lean_inc(v_samples_4027_);
lean_inc(v_processType_4025_);
lean_inc(v_name_4024_);
lean_dec(v_toThread_4016_);
v___x_4036_ = lean_box(0);
v_isShared_4037_ = v_isSharedCheck_4070_;
goto v_resetjp_4035_;
}
v_resetjp_4035_:
{
lean_object* v___x_4038_; lean_object* v___x_4039_; lean_object* v___x_4040_; lean_object* v___x_4041_; lean_object* v___x_4042_; lean_object* v_name_4043_; lean_object* v_resource_4044_; lean_object* v_fileName_4045_; lean_object* v_lineNumber_4046_; lean_object* v_columnNumber_4047_; lean_object* v_length_4048_; lean_object* v___x_4050_; uint8_t v_isShared_4051_; uint8_t v_isSharedCheck_4067_; 
v___x_4038_ = lean_unsigned_to_nat(1u);
v___x_4039_ = lean_obj_once(&l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__1, &l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__1_once, _init_l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__1);
lean_inc(v___y_4015_);
v___x_4040_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4040_, 0, v___y_4015_);
v___x_4041_ = lean_box(0);
lean_inc(v_size_4023_);
v___x_4042_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_4042_, 0, v___x_4039_);
lean_ctor_set(v___x_4042_, 1, v___x_3961_);
lean_ctor_set(v___x_4042_, 2, v___x_4040_);
lean_ctor_set(v___x_4042_, 3, v___x_4041_);
lean_ctor_set(v___x_4042_, 4, v_size_4023_);
lean_ctor_set(v___x_4042_, 5, v___x_4041_);
lean_ctor_set(v___x_4042_, 6, v___x_4041_);
lean_ctor_set(v___x_4042_, 7, v___x_4041_);
lean_ctor_set(v___x_4042_, 8, v___x_4041_);
lean_ctor_set(v___x_4042_, 9, v___x_4041_);
v_name_4043_ = lean_ctor_get(v_funcTable_4034_, 0);
v_resource_4044_ = lean_ctor_get(v_funcTable_4034_, 3);
v_fileName_4045_ = lean_ctor_get(v_funcTable_4034_, 4);
v_lineNumber_4046_ = lean_ctor_get(v_funcTable_4034_, 5);
v_columnNumber_4047_ = lean_ctor_get(v_funcTable_4034_, 6);
v_length_4048_ = lean_ctor_get(v_funcTable_4034_, 7);
v_isSharedCheck_4067_ = !lean_is_exclusive(v_funcTable_4034_);
if (v_isSharedCheck_4067_ == 0)
{
lean_object* v_unused_4068_; lean_object* v_unused_4069_; 
v_unused_4068_ = lean_ctor_get(v_funcTable_4034_, 2);
lean_dec(v_unused_4068_);
v_unused_4069_ = lean_ctor_get(v_funcTable_4034_, 1);
lean_dec(v_unused_4069_);
v___x_4050_ = v_funcTable_4034_;
v_isShared_4051_ = v_isSharedCheck_4067_;
goto v_resetjp_4049_;
}
else
{
lean_inc(v_length_4048_);
lean_inc(v_columnNumber_4047_);
lean_inc(v_lineNumber_4046_);
lean_inc(v_fileName_4045_);
lean_inc(v_resource_4044_);
lean_inc(v_name_4043_);
lean_dec(v_funcTable_4034_);
v___x_4050_ = lean_box(0);
v_isShared_4051_ = v_isSharedCheck_4067_;
goto v_resetjp_4049_;
}
v_resetjp_4049_:
{
lean_object* v___x_4052_; lean_object* v___x_4053_; lean_object* v___x_4054_; lean_object* v___x_4055_; lean_object* v___x_4056_; lean_object* v___x_4057_; lean_object* v___x_4058_; lean_object* v___x_4059_; lean_object* v___x_4061_; 
v___x_4052_ = l_Lean_Firefox_FrameTable_push(v_frameTable_4030_, v___x_4042_);
lean_inc(v___y_4014_);
v___x_4053_ = lean_array_push(v_name_4043_, v___y_4014_);
v___x_4054_ = ((lean_object*)(l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__2));
v___x_4055_ = lean_array_push(v_resource_4044_, v___x_4039_);
v___x_4056_ = lean_array_push(v_fileName_4045_, v___x_4041_);
v___x_4057_ = lean_array_push(v_lineNumber_4046_, v___x_4041_);
v___x_4058_ = lean_array_push(v_columnNumber_4047_, v___x_4041_);
v___x_4059_ = lean_nat_add(v_length_4048_, v___x_4038_);
lean_dec(v_length_4048_);
if (v_isShared_4051_ == 0)
{
lean_ctor_set(v___x_4050_, 7, v___x_4059_);
lean_ctor_set(v___x_4050_, 6, v___x_4058_);
lean_ctor_set(v___x_4050_, 5, v___x_4057_);
lean_ctor_set(v___x_4050_, 4, v___x_4056_);
lean_ctor_set(v___x_4050_, 3, v___x_4055_);
lean_ctor_set(v___x_4050_, 2, v___x_4054_);
lean_ctor_set(v___x_4050_, 1, v___x_4054_);
lean_ctor_set(v___x_4050_, 0, v___x_4053_);
v___x_4061_ = v___x_4050_;
goto v_reusejp_4060_;
}
else
{
lean_object* v_reuseFailAlloc_4066_; 
v_reuseFailAlloc_4066_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_4066_, 0, v___x_4053_);
lean_ctor_set(v_reuseFailAlloc_4066_, 1, v___x_4054_);
lean_ctor_set(v_reuseFailAlloc_4066_, 2, v___x_4054_);
lean_ctor_set(v_reuseFailAlloc_4066_, 3, v___x_4055_);
lean_ctor_set(v_reuseFailAlloc_4066_, 4, v___x_4056_);
lean_ctor_set(v_reuseFailAlloc_4066_, 5, v___x_4057_);
lean_ctor_set(v_reuseFailAlloc_4066_, 6, v___x_4058_);
lean_ctor_set(v_reuseFailAlloc_4066_, 7, v___x_4059_);
v___x_4061_ = v_reuseFailAlloc_4066_;
goto v_reusejp_4060_;
}
v_reusejp_4060_:
{
lean_object* v___x_4063_; 
if (v_isShared_4037_ == 0)
{
lean_ctor_set(v___x_4036_, 9, v___x_4061_);
lean_ctor_set(v___x_4036_, 5, v___x_4052_);
v___x_4063_ = v___x_4036_;
goto v_reusejp_4062_;
}
else
{
lean_object* v_reuseFailAlloc_4065_; 
v_reuseFailAlloc_4065_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_4065_, 0, v_name_4024_);
lean_ctor_set(v_reuseFailAlloc_4065_, 1, v_processType_4025_);
lean_ctor_set(v_reuseFailAlloc_4065_, 2, v_samples_4027_);
lean_ctor_set(v_reuseFailAlloc_4065_, 3, v_markers_4028_);
lean_ctor_set(v_reuseFailAlloc_4065_, 4, v_stackTable_4029_);
lean_ctor_set(v_reuseFailAlloc_4065_, 5, v___x_4052_);
lean_ctor_set(v_reuseFailAlloc_4065_, 6, v_resourceTable_4031_);
lean_ctor_set(v_reuseFailAlloc_4065_, 7, v_nativeSymbols_4032_);
lean_ctor_set(v_reuseFailAlloc_4065_, 8, v_stringArray_4033_);
lean_ctor_set(v_reuseFailAlloc_4065_, 9, v___x_4061_);
lean_ctor_set_uint8(v_reuseFailAlloc_4065_, sizeof(void*)*10, v_isMainThread_4026_);
v___x_4063_ = v_reuseFailAlloc_4065_;
goto v_reusejp_4062_;
}
v_reusejp_4062_:
{
lean_object* v___x_4064_; 
lean_inc(v_size_4023_);
v___x_4064_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4___redArg(v_funcMap_4018_, v___y_4014_, v_size_4023_);
v___y_3963_ = v___y_4015_;
v_fst_3964_ = v_size_4023_;
v_toThread_3965_ = v___x_4063_;
v_stringMap_3966_ = v_stringMap_4017_;
v_funcMap_3967_ = v___x_4064_;
v_stackMap_3968_ = v_stackMap_4019_;
v_lastTime_3969_ = v_lastTime_4020_;
goto v___jp_3962_;
}
}
}
}
}
}
v___jp_4071_:
{
lean_object* v___x_4074_; lean_object* v___x_4075_; 
v___x_4074_ = ((lean_object*)(l_Lean_Firefox_categories));
v___x_4075_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__5(v_cls_3858_, v___x_4074_, v___x_3961_);
lean_dec(v_cls_3858_);
if (!lean_is_scalar(v___x_4075_))
{
lean_object* v_val_4076_; 
v_val_4076_ = lean_ctor_get(v___x_4075_, 0);
lean_inc(v_val_4076_);
lean_dec_ref_known(v___x_4075_, 1);
v___y_4013_ = v_snd_4073_;
v___y_4014_ = v_fst_4072_;
v___y_4015_ = v_val_4076_;
goto v___jp_4012_;
}
else
{
v___y_4013_ = v_snd_4073_;
v___y_4014_ = v_fst_4072_;
v___y_4015_ = v___x_3961_;
goto v___jp_4012_;
}
}
v___jp_4077_:
{
lean_object* v_toThread_4080_; lean_object* v_stringMap_4081_; lean_object* v_funcMap_4082_; lean_object* v_stackMap_4083_; double v_lastTime_4084_; lean_object* v___x_4085_; 
v_toThread_4080_ = lean_ctor_get(v___y_4079_, 0);
lean_inc_ref(v_toThread_4080_);
v_stringMap_4081_ = lean_ctor_get(v___y_4079_, 1);
v_funcMap_4082_ = lean_ctor_get(v___y_4079_, 2);
v_stackMap_4083_ = lean_ctor_get(v___y_4079_, 3);
v_lastTime_4084_ = lean_ctor_get_float(v___y_4079_, sizeof(void*)*4);
v___x_4085_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6___redArg(v_stringMap_4081_, v_funcName_4078_);
if (lean_obj_tag(v___x_4085_) == 1)
{
lean_object* v_val_4086_; 
lean_dec_ref(v_toThread_4080_);
lean_dec_ref(v_funcName_4078_);
v_val_4086_ = lean_ctor_get(v___x_4085_, 0);
lean_inc(v_val_4086_);
lean_dec_ref_known(v___x_4085_, 1);
v_fst_4072_ = v_val_4086_;
v_snd_4073_ = v___y_4079_;
goto v___jp_4071_;
}
else
{
lean_object* v___x_4088_; uint8_t v_isShared_4089_; uint8_t v_isSharedCheck_4114_; 
lean_inc_ref(v_stackMap_4083_);
lean_inc_ref(v_funcMap_4082_);
lean_inc_ref(v_stringMap_4081_);
lean_dec(v___x_4085_);
v_isSharedCheck_4114_ = !lean_is_exclusive(v___y_4079_);
if (v_isSharedCheck_4114_ == 0)
{
lean_object* v_unused_4115_; lean_object* v_unused_4116_; lean_object* v_unused_4117_; lean_object* v_unused_4118_; 
v_unused_4115_ = lean_ctor_get(v___y_4079_, 3);
lean_dec(v_unused_4115_);
v_unused_4116_ = lean_ctor_get(v___y_4079_, 2);
lean_dec(v_unused_4116_);
v_unused_4117_ = lean_ctor_get(v___y_4079_, 1);
lean_dec(v_unused_4117_);
v_unused_4118_ = lean_ctor_get(v___y_4079_, 0);
lean_dec(v_unused_4118_);
v___x_4088_ = v___y_4079_;
v_isShared_4089_ = v_isSharedCheck_4114_;
goto v_resetjp_4087_;
}
else
{
lean_dec(v___y_4079_);
v___x_4088_ = lean_box(0);
v_isShared_4089_ = v_isSharedCheck_4114_;
goto v_resetjp_4087_;
}
v_resetjp_4087_:
{
lean_object* v_size_4090_; lean_object* v_name_4091_; lean_object* v_processType_4092_; uint8_t v_isMainThread_4093_; lean_object* v_samples_4094_; lean_object* v_markers_4095_; lean_object* v_stackTable_4096_; lean_object* v_frameTable_4097_; lean_object* v_resourceTable_4098_; lean_object* v_nativeSymbols_4099_; lean_object* v_stringArray_4100_; lean_object* v_funcTable_4101_; lean_object* v___x_4103_; uint8_t v_isShared_4104_; uint8_t v_isSharedCheck_4113_; 
v_size_4090_ = lean_ctor_get(v_stringMap_4081_, 0);
lean_inc(v_size_4090_);
v_name_4091_ = lean_ctor_get(v_toThread_4080_, 0);
v_processType_4092_ = lean_ctor_get(v_toThread_4080_, 1);
v_isMainThread_4093_ = lean_ctor_get_uint8(v_toThread_4080_, sizeof(void*)*10);
v_samples_4094_ = lean_ctor_get(v_toThread_4080_, 2);
v_markers_4095_ = lean_ctor_get(v_toThread_4080_, 3);
v_stackTable_4096_ = lean_ctor_get(v_toThread_4080_, 4);
v_frameTable_4097_ = lean_ctor_get(v_toThread_4080_, 5);
v_resourceTable_4098_ = lean_ctor_get(v_toThread_4080_, 6);
v_nativeSymbols_4099_ = lean_ctor_get(v_toThread_4080_, 7);
v_stringArray_4100_ = lean_ctor_get(v_toThread_4080_, 8);
v_funcTable_4101_ = lean_ctor_get(v_toThread_4080_, 9);
v_isSharedCheck_4113_ = !lean_is_exclusive(v_toThread_4080_);
if (v_isSharedCheck_4113_ == 0)
{
v___x_4103_ = v_toThread_4080_;
v_isShared_4104_ = v_isSharedCheck_4113_;
goto v_resetjp_4102_;
}
else
{
lean_inc(v_funcTable_4101_);
lean_inc(v_stringArray_4100_);
lean_inc(v_nativeSymbols_4099_);
lean_inc(v_resourceTable_4098_);
lean_inc(v_frameTable_4097_);
lean_inc(v_stackTable_4096_);
lean_inc(v_markers_4095_);
lean_inc(v_samples_4094_);
lean_inc(v_processType_4092_);
lean_inc(v_name_4091_);
lean_dec(v_toThread_4080_);
v___x_4103_ = lean_box(0);
v_isShared_4104_ = v_isSharedCheck_4113_;
goto v_resetjp_4102_;
}
v_resetjp_4102_:
{
lean_object* v___x_4105_; lean_object* v___x_4107_; 
lean_inc_ref(v_funcName_4078_);
v___x_4105_ = lean_array_push(v_stringArray_4100_, v_funcName_4078_);
if (v_isShared_4104_ == 0)
{
lean_ctor_set(v___x_4103_, 8, v___x_4105_);
v___x_4107_ = v___x_4103_;
goto v_reusejp_4106_;
}
else
{
lean_object* v_reuseFailAlloc_4112_; 
v_reuseFailAlloc_4112_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_4112_, 0, v_name_4091_);
lean_ctor_set(v_reuseFailAlloc_4112_, 1, v_processType_4092_);
lean_ctor_set(v_reuseFailAlloc_4112_, 2, v_samples_4094_);
lean_ctor_set(v_reuseFailAlloc_4112_, 3, v_markers_4095_);
lean_ctor_set(v_reuseFailAlloc_4112_, 4, v_stackTable_4096_);
lean_ctor_set(v_reuseFailAlloc_4112_, 5, v_frameTable_4097_);
lean_ctor_set(v_reuseFailAlloc_4112_, 6, v_resourceTable_4098_);
lean_ctor_set(v_reuseFailAlloc_4112_, 7, v_nativeSymbols_4099_);
lean_ctor_set(v_reuseFailAlloc_4112_, 8, v___x_4105_);
lean_ctor_set(v_reuseFailAlloc_4112_, 9, v_funcTable_4101_);
lean_ctor_set_uint8(v_reuseFailAlloc_4112_, sizeof(void*)*10, v_isMainThread_4093_);
v___x_4107_ = v_reuseFailAlloc_4112_;
goto v_reusejp_4106_;
}
v_reusejp_4106_:
{
lean_object* v___x_4108_; lean_object* v___x_4110_; 
lean_inc(v_size_4090_);
v___x_4108_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7___redArg(v_stringMap_4081_, v_funcName_4078_, v_size_4090_);
if (v_isShared_4089_ == 0)
{
lean_ctor_set(v___x_4088_, 1, v___x_4108_);
lean_ctor_set(v___x_4088_, 0, v___x_4107_);
v___x_4110_ = v___x_4088_;
goto v_reusejp_4109_;
}
else
{
lean_object* v_reuseFailAlloc_4111_; 
v_reuseFailAlloc_4111_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v_reuseFailAlloc_4111_, 0, v___x_4107_);
lean_ctor_set(v_reuseFailAlloc_4111_, 1, v___x_4108_);
lean_ctor_set(v_reuseFailAlloc_4111_, 2, v_funcMap_4082_);
lean_ctor_set(v_reuseFailAlloc_4111_, 3, v_stackMap_4083_);
lean_ctor_set_float(v_reuseFailAlloc_4111_, sizeof(void*)*4, v_lastTime_4084_);
v___x_4110_ = v_reuseFailAlloc_4111_;
goto v_reusejp_4109_;
}
v_reusejp_4109_:
{
v_fst_4072_ = v_size_4090_;
v_snd_4073_ = v___x_4110_;
goto v___jp_4071_;
}
}
}
}
}
}
v___jp_4119_:
{
if (v_pp_3849_ == 0)
{
lean_dec_ref(v_msg_3856_);
v_funcName_4078_ = v_funcName_4120_;
v___y_4079_ = v___y_4121_;
goto v___jp_4077_;
}
else
{
lean_object* v___x_4122_; lean_object* v___x_4123_; lean_object* v___x_4124_; lean_object* v___x_4125_; lean_object* v___x_4126_; lean_object* v___x_4127_; 
lean_inc(v_ctx_x3f_3851_);
v___x_4122_ = l_Lean_MessageData_format(v_msg_3856_, v_ctx_x3f_3851_);
v___x_4123_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_4124_ = lean_string_append(v_funcName_4120_, v___x_4123_);
v___x_4125_ = l_Std_Format_defWidth;
v___x_4126_ = l_Std_Format_pretty(v___x_4122_, v___x_4125_, v___x_3961_, v___x_3961_);
v___x_4127_ = lean_string_append(v___x_4124_, v___x_4126_);
lean_dec_ref(v___x_4126_);
v_funcName_4078_ = v___x_4127_;
v___y_4079_ = v___y_4121_;
goto v___jp_4077_;
}
}
}
else
{
lean_object* v___x_4135_; lean_object* v___x_4136_; lean_object* v___x_4137_; 
lean_dec_ref(v_tag_3861_);
lean_dec(v_cls_3858_);
lean_dec_ref(v_children_3857_);
lean_dec_ref(v_msg_3856_);
lean_dec(v_ctx_x3f_3851_);
lean_dec(v_parentStackIdx_x3f_3850_);
v___x_4135_ = lean_box(0);
v___x_4136_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4136_, 0, v___x_4135_);
lean_ctor_set(v___x_4136_, 1, v_a_3853_);
v___x_4137_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4137_, 0, v___x_4136_);
return v___x_4137_;
}
v___jp_3862_:
{
lean_object* v___x_3868_; lean_object* v___x_3869_; size_t v_sz_3870_; size_t v___x_3871_; lean_object* v___x_3872_; 
v___x_3868_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v___x_3868_, 0, v_toThread_3864_);
lean_ctor_set(v___x_3868_, 1, v_stringMap_3865_);
lean_ctor_set(v___x_3868_, 2, v_funcMap_3866_);
lean_ctor_set(v___x_3868_, 3, v_stackMap_3867_);
lean_ctor_set_float(v___x_3868_, sizeof(void*)*4, v_startTime_3859_);
v___x_3869_ = lean_box(0);
v_sz_3870_ = lean_array_size(v_children_3857_);
v___x_3871_ = ((size_t)0ULL);
lean_inc(v_fst_3863_);
v___x_3872_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0(v_fst_3863_, v_pp_3849_, v_ctx_x3f_3851_, v_children_3857_, v_sz_3870_, v___x_3871_, v___x_3869_, v___x_3868_);
lean_dec_ref(v_children_3857_);
if (lean_ptr_tag(v___x_3872_) == 0)
{
lean_object* v_a_3873_; lean_object* v___x_3875_; uint8_t v_isShared_3876_; uint8_t v_isSharedCheck_3958_; 
v_a_3873_ = lean_ctor_get(v___x_3872_, 0);
v_isSharedCheck_3958_ = !lean_is_exclusive(v___x_3872_);
if (v_isSharedCheck_3958_ == 0)
{
v___x_3875_ = v___x_3872_;
v_isShared_3876_ = v_isSharedCheck_3958_;
goto v_resetjp_3874_;
}
else
{
lean_inc(v_a_3873_);
lean_dec(v___x_3872_);
v___x_3875_ = lean_box(0);
v_isShared_3876_ = v_isSharedCheck_3958_;
goto v_resetjp_3874_;
}
v_resetjp_3874_:
{
lean_object* v_snd_3877_; lean_object* v___x_3879_; uint8_t v_isShared_3880_; uint8_t v_isSharedCheck_3956_; 
v_snd_3877_ = lean_ctor_get(v_a_3873_, 1);
v_isSharedCheck_3956_ = !lean_is_exclusive(v_a_3873_);
if (v_isSharedCheck_3956_ == 0)
{
lean_object* v_unused_3957_; 
v_unused_3957_ = lean_ctor_get(v_a_3873_, 0);
lean_dec(v_unused_3957_);
v___x_3879_ = v_a_3873_;
v_isShared_3880_ = v_isSharedCheck_3956_;
goto v_resetjp_3878_;
}
else
{
lean_inc(v_snd_3877_);
lean_dec(v_a_3873_);
v___x_3879_ = lean_box(0);
v_isShared_3880_ = v_isSharedCheck_3956_;
goto v_resetjp_3878_;
}
v_resetjp_3878_:
{
lean_object* v_toThread_3881_; lean_object* v_samples_3882_; lean_object* v_stringMap_3883_; lean_object* v_funcMap_3884_; lean_object* v_stackMap_3885_; double v_lastTime_3886_; lean_object* v___x_3888_; uint8_t v_isShared_3889_; uint8_t v_isSharedCheck_3954_; 
v_toThread_3881_ = lean_ctor_get(v_snd_3877_, 0);
lean_inc_ref(v_toThread_3881_);
v_samples_3882_ = lean_ctor_get(v_toThread_3881_, 2);
lean_inc_ref(v_samples_3882_);
v_stringMap_3883_ = lean_ctor_get(v_snd_3877_, 1);
v_funcMap_3884_ = lean_ctor_get(v_snd_3877_, 2);
v_stackMap_3885_ = lean_ctor_get(v_snd_3877_, 3);
v_lastTime_3886_ = lean_ctor_get_float(v_snd_3877_, sizeof(void*)*4);
v_isSharedCheck_3954_ = !lean_is_exclusive(v_snd_3877_);
if (v_isSharedCheck_3954_ == 0)
{
lean_object* v_unused_3955_; 
v_unused_3955_ = lean_ctor_get(v_snd_3877_, 0);
lean_dec(v_unused_3955_);
v___x_3888_ = v_snd_3877_;
v_isShared_3889_ = v_isSharedCheck_3954_;
goto v_resetjp_3887_;
}
else
{
lean_inc(v_stackMap_3885_);
lean_inc(v_funcMap_3884_);
lean_inc(v_stringMap_3883_);
lean_dec(v_snd_3877_);
v___x_3888_ = lean_box(0);
v_isShared_3889_ = v_isSharedCheck_3954_;
goto v_resetjp_3887_;
}
v_resetjp_3887_:
{
lean_object* v_name_3890_; lean_object* v_processType_3891_; uint8_t v_isMainThread_3892_; lean_object* v_markers_3893_; lean_object* v_stackTable_3894_; lean_object* v_frameTable_3895_; lean_object* v_resourceTable_3896_; lean_object* v_nativeSymbols_3897_; lean_object* v_stringArray_3898_; lean_object* v_funcTable_3899_; lean_object* v___x_3901_; uint8_t v_isShared_3902_; uint8_t v_isSharedCheck_3952_; 
v_name_3890_ = lean_ctor_get(v_toThread_3881_, 0);
v_processType_3891_ = lean_ctor_get(v_toThread_3881_, 1);
v_isMainThread_3892_ = lean_ctor_get_uint8(v_toThread_3881_, sizeof(void*)*10);
v_markers_3893_ = lean_ctor_get(v_toThread_3881_, 3);
v_stackTable_3894_ = lean_ctor_get(v_toThread_3881_, 4);
v_frameTable_3895_ = lean_ctor_get(v_toThread_3881_, 5);
v_resourceTable_3896_ = lean_ctor_get(v_toThread_3881_, 6);
v_nativeSymbols_3897_ = lean_ctor_get(v_toThread_3881_, 7);
v_stringArray_3898_ = lean_ctor_get(v_toThread_3881_, 8);
v_funcTable_3899_ = lean_ctor_get(v_toThread_3881_, 9);
v_isSharedCheck_3952_ = !lean_is_exclusive(v_toThread_3881_);
if (v_isSharedCheck_3952_ == 0)
{
lean_object* v_unused_3953_; 
v_unused_3953_ = lean_ctor_get(v_toThread_3881_, 2);
lean_dec(v_unused_3953_);
v___x_3901_ = v_toThread_3881_;
v_isShared_3902_ = v_isSharedCheck_3952_;
goto v_resetjp_3900_;
}
else
{
lean_inc(v_funcTable_3899_);
lean_inc(v_stringArray_3898_);
lean_inc(v_nativeSymbols_3897_);
lean_inc(v_resourceTable_3896_);
lean_inc(v_frameTable_3895_);
lean_inc(v_stackTable_3894_);
lean_inc(v_markers_3893_);
lean_inc(v_processType_3891_);
lean_inc(v_name_3890_);
lean_dec(v_toThread_3881_);
v___x_3901_ = lean_box(0);
v_isShared_3902_ = v_isSharedCheck_3952_;
goto v_resetjp_3900_;
}
v_resetjp_3900_:
{
lean_object* v_stack_3903_; lean_object* v_time_3904_; lean_object* v_weight_3905_; lean_object* v_threadCPUDelta_3906_; lean_object* v_length_3907_; lean_object* v___x_3909_; uint8_t v_isShared_3910_; uint8_t v_isSharedCheck_3950_; 
v_stack_3903_ = lean_ctor_get(v_samples_3882_, 0);
v_time_3904_ = lean_ctor_get(v_samples_3882_, 1);
v_weight_3905_ = lean_ctor_get(v_samples_3882_, 2);
v_threadCPUDelta_3906_ = lean_ctor_get(v_samples_3882_, 4);
v_length_3907_ = lean_ctor_get(v_samples_3882_, 5);
v_isSharedCheck_3950_ = !lean_is_exclusive(v_samples_3882_);
if (v_isSharedCheck_3950_ == 0)
{
lean_object* v_unused_3951_; 
v_unused_3951_ = lean_ctor_get(v_samples_3882_, 3);
lean_dec(v_unused_3951_);
v___x_3909_ = v_samples_3882_;
v_isShared_3910_ = v_isSharedCheck_3950_;
goto v_resetjp_3908_;
}
else
{
lean_inc(v_length_3907_);
lean_inc(v_threadCPUDelta_3906_);
lean_inc(v_weight_3905_);
lean_inc(v_time_3904_);
lean_inc(v_stack_3903_);
lean_dec(v_samples_3882_);
v___x_3909_ = lean_box(0);
v_isShared_3910_ = v_isSharedCheck_3950_;
goto v_resetjp_3908_;
}
v_resetjp_3908_:
{
lean_object* v___x_3911_; lean_object* v___x_3912_; double v___x_3913_; double v___x_3914_; lean_object* v___x_3915_; lean_object* v___x_3916_; double v___x_3917_; lean_object* v___x_3918_; lean_object* v___x_3919_; lean_object* v___x_3920_; lean_object* v___x_3921_; double v___x_3922_; double v___x_3923_; lean_object* v___x_3924_; lean_object* v___x_3925_; lean_object* v___x_3926_; lean_object* v___x_3927_; lean_object* v___x_3928_; double v___x_3929_; double v___x_3930_; lean_object* v___x_3931_; lean_object* v___x_3932_; lean_object* v___x_3933_; lean_object* v___x_3934_; lean_object* v___x_3936_; 
lean_inc(v_fst_3863_);
v___x_3911_ = lean_array_push(v_stack_3903_, v_fst_3863_);
v___x_3912_ = lean_array_push(v___x_3911_, v_fst_3863_);
v___x_3913_ = lean_float_of_bits(4652007308841189376ULL);
v___x_3914_ = lean_float_mul(v_lastTime_3886_, v___x_3913_);
v___x_3915_ = lean_box_float(v___x_3914_);
v___x_3916_ = lean_array_push(v_time_3904_, v___x_3915_);
v___x_3917_ = lean_float_mul(v_stopTime_3860_, v___x_3913_);
v___x_3918_ = lean_box_float(v___x_3917_);
v___x_3919_ = lean_array_push(v___x_3916_, v___x_3918_);
v___x_3920_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___boxed__const__1));
v___x_3921_ = lean_array_push(v_weight_3905_, v___x_3920_);
v___x_3922_ = lean_float_sub(v_stopTime_3860_, v_lastTime_3886_);
v___x_3923_ = lean_float_mul(v___x_3922_, v___x_3913_);
v___x_3924_ = lean_box_float(v___x_3923_);
v___x_3925_ = lean_array_push(v___x_3921_, v___x_3924_);
v___x_3926_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___closed__0));
v___x_3927_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___boxed__const__1));
v___x_3928_ = lean_array_push(v_threadCPUDelta_3906_, v___x_3927_);
v___x_3929_ = lean_float_of_bits(4696837146684686336ULL);
v___x_3930_ = lean_float_mul(v___x_3922_, v___x_3929_);
v___x_3931_ = lean_box_float(v___x_3930_);
v___x_3932_ = lean_array_push(v___x_3928_, v___x_3931_);
v___x_3933_ = lean_unsigned_to_nat(2u);
v___x_3934_ = lean_nat_add(v_length_3907_, v___x_3933_);
lean_dec(v_length_3907_);
if (v_isShared_3910_ == 0)
{
lean_ctor_set(v___x_3909_, 5, v___x_3934_);
lean_ctor_set(v___x_3909_, 4, v___x_3932_);
lean_ctor_set(v___x_3909_, 3, v___x_3926_);
lean_ctor_set(v___x_3909_, 2, v___x_3925_);
lean_ctor_set(v___x_3909_, 1, v___x_3919_);
lean_ctor_set(v___x_3909_, 0, v___x_3912_);
v___x_3936_ = v___x_3909_;
goto v_reusejp_3935_;
}
else
{
lean_object* v_reuseFailAlloc_3949_; 
v_reuseFailAlloc_3949_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3949_, 0, v___x_3912_);
lean_ctor_set(v_reuseFailAlloc_3949_, 1, v___x_3919_);
lean_ctor_set(v_reuseFailAlloc_3949_, 2, v___x_3925_);
lean_ctor_set(v_reuseFailAlloc_3949_, 3, v___x_3926_);
lean_ctor_set(v_reuseFailAlloc_3949_, 4, v___x_3932_);
lean_ctor_set(v_reuseFailAlloc_3949_, 5, v___x_3934_);
v___x_3936_ = v_reuseFailAlloc_3949_;
goto v_reusejp_3935_;
}
v_reusejp_3935_:
{
lean_object* v___x_3938_; 
if (v_isShared_3902_ == 0)
{
lean_ctor_set(v___x_3901_, 2, v___x_3936_);
v___x_3938_ = v___x_3901_;
goto v_reusejp_3937_;
}
else
{
lean_object* v_reuseFailAlloc_3948_; 
v_reuseFailAlloc_3948_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_3948_, 0, v_name_3890_);
lean_ctor_set(v_reuseFailAlloc_3948_, 1, v_processType_3891_);
lean_ctor_set(v_reuseFailAlloc_3948_, 2, v___x_3936_);
lean_ctor_set(v_reuseFailAlloc_3948_, 3, v_markers_3893_);
lean_ctor_set(v_reuseFailAlloc_3948_, 4, v_stackTable_3894_);
lean_ctor_set(v_reuseFailAlloc_3948_, 5, v_frameTable_3895_);
lean_ctor_set(v_reuseFailAlloc_3948_, 6, v_resourceTable_3896_);
lean_ctor_set(v_reuseFailAlloc_3948_, 7, v_nativeSymbols_3897_);
lean_ctor_set(v_reuseFailAlloc_3948_, 8, v_stringArray_3898_);
lean_ctor_set(v_reuseFailAlloc_3948_, 9, v_funcTable_3899_);
lean_ctor_set_uint8(v_reuseFailAlloc_3948_, sizeof(void*)*10, v_isMainThread_3892_);
v___x_3938_ = v_reuseFailAlloc_3948_;
goto v_reusejp_3937_;
}
v_reusejp_3937_:
{
lean_object* v___x_3940_; 
if (v_isShared_3889_ == 0)
{
lean_ctor_set(v___x_3888_, 0, v___x_3938_);
v___x_3940_ = v___x_3888_;
goto v_reusejp_3939_;
}
else
{
lean_object* v_reuseFailAlloc_3947_; 
v_reuseFailAlloc_3947_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v_reuseFailAlloc_3947_, 0, v___x_3938_);
lean_ctor_set(v_reuseFailAlloc_3947_, 1, v_stringMap_3883_);
lean_ctor_set(v_reuseFailAlloc_3947_, 2, v_funcMap_3884_);
lean_ctor_set(v_reuseFailAlloc_3947_, 3, v_stackMap_3885_);
v___x_3940_ = v_reuseFailAlloc_3947_;
goto v_reusejp_3939_;
}
v_reusejp_3939_:
{
lean_object* v___x_3942_; 
lean_ctor_set_float(v___x_3940_, sizeof(void*)*4, v_stopTime_3860_);
if (v_isShared_3880_ == 0)
{
lean_ctor_set(v___x_3879_, 1, v___x_3940_);
lean_ctor_set(v___x_3879_, 0, v___x_3869_);
v___x_3942_ = v___x_3879_;
goto v_reusejp_3941_;
}
else
{
lean_object* v_reuseFailAlloc_3946_; 
v_reuseFailAlloc_3946_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3946_, 0, v___x_3869_);
lean_ctor_set(v_reuseFailAlloc_3946_, 1, v___x_3940_);
v___x_3942_ = v_reuseFailAlloc_3946_;
goto v_reusejp_3941_;
}
v_reusejp_3941_:
{
lean_object* v___x_3944_; 
if (v_isShared_3876_ == 0)
{
lean_ctor_set(v___x_3875_, 0, v___x_3942_);
v___x_3944_ = v___x_3875_;
goto v_reusejp_3943_;
}
else
{
lean_object* v_reuseFailAlloc_3945_; 
v_reuseFailAlloc_3945_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3945_, 0, v___x_3942_);
v___x_3944_ = v_reuseFailAlloc_3945_;
goto v_reusejp_3943_;
}
v_reusejp_3943_:
{
return v___x_3944_;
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
lean_dec(v_fst_3863_);
return v___x_3872_;
}
}
}
case 3:
{
lean_object* v_a_4138_; lean_object* v_a_4139_; lean_object* v___x_4140_; 
lean_dec(v_ctx_x3f_3851_);
v_a_4138_ = lean_ctor_get(v_a_3852_, 0);
lean_inc_ref(v_a_4138_);
v_a_4139_ = lean_ctor_get(v_a_3852_, 1);
lean_inc_ref(v_a_4139_);
lean_dec_ref_known(v_a_3852_, 2);
v___x_4140_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4140_, 0, v_a_4138_);
v_ctx_x3f_3851_ = v___x_4140_;
v_a_3852_ = v_a_4139_;
goto _start;
}
default: 
{
lean_object* v___x_4142_; lean_object* v___x_4143_; lean_object* v___x_4144_; 
lean_dec_ref(v_a_3852_);
lean_dec(v_ctx_x3f_3851_);
lean_dec(v_parentStackIdx_x3f_3850_);
v___x_4142_ = lean_box(0);
v___x_4143_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4143_, 0, v___x_4142_);
lean_ctor_set(v___x_4143_, 1, v_a_3853_);
v___x_4144_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4144_, 0, v___x_4143_);
return v___x_4144_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0(lean_object* v_fst_4145_, uint8_t v_pp_4146_, lean_object* v_ctx_x3f_4147_, lean_object* v_as_4148_, size_t v_sz_4149_, size_t v_i_4150_, lean_object* v_b_4151_, lean_object* v___y_4152_){
_start:
{
lean_object* v_a_4155_; lean_object* v_snd_4156_; uint8_t v___x_4160_; 
v___x_4160_ = lean_usize_dec_lt(v_i_4150_, v_sz_4149_);
if (v___x_4160_ == 0)
{
lean_object* v___x_4161_; lean_object* v___x_4162_; 
lean_dec(v_ctx_x3f_4147_);
lean_dec(v_fst_4145_);
v___x_4161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4161_, 0, v_b_4151_);
lean_ctor_set(v___x_4161_, 1, v___y_4152_);
v___x_4162_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4162_, 0, v___x_4161_);
return v___x_4162_;
}
else
{
lean_object* v___x_4163_; lean_object* v_a_4164_; lean_object* v___x_4165_; 
v___x_4163_ = lean_box(0);
v_a_4164_ = lean_array_uget_borrowed(v_as_4148_, v_i_4150_);
v___x_4165_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f(v_a_4164_);
if (lean_obj_tag(v___x_4165_) == 1)
{
lean_object* v_toThread_4166_; lean_object* v_samples_4167_; lean_object* v_val_4168_; lean_object* v___x_4170_; uint8_t v_isShared_4171_; uint8_t v_isSharedCheck_4247_; 
v_toThread_4166_ = lean_ctor_get(v___y_4152_, 0);
lean_inc_ref(v_toThread_4166_);
v_samples_4167_ = lean_ctor_get(v_toThread_4166_, 2);
lean_inc_ref(v_samples_4167_);
v_val_4168_ = lean_ctor_get(v___x_4165_, 0);
v_isSharedCheck_4247_ = !lean_is_exclusive(v___x_4165_);
if (v_isSharedCheck_4247_ == 0)
{
v___x_4170_ = v___x_4165_;
v_isShared_4171_ = v_isSharedCheck_4247_;
goto v_resetjp_4169_;
}
else
{
lean_inc(v_val_4168_);
lean_dec(v___x_4165_);
v___x_4170_ = lean_box(0);
v_isShared_4171_ = v_isSharedCheck_4247_;
goto v_resetjp_4169_;
}
v_resetjp_4169_:
{
lean_object* v_stringMap_4172_; lean_object* v_funcMap_4173_; lean_object* v_stackMap_4174_; double v_lastTime_4175_; lean_object* v___x_4177_; uint8_t v_isShared_4178_; uint8_t v_isSharedCheck_4245_; 
v_stringMap_4172_ = lean_ctor_get(v___y_4152_, 1);
v_funcMap_4173_ = lean_ctor_get(v___y_4152_, 2);
v_stackMap_4174_ = lean_ctor_get(v___y_4152_, 3);
v_lastTime_4175_ = lean_ctor_get_float(v___y_4152_, sizeof(void*)*4);
v_isSharedCheck_4245_ = !lean_is_exclusive(v___y_4152_);
if (v_isSharedCheck_4245_ == 0)
{
lean_object* v_unused_4246_; 
v_unused_4246_ = lean_ctor_get(v___y_4152_, 0);
lean_dec(v_unused_4246_);
v___x_4177_ = v___y_4152_;
v_isShared_4178_ = v_isSharedCheck_4245_;
goto v_resetjp_4176_;
}
else
{
lean_inc(v_stackMap_4174_);
lean_inc(v_funcMap_4173_);
lean_inc(v_stringMap_4172_);
lean_dec(v___y_4152_);
v___x_4177_ = lean_box(0);
v_isShared_4178_ = v_isSharedCheck_4245_;
goto v_resetjp_4176_;
}
v_resetjp_4176_:
{
lean_object* v_name_4179_; lean_object* v_processType_4180_; uint8_t v_isMainThread_4181_; lean_object* v_markers_4182_; lean_object* v_stackTable_4183_; lean_object* v_frameTable_4184_; lean_object* v_resourceTable_4185_; lean_object* v_nativeSymbols_4186_; lean_object* v_stringArray_4187_; lean_object* v_funcTable_4188_; lean_object* v___x_4190_; uint8_t v_isShared_4191_; uint8_t v_isSharedCheck_4243_; 
v_name_4179_ = lean_ctor_get(v_toThread_4166_, 0);
v_processType_4180_ = lean_ctor_get(v_toThread_4166_, 1);
v_isMainThread_4181_ = lean_ctor_get_uint8(v_toThread_4166_, sizeof(void*)*10);
v_markers_4182_ = lean_ctor_get(v_toThread_4166_, 3);
v_stackTable_4183_ = lean_ctor_get(v_toThread_4166_, 4);
v_frameTable_4184_ = lean_ctor_get(v_toThread_4166_, 5);
v_resourceTable_4185_ = lean_ctor_get(v_toThread_4166_, 6);
v_nativeSymbols_4186_ = lean_ctor_get(v_toThread_4166_, 7);
v_stringArray_4187_ = lean_ctor_get(v_toThread_4166_, 8);
v_funcTable_4188_ = lean_ctor_get(v_toThread_4166_, 9);
v_isSharedCheck_4243_ = !lean_is_exclusive(v_toThread_4166_);
if (v_isSharedCheck_4243_ == 0)
{
lean_object* v_unused_4244_; 
v_unused_4244_ = lean_ctor_get(v_toThread_4166_, 2);
lean_dec(v_unused_4244_);
v___x_4190_ = v_toThread_4166_;
v_isShared_4191_ = v_isSharedCheck_4243_;
goto v_resetjp_4189_;
}
else
{
lean_inc(v_funcTable_4188_);
lean_inc(v_stringArray_4187_);
lean_inc(v_nativeSymbols_4186_);
lean_inc(v_resourceTable_4185_);
lean_inc(v_frameTable_4184_);
lean_inc(v_stackTable_4183_);
lean_inc(v_markers_4182_);
lean_inc(v_processType_4180_);
lean_inc(v_name_4179_);
lean_dec(v_toThread_4166_);
v___x_4190_ = lean_box(0);
v_isShared_4191_ = v_isSharedCheck_4243_;
goto v_resetjp_4189_;
}
v_resetjp_4189_:
{
lean_object* v_stack_4192_; lean_object* v_time_4193_; lean_object* v_weight_4194_; lean_object* v_threadCPUDelta_4195_; lean_object* v_length_4196_; lean_object* v___x_4198_; uint8_t v_isShared_4199_; uint8_t v_isSharedCheck_4241_; 
v_stack_4192_ = lean_ctor_get(v_samples_4167_, 0);
v_time_4193_ = lean_ctor_get(v_samples_4167_, 1);
v_weight_4194_ = lean_ctor_get(v_samples_4167_, 2);
v_threadCPUDelta_4195_ = lean_ctor_get(v_samples_4167_, 4);
v_length_4196_ = lean_ctor_get(v_samples_4167_, 5);
v_isSharedCheck_4241_ = !lean_is_exclusive(v_samples_4167_);
if (v_isSharedCheck_4241_ == 0)
{
lean_object* v_unused_4242_; 
v_unused_4242_ = lean_ctor_get(v_samples_4167_, 3);
lean_dec(v_unused_4242_);
v___x_4198_ = v_samples_4167_;
v_isShared_4199_ = v_isSharedCheck_4241_;
goto v_resetjp_4197_;
}
else
{
lean_inc(v_length_4196_);
lean_inc(v_threadCPUDelta_4195_);
lean_inc(v_weight_4194_);
lean_inc(v_time_4193_);
lean_inc(v_stack_4192_);
lean_dec(v_samples_4167_);
v___x_4198_ = lean_box(0);
v_isShared_4199_ = v_isSharedCheck_4241_;
goto v_resetjp_4197_;
}
v_resetjp_4197_:
{
lean_object* v___x_4200_; lean_object* v___x_4201_; double v___x_4202_; double v___x_4203_; lean_object* v___x_4204_; lean_object* v___x_4205_; double v___x_4206_; double v___x_4207_; lean_object* v___x_4208_; lean_object* v___x_4209_; lean_object* v___x_4210_; lean_object* v___x_4211_; double v___x_4212_; double v___x_4213_; double v___x_4214_; lean_object* v___x_4215_; lean_object* v___x_4216_; lean_object* v___x_4217_; lean_object* v___x_4218_; lean_object* v___x_4219_; double v___x_4220_; double v___x_4221_; lean_object* v___x_4222_; lean_object* v___x_4223_; lean_object* v___x_4224_; lean_object* v___x_4225_; lean_object* v___x_4227_; 
lean_inc_n(v_fst_4145_, 2);
v___x_4200_ = lean_array_push(v_stack_4192_, v_fst_4145_);
v___x_4201_ = lean_array_push(v___x_4200_, v_fst_4145_);
v___x_4202_ = lean_float_of_bits(4652007308841189376ULL);
v___x_4203_ = lean_float_mul(v_lastTime_4175_, v___x_4202_);
v___x_4204_ = lean_box_float(v___x_4203_);
v___x_4205_ = lean_array_push(v_time_4193_, v___x_4204_);
v___x_4206_ = lean_unbox_float(v_val_4168_);
v___x_4207_ = lean_float_mul(v___x_4206_, v___x_4202_);
v___x_4208_ = lean_box_float(v___x_4207_);
v___x_4209_ = lean_array_push(v___x_4205_, v___x_4208_);
v___x_4210_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___boxed__const__1));
v___x_4211_ = lean_array_push(v_weight_4194_, v___x_4210_);
v___x_4212_ = lean_unbox_float(v_val_4168_);
lean_dec(v_val_4168_);
v___x_4213_ = lean_float_sub(v___x_4212_, v_lastTime_4175_);
v___x_4214_ = lean_float_mul(v___x_4213_, v___x_4202_);
v___x_4215_ = lean_box_float(v___x_4214_);
v___x_4216_ = lean_array_push(v___x_4211_, v___x_4215_);
v___x_4217_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___closed__0));
v___x_4218_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___boxed__const__1));
v___x_4219_ = lean_array_push(v_threadCPUDelta_4195_, v___x_4218_);
v___x_4220_ = lean_float_of_bits(4696837146684686336ULL);
v___x_4221_ = lean_float_mul(v___x_4213_, v___x_4220_);
v___x_4222_ = lean_box_float(v___x_4221_);
v___x_4223_ = lean_array_push(v___x_4219_, v___x_4222_);
v___x_4224_ = lean_unsigned_to_nat(2u);
v___x_4225_ = lean_nat_add(v_length_4196_, v___x_4224_);
lean_dec(v_length_4196_);
if (v_isShared_4199_ == 0)
{
lean_ctor_set(v___x_4198_, 5, v___x_4225_);
lean_ctor_set(v___x_4198_, 4, v___x_4223_);
lean_ctor_set(v___x_4198_, 3, v___x_4217_);
lean_ctor_set(v___x_4198_, 2, v___x_4216_);
lean_ctor_set(v___x_4198_, 1, v___x_4209_);
lean_ctor_set(v___x_4198_, 0, v___x_4201_);
v___x_4227_ = v___x_4198_;
goto v_reusejp_4226_;
}
else
{
lean_object* v_reuseFailAlloc_4240_; 
v_reuseFailAlloc_4240_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_4240_, 0, v___x_4201_);
lean_ctor_set(v_reuseFailAlloc_4240_, 1, v___x_4209_);
lean_ctor_set(v_reuseFailAlloc_4240_, 2, v___x_4216_);
lean_ctor_set(v_reuseFailAlloc_4240_, 3, v___x_4217_);
lean_ctor_set(v_reuseFailAlloc_4240_, 4, v___x_4223_);
lean_ctor_set(v_reuseFailAlloc_4240_, 5, v___x_4225_);
v___x_4227_ = v_reuseFailAlloc_4240_;
goto v_reusejp_4226_;
}
v_reusejp_4226_:
{
lean_object* v___x_4229_; 
if (v_isShared_4191_ == 0)
{
lean_ctor_set(v___x_4190_, 2, v___x_4227_);
v___x_4229_ = v___x_4190_;
goto v_reusejp_4228_;
}
else
{
lean_object* v_reuseFailAlloc_4239_; 
v_reuseFailAlloc_4239_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_4239_, 0, v_name_4179_);
lean_ctor_set(v_reuseFailAlloc_4239_, 1, v_processType_4180_);
lean_ctor_set(v_reuseFailAlloc_4239_, 2, v___x_4227_);
lean_ctor_set(v_reuseFailAlloc_4239_, 3, v_markers_4182_);
lean_ctor_set(v_reuseFailAlloc_4239_, 4, v_stackTable_4183_);
lean_ctor_set(v_reuseFailAlloc_4239_, 5, v_frameTable_4184_);
lean_ctor_set(v_reuseFailAlloc_4239_, 6, v_resourceTable_4185_);
lean_ctor_set(v_reuseFailAlloc_4239_, 7, v_nativeSymbols_4186_);
lean_ctor_set(v_reuseFailAlloc_4239_, 8, v_stringArray_4187_);
lean_ctor_set(v_reuseFailAlloc_4239_, 9, v_funcTable_4188_);
lean_ctor_set_uint8(v_reuseFailAlloc_4239_, sizeof(void*)*10, v_isMainThread_4181_);
v___x_4229_ = v_reuseFailAlloc_4239_;
goto v_reusejp_4228_;
}
v_reusejp_4228_:
{
lean_object* v___x_4231_; 
if (v_isShared_4178_ == 0)
{
lean_ctor_set(v___x_4177_, 0, v___x_4229_);
v___x_4231_ = v___x_4177_;
goto v_reusejp_4230_;
}
else
{
lean_object* v_reuseFailAlloc_4238_; 
v_reuseFailAlloc_4238_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v_reuseFailAlloc_4238_, 0, v___x_4229_);
lean_ctor_set(v_reuseFailAlloc_4238_, 1, v_stringMap_4172_);
lean_ctor_set(v_reuseFailAlloc_4238_, 2, v_funcMap_4173_);
lean_ctor_set(v_reuseFailAlloc_4238_, 3, v_stackMap_4174_);
lean_ctor_set_float(v_reuseFailAlloc_4238_, sizeof(void*)*4, v_lastTime_4175_);
v___x_4231_ = v_reuseFailAlloc_4238_;
goto v_reusejp_4230_;
}
v_reusejp_4230_:
{
lean_object* v___x_4233_; 
lean_inc(v_fst_4145_);
if (v_isShared_4171_ == 0)
{
lean_ctor_set(v___x_4170_, 0, v_fst_4145_);
v___x_4233_ = v___x_4170_;
goto v_reusejp_4232_;
}
else
{
lean_object* v_reuseFailAlloc_4237_; 
v_reuseFailAlloc_4237_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4237_, 0, v_fst_4145_);
v___x_4233_ = v_reuseFailAlloc_4237_;
goto v_reusejp_4232_;
}
v_reusejp_4232_:
{
lean_object* v___x_4234_; 
lean_inc(v_a_4164_);
lean_inc(v_ctx_x3f_4147_);
v___x_4234_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go(v_pp_4146_, v___x_4233_, v_ctx_x3f_4147_, v_a_4164_, v___x_4231_);
if (lean_ptr_tag(v___x_4234_) == 0)
{
lean_object* v_a_4235_; lean_object* v_snd_4236_; 
v_a_4235_ = lean_ctor_get(v___x_4234_, 0);
lean_inc(v_a_4235_);
lean_dec_ref_known(v___x_4234_, 1);
v_snd_4236_ = lean_ctor_get(v_a_4235_, 1);
lean_inc(v_snd_4236_);
lean_dec(v_a_4235_);
v_a_4155_ = v___x_4163_;
v_snd_4156_ = v_snd_4236_;
goto v___jp_4154_;
}
else
{
lean_dec(v_ctx_x3f_4147_);
lean_dec(v_fst_4145_);
return v___x_4234_;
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
lean_dec(v___x_4165_);
v_a_4155_ = v___x_4163_;
v_snd_4156_ = v___y_4152_;
goto v___jp_4154_;
}
}
v___jp_4154_:
{
size_t v___x_4157_; size_t v___x_4158_; 
v___x_4157_ = ((size_t)1ULL);
v___x_4158_ = lean_usize_add(v_i_4150_, v___x_4157_);
v_i_4150_ = v___x_4158_;
v_b_4151_ = v_a_4155_;
v___y_4152_ = v_snd_4156_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___boxed(lean_object* v_fst_4248_, lean_object* v_pp_4249_, lean_object* v_ctx_x3f_4250_, lean_object* v_as_4251_, lean_object* v_sz_4252_, lean_object* v_i_4253_, lean_object* v_b_4254_, lean_object* v___y_4255_, lean_object* v___y_4256_){
_start:
{
uint8_t v_pp_boxed_4257_; size_t v_sz_boxed_4258_; size_t v_i_boxed_4259_; lean_object* v_res_4260_; 
v_pp_boxed_4257_ = lean_unbox(v_pp_4249_);
v_sz_boxed_4258_ = lean_unbox_usize(v_sz_4252_);
lean_dec(v_sz_4252_);
v_i_boxed_4259_ = lean_unbox_usize(v_i_4253_);
lean_dec(v_i_4253_);
v_res_4260_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0(v_fst_4248_, v_pp_boxed_4257_, v_ctx_x3f_4250_, v_as_4251_, v_sz_boxed_4258_, v_i_boxed_4259_, v_b_4254_, v___y_4255_);
lean_dec_ref(v_as_4251_);
return v_res_4260_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___boxed(lean_object* v_pp_4261_, lean_object* v_parentStackIdx_x3f_4262_, lean_object* v_ctx_x3f_4263_, lean_object* v_a_4264_, lean_object* v_a_4265_, lean_object* v_a_4266_){
_start:
{
uint8_t v_pp_boxed_4267_; lean_object* v_res_4268_; 
v_pp_boxed_4267_ = lean_unbox(v_pp_4261_);
v_res_4268_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go(v_pp_boxed_4267_, v_parentStackIdx_x3f_4262_, v_ctx_x3f_4263_, v_a_4264_, v_a_4265_);
return v_res_4268_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1(lean_object* v_00_u03b2_4269_, lean_object* v_m_4270_, lean_object* v_a_4271_){
_start:
{
lean_object* v___x_4272_; 
v___x_4272_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1___redArg(v_m_4270_, v_a_4271_);
return v___x_4272_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1___boxed(lean_object* v_00_u03b2_4273_, lean_object* v_m_4274_, lean_object* v_a_4275_){
_start:
{
lean_object* v_res_4276_; 
v_res_4276_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1(v_00_u03b2_4273_, v_m_4274_, v_a_4275_);
lean_dec_ref(v_a_4275_);
lean_dec_ref(v_m_4274_);
return v_res_4276_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2(lean_object* v_00_u03b2_4277_, lean_object* v_m_4278_, lean_object* v_a_4279_, lean_object* v_b_4280_){
_start:
{
lean_object* v___x_4281_; 
v___x_4281_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2___redArg(v_m_4278_, v_a_4279_, v_b_4280_);
return v___x_4281_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3(lean_object* v_00_u03b2_4282_, lean_object* v_m_4283_, lean_object* v_a_4284_){
_start:
{
lean_object* v___x_4285_; 
v___x_4285_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3___redArg(v_m_4283_, v_a_4284_);
return v___x_4285_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3___boxed(lean_object* v_00_u03b2_4286_, lean_object* v_m_4287_, lean_object* v_a_4288_){
_start:
{
lean_object* v_res_4289_; 
v_res_4289_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3(v_00_u03b2_4286_, v_m_4287_, v_a_4288_);
lean_dec(v_a_4288_);
lean_dec_ref(v_m_4287_);
return v_res_4289_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4(lean_object* v_00_u03b2_4290_, lean_object* v_m_4291_, lean_object* v_a_4292_, lean_object* v_b_4293_){
_start:
{
lean_object* v___x_4294_; 
v___x_4294_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4___redArg(v_m_4291_, v_a_4292_, v_b_4293_);
return v___x_4294_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6(lean_object* v_00_u03b2_4295_, lean_object* v_m_4296_, lean_object* v_a_4297_){
_start:
{
lean_object* v___x_4298_; 
v___x_4298_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6___redArg(v_m_4296_, v_a_4297_);
return v___x_4298_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6___boxed(lean_object* v_00_u03b2_4299_, lean_object* v_m_4300_, lean_object* v_a_4301_){
_start:
{
lean_object* v_res_4302_; 
v_res_4302_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6(v_00_u03b2_4299_, v_m_4300_, v_a_4301_);
lean_dec_ref(v_a_4301_);
lean_dec_ref(v_m_4300_);
return v_res_4302_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7(lean_object* v_00_u03b2_4303_, lean_object* v_m_4304_, lean_object* v_a_4305_, lean_object* v_b_4306_){
_start:
{
lean_object* v___x_4307_; 
v___x_4307_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7___redArg(v_m_4304_, v_a_4305_, v_b_4306_);
return v___x_4307_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1(lean_object* v_00_u03b2_4308_, lean_object* v_a_4309_, lean_object* v_x_4310_){
_start:
{
lean_object* v___x_4311_; 
v___x_4311_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1___redArg(v_a_4309_, v_x_4310_);
return v___x_4311_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1___boxed(lean_object* v_00_u03b2_4312_, lean_object* v_a_4313_, lean_object* v_x_4314_){
_start:
{
lean_object* v_res_4315_; 
v_res_4315_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1(v_00_u03b2_4312_, v_a_4313_, v_x_4314_);
lean_dec(v_x_4314_);
lean_dec_ref(v_a_4313_);
return v_res_4315_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3(lean_object* v_00_u03b2_4316_, lean_object* v_a_4317_, lean_object* v_x_4318_){
_start:
{
uint8_t v___x_4319_; 
v___x_4319_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3___redArg(v_a_4317_, v_x_4318_);
return v___x_4319_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3___boxed(lean_object* v_00_u03b2_4320_, lean_object* v_a_4321_, lean_object* v_x_4322_){
_start:
{
uint8_t v_res_4323_; lean_object* v_r_4324_; 
v_res_4323_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3(v_00_u03b2_4320_, v_a_4321_, v_x_4322_);
lean_dec(v_x_4322_);
lean_dec_ref(v_a_4321_);
v_r_4324_ = lean_box(v_res_4323_);
return v_r_4324_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4(lean_object* v_00_u03b2_4325_, lean_object* v_data_4326_){
_start:
{
lean_object* v___x_4327_; 
v___x_4327_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4___redArg(v_data_4326_);
return v___x_4327_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__5(lean_object* v_00_u03b2_4328_, lean_object* v_a_4329_, lean_object* v_b_4330_, lean_object* v_x_4331_){
_start:
{
lean_object* v___x_4332_; 
v___x_4332_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__5___redArg(v_a_4329_, v_b_4330_, v_x_4331_);
return v___x_4332_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7(lean_object* v_00_u03b2_4333_, lean_object* v_a_4334_, lean_object* v_x_4335_){
_start:
{
lean_object* v___x_4336_; 
v___x_4336_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7___redArg(v_a_4334_, v_x_4335_);
return v___x_4336_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7___boxed(lean_object* v_00_u03b2_4337_, lean_object* v_a_4338_, lean_object* v_x_4339_){
_start:
{
lean_object* v_res_4340_; 
v_res_4340_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7(v_00_u03b2_4337_, v_a_4338_, v_x_4339_);
lean_dec(v_x_4339_);
lean_dec(v_a_4338_);
return v_res_4340_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9(lean_object* v_00_u03b2_4341_, lean_object* v_a_4342_, lean_object* v_x_4343_){
_start:
{
uint8_t v___x_4344_; 
v___x_4344_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9___redArg(v_a_4342_, v_x_4343_);
return v___x_4344_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9___boxed(lean_object* v_00_u03b2_4345_, lean_object* v_a_4346_, lean_object* v_x_4347_){
_start:
{
uint8_t v_res_4348_; lean_object* v_r_4349_; 
v_res_4348_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9(v_00_u03b2_4345_, v_a_4346_, v_x_4347_);
lean_dec(v_x_4347_);
lean_dec(v_a_4346_);
v_r_4349_ = lean_box(v_res_4348_);
return v_r_4349_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10(lean_object* v_00_u03b2_4350_, lean_object* v_data_4351_){
_start:
{
lean_object* v___x_4352_; 
v___x_4352_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10___redArg(v_data_4351_);
return v___x_4352_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__11(lean_object* v_00_u03b2_4353_, lean_object* v_a_4354_, lean_object* v_b_4355_, lean_object* v_x_4356_){
_start:
{
lean_object* v___x_4357_; 
v___x_4357_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__11___redArg(v_a_4354_, v_b_4355_, v_x_4356_);
return v___x_4357_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14(lean_object* v_00_u03b2_4358_, lean_object* v_a_4359_, lean_object* v_x_4360_){
_start:
{
lean_object* v___x_4361_; 
v___x_4361_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14___redArg(v_a_4359_, v_x_4360_);
return v___x_4361_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14___boxed(lean_object* v_00_u03b2_4362_, lean_object* v_a_4363_, lean_object* v_x_4364_){
_start:
{
lean_object* v_res_4365_; 
v_res_4365_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14(v_00_u03b2_4362_, v_a_4363_, v_x_4364_);
lean_dec(v_x_4364_);
lean_dec_ref(v_a_4363_);
return v_res_4365_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16(lean_object* v_00_u03b2_4366_, lean_object* v_a_4367_, lean_object* v_x_4368_){
_start:
{
uint8_t v___x_4369_; 
v___x_4369_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16___redArg(v_a_4367_, v_x_4368_);
return v___x_4369_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16___boxed(lean_object* v_00_u03b2_4370_, lean_object* v_a_4371_, lean_object* v_x_4372_){
_start:
{
uint8_t v_res_4373_; lean_object* v_r_4374_; 
v_res_4373_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16(v_00_u03b2_4370_, v_a_4371_, v_x_4372_);
lean_dec(v_x_4372_);
lean_dec_ref(v_a_4371_);
v_r_4374_ = lean_box(v_res_4373_);
return v_r_4374_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17(lean_object* v_00_u03b2_4375_, lean_object* v_data_4376_){
_start:
{
lean_object* v___x_4377_; 
v___x_4377_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17___redArg(v_data_4376_);
return v___x_4377_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__18(lean_object* v_00_u03b2_4378_, lean_object* v_a_4379_, lean_object* v_b_4380_, lean_object* v_x_4381_){
_start:
{
lean_object* v___x_4382_; 
v___x_4382_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__18___redArg(v_a_4379_, v_b_4380_, v_x_4381_);
return v___x_4382_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6(lean_object* v_00_u03b2_4383_, lean_object* v_i_4384_, lean_object* v_source_4385_, lean_object* v_target_4386_){
_start:
{
lean_object* v___x_4387_; 
v___x_4387_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6___redArg(v_i_4384_, v_source_4385_, v_target_4386_);
return v___x_4387_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13(lean_object* v_00_u03b2_4388_, lean_object* v_i_4389_, lean_object* v_source_4390_, lean_object* v_target_4391_){
_start:
{
lean_object* v___x_4392_; 
v___x_4392_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13___redArg(v_i_4389_, v_source_4390_, v_target_4391_);
return v___x_4392_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21(lean_object* v_00_u03b2_4393_, lean_object* v_i_4394_, lean_object* v_source_4395_, lean_object* v_target_4396_){
_start:
{
lean_object* v___x_4397_; 
v___x_4397_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21___redArg(v_i_4394_, v_source_4395_, v_target_4396_);
return v___x_4397_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6_spec__12(lean_object* v_00_u03b2_4398_, lean_object* v_x_4399_, lean_object* v_x_4400_){
_start:
{
lean_object* v___x_4401_; 
v___x_4401_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6_spec__12___redArg(v_x_4399_, v_x_4400_);
return v___x_4401_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13_spec__18(lean_object* v_00_u03b2_4402_, lean_object* v_x_4403_, lean_object* v_x_4404_){
_start:
{
lean_object* v___x_4405_; 
v___x_4405_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13_spec__18___redArg(v_x_4403_, v_x_4404_);
return v___x_4405_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21_spec__24(lean_object* v_00_u03b2_4406_, lean_object* v_x_4407_, lean_object* v_x_4408_){
_start:
{
lean_object* v___x_4409_; 
v___x_4409_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21_spec__24___redArg(v_x_4407_, v_x_4408_);
return v___x_4409_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace(uint8_t v_pp_4410_, lean_object* v_thread_4411_, lean_object* v_trace_4412_){
_start:
{
lean_object* v___x_4414_; lean_object* v___x_4415_; 
v___x_4414_ = lean_box(0);
v___x_4415_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go(v_pp_4410_, v___x_4414_, v___x_4414_, v_trace_4412_, v_thread_4411_);
if (lean_ptr_tag(v___x_4415_) == 0)
{
lean_object* v_a_4416_; lean_object* v___x_4418_; uint8_t v_isShared_4419_; uint8_t v_isSharedCheck_4424_; 
v_a_4416_ = lean_ctor_get(v___x_4415_, 0);
v_isSharedCheck_4424_ = !lean_is_exclusive(v___x_4415_);
if (v_isSharedCheck_4424_ == 0)
{
v___x_4418_ = v___x_4415_;
v_isShared_4419_ = v_isSharedCheck_4424_;
goto v_resetjp_4417_;
}
else
{
lean_inc(v_a_4416_);
lean_dec(v___x_4415_);
v___x_4418_ = lean_box(0);
v_isShared_4419_ = v_isSharedCheck_4424_;
goto v_resetjp_4417_;
}
v_resetjp_4417_:
{
lean_object* v_snd_4420_; lean_object* v___x_4422_; 
v_snd_4420_ = lean_ctor_get(v_a_4416_, 1);
lean_inc(v_snd_4420_);
lean_dec(v_a_4416_);
if (v_isShared_4419_ == 0)
{
lean_ctor_set(v___x_4418_, 0, v_snd_4420_);
v___x_4422_ = v___x_4418_;
goto v_reusejp_4421_;
}
else
{
lean_object* v_reuseFailAlloc_4423_; 
v_reuseFailAlloc_4423_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4423_, 0, v_snd_4420_);
v___x_4422_ = v_reuseFailAlloc_4423_;
goto v_reusejp_4421_;
}
v_reusejp_4421_:
{
return v___x_4422_;
}
}
}
else
{
lean_object* v_a_4425_; lean_object* v___x_4427_; uint8_t v_isShared_4428_; uint8_t v_isSharedCheck_4432_; 
v_a_4425_ = lean_ctor_get(v___x_4415_, 0);
v_isSharedCheck_4432_ = !lean_is_exclusive(v___x_4415_);
if (v_isSharedCheck_4432_ == 0)
{
v___x_4427_ = v___x_4415_;
v_isShared_4428_ = v_isSharedCheck_4432_;
goto v_resetjp_4426_;
}
else
{
lean_inc(v_a_4425_);
lean_dec(v___x_4415_);
v___x_4427_ = lean_box(0);
v_isShared_4428_ = v_isSharedCheck_4432_;
goto v_resetjp_4426_;
}
v_resetjp_4426_:
{
lean_object* v___x_4430_; 
if (v_isShared_4428_ == 0)
{
v___x_4430_ = v___x_4427_;
goto v_reusejp_4429_;
}
else
{
lean_object* v_reuseFailAlloc_4431_; 
v_reuseFailAlloc_4431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4431_, 0, v_a_4425_);
v___x_4430_ = v_reuseFailAlloc_4431_;
goto v_reusejp_4429_;
}
v_reusejp_4429_:
{
return v___x_4430_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace___boxed(lean_object* v_pp_4433_, lean_object* v_thread_4434_, lean_object* v_trace_4435_, lean_object* v_a_4436_){
_start:
{
uint8_t v_pp_boxed_4437_; lean_object* v_res_4438_; 
v_pp_boxed_4437_ = lean_unbox(v_pp_4433_);
v_res_4438_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace(v_pp_boxed_4437_, v_thread_4434_, v_trace_4435_);
return v_res_4438_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_Thread_new(lean_object* v_name_4458_){
_start:
{
lean_object* v___x_4459_; uint8_t v___x_4460_; lean_object* v___x_4461_; lean_object* v___x_4462_; lean_object* v___x_4463_; lean_object* v___x_4464_; lean_object* v___x_4465_; lean_object* v___x_4466_; lean_object* v___x_4467_; lean_object* v___x_4468_; 
v___x_4459_ = ((lean_object*)(l_Lean_Firefox_Thread_new___closed__0));
v___x_4460_ = 1;
v___x_4461_ = ((lean_object*)(l_Lean_Firefox_Thread_new___closed__1));
v___x_4462_ = ((lean_object*)(l_Lean_Firefox_Thread_new___closed__2));
v___x_4463_ = ((lean_object*)(l_Lean_Firefox_Thread_new___closed__3));
v___x_4464_ = ((lean_object*)(l_Lean_Firefox_Thread_new___closed__4));
v___x_4465_ = ((lean_object*)(l_Lean_Firefox_instInhabitedFrameTable_default));
v___x_4466_ = ((lean_object*)(l_Lean_Firefox_Thread_new___closed__5));
v___x_4467_ = ((lean_object*)(l_Lean_Firefox_Thread_new___closed__6));
v___x_4468_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v___x_4468_, 0, v_name_4458_);
lean_ctor_set(v___x_4468_, 1, v___x_4459_);
lean_ctor_set(v___x_4468_, 2, v___x_4462_);
lean_ctor_set(v___x_4468_, 3, v___x_4463_);
lean_ctor_set(v___x_4468_, 4, v___x_4464_);
lean_ctor_set(v___x_4468_, 5, v___x_4465_);
lean_ctor_set(v___x_4468_, 6, v___x_4466_);
lean_ctor_set(v___x_4468_, 7, v___x_4466_);
lean_ctor_set(v___x_4468_, 8, v___x_4461_);
lean_ctor_set(v___x_4468_, 9, v___x_4467_);
lean_ctor_set_uint8(v___x_4468_, sizeof(void*)*10, v___x_4460_);
return v___x_4468_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Firefox_Profile_export_spec__1(lean_object* v_opts_4469_, lean_object* v_opt_4470_){
_start:
{
lean_object* v_name_4471_; lean_object* v_defValue_4472_; lean_object* v_map_4473_; lean_object* v___x_4474_; 
v_name_4471_ = lean_ctor_get(v_opt_4470_, 0);
v_defValue_4472_ = lean_ctor_get(v_opt_4470_, 1);
v_map_4473_ = lean_ctor_get(v_opts_4469_, 0);
v___x_4474_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_4473_, v_name_4471_);
if (!lean_is_scalar(v___x_4474_))
{
lean_object* v_val_4476_; 
v_val_4476_ = lean_ctor_get(v___x_4474_, 0);
lean_inc(v_val_4476_);
lean_dec_ref_known(v___x_4474_, 1);
if (lean_obj_tag(v_val_4476_) == 1)
{
uint8_t v_v_4477_; 
v_v_4477_ = lean_ctor_get_uint8(v_val_4476_, 0);
lean_dec_ref_known(v_val_4476_, 0);
return v_v_4477_;
}
else
{
uint8_t v___x_4478_; 
lean_dec(v_val_4476_);
v___x_4478_ = lean_unbox(v_defValue_4472_);
return v___x_4478_;
}
}
else
{
uint8_t v___x_4475_; 
v___x_4475_ = lean_unbox(v_defValue_4472_);
return v___x_4475_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Firefox_Profile_export_spec__1___boxed(lean_object* v_opts_4479_, lean_object* v_opt_4480_){
_start:
{
uint8_t v_res_4481_; lean_object* v_r_4482_; 
v_res_4481_ = l_Lean_Option_get___at___00Lean_Firefox_Profile_export_spec__1(v_opts_4479_, v_opt_4480_);
lean_dec_ref(v_opt_4480_);
lean_dec_ref(v_opts_4479_);
v_r_4482_ = lean_box(v_res_4481_);
return v_r_4482_;
}
}
LEAN_EXPORT uint64_t l_Lean_Firefox_Profile_export___lam__0(lean_object* v_x_4483_){
_start:
{
uint64_t v_tid_4484_; 
v_tid_4484_ = lean_ctor_get_uint64(v_x_4483_, sizeof(void*)*1);
return v_tid_4484_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_Profile_export___lam__0___boxed(lean_object* v_x_4485_){
_start:
{
uint64_t v_res_4486_; lean_object* v_r_4487_; 
v_res_4486_ = l_Lean_Firefox_Profile_export___lam__0(v_x_4485_);
lean_dec_ref(v_x_4485_);
v_r_4487_ = lean_box_uint64(v_res_4486_);
return v_r_4487_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__4(lean_object* v_as_4488_, size_t v_i_4489_, size_t v_stop_4490_, lean_object* v_b_4491_){
_start:
{
uint8_t v___x_4492_; 
v___x_4492_ = lean_usize_dec_eq(v_i_4489_, v_stop_4490_);
if (v___x_4492_ == 0)
{
lean_object* v___x_4493_; lean_object* v___x_4494_; size_t v___x_4495_; size_t v___x_4496_; 
v___x_4493_ = lean_array_uget_borrowed(v_as_4488_, v_i_4489_);
v___x_4494_ = l_Array_append___redArg(v_b_4491_, v___x_4493_);
v___x_4495_ = ((size_t)1ULL);
v___x_4496_ = lean_usize_add(v_i_4489_, v___x_4495_);
v_i_4489_ = v___x_4496_;
v_b_4491_ = v___x_4494_;
goto _start;
}
else
{
return v_b_4491_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__4___boxed(lean_object* v_as_4498_, lean_object* v_i_4499_, lean_object* v_stop_4500_, lean_object* v_b_4501_){
_start:
{
size_t v_i_boxed_4502_; size_t v_stop_boxed_4503_; lean_object* v_res_4504_; 
v_i_boxed_4502_ = lean_unbox_usize(v_i_4499_);
lean_dec(v_i_4499_);
v_stop_boxed_4503_ = lean_unbox_usize(v_stop_4500_);
lean_dec(v_stop_4500_);
v_res_4504_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__4(v_as_4498_, v_i_boxed_4502_, v_stop_boxed_4503_, v_b_4501_);
lean_dec_ref(v_as_4498_);
return v_res_4504_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Firefox_Profile_export_spec__2(lean_object* v_opts_4505_, lean_object* v_as_4506_, size_t v_sz_4507_, size_t v_i_4508_, lean_object* v_b_4509_){
_start:
{
uint8_t v___x_4511_; 
v___x_4511_ = lean_usize_dec_lt(v_i_4508_, v_sz_4507_);
if (v___x_4511_ == 0)
{
lean_object* v___x_4512_; 
v___x_4512_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4512_, 0, v_b_4509_);
return v___x_4512_;
}
else
{
lean_object* v_toThread_4513_; lean_object* v_stringMap_4514_; lean_object* v_funcMap_4515_; lean_object* v_stackMap_4516_; double v_lastTime_4517_; lean_object* v_a_4518_; lean_object* v_thread_4520_; double v___x_4528_; uint8_t v___x_4529_; 
v_toThread_4513_ = lean_ctor_get(v_b_4509_, 0);
lean_inc_ref(v_toThread_4513_);
v_stringMap_4514_ = lean_ctor_get(v_b_4509_, 1);
v_funcMap_4515_ = lean_ctor_get(v_b_4509_, 2);
v_stackMap_4516_ = lean_ctor_get(v_b_4509_, 3);
v_lastTime_4517_ = lean_ctor_get_float(v_b_4509_, sizeof(void*)*4);
v_a_4518_ = lean_array_uget_borrowed(v_as_4506_, v_i_4508_);
v___x_4528_ = lean_float_of_bits(0ULL);
v___x_4529_ = lean_float_decLt(v___x_4528_, v_lastTime_4517_);
if (v___x_4529_ == 0)
{
lean_dec_ref(v_toThread_4513_);
v_thread_4520_ = v_b_4509_;
goto v___jp_4519_;
}
else
{
lean_object* v___x_4530_; 
v___x_4530_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f(v_a_4518_);
if (lean_obj_tag(v___x_4530_) == 1)
{
lean_object* v___x_4532_; uint8_t v_isShared_4533_; uint8_t v_isSharedCheck_4592_; 
lean_inc_ref(v_stackMap_4516_);
lean_inc_ref(v_funcMap_4515_);
lean_inc_ref(v_stringMap_4514_);
v_isSharedCheck_4592_ = !lean_is_exclusive(v_b_4509_);
if (v_isSharedCheck_4592_ == 0)
{
lean_object* v_unused_4593_; lean_object* v_unused_4594_; lean_object* v_unused_4595_; lean_object* v_unused_4596_; 
v_unused_4593_ = lean_ctor_get(v_b_4509_, 3);
lean_dec(v_unused_4593_);
v_unused_4594_ = lean_ctor_get(v_b_4509_, 2);
lean_dec(v_unused_4594_);
v_unused_4595_ = lean_ctor_get(v_b_4509_, 1);
lean_dec(v_unused_4595_);
v_unused_4596_ = lean_ctor_get(v_b_4509_, 0);
lean_dec(v_unused_4596_);
v___x_4532_ = v_b_4509_;
v_isShared_4533_ = v_isSharedCheck_4592_;
goto v_resetjp_4531_;
}
else
{
lean_dec(v_b_4509_);
v___x_4532_ = lean_box(0);
v_isShared_4533_ = v_isSharedCheck_4592_;
goto v_resetjp_4531_;
}
v_resetjp_4531_:
{
lean_object* v_samples_4534_; lean_object* v_val_4535_; lean_object* v_name_4536_; lean_object* v_processType_4537_; uint8_t v_isMainThread_4538_; lean_object* v_markers_4539_; lean_object* v_stackTable_4540_; lean_object* v_frameTable_4541_; lean_object* v_resourceTable_4542_; lean_object* v_nativeSymbols_4543_; lean_object* v_stringArray_4544_; lean_object* v_funcTable_4545_; lean_object* v___x_4547_; uint8_t v_isShared_4548_; uint8_t v_isSharedCheck_4590_; 
v_samples_4534_ = lean_ctor_get(v_toThread_4513_, 2);
lean_inc_ref(v_samples_4534_);
v_val_4535_ = lean_ctor_get(v___x_4530_, 0);
lean_inc(v_val_4535_);
lean_dec_ref_known(v___x_4530_, 1);
v_name_4536_ = lean_ctor_get(v_toThread_4513_, 0);
v_processType_4537_ = lean_ctor_get(v_toThread_4513_, 1);
v_isMainThread_4538_ = lean_ctor_get_uint8(v_toThread_4513_, sizeof(void*)*10);
v_markers_4539_ = lean_ctor_get(v_toThread_4513_, 3);
v_stackTable_4540_ = lean_ctor_get(v_toThread_4513_, 4);
v_frameTable_4541_ = lean_ctor_get(v_toThread_4513_, 5);
v_resourceTable_4542_ = lean_ctor_get(v_toThread_4513_, 6);
v_nativeSymbols_4543_ = lean_ctor_get(v_toThread_4513_, 7);
v_stringArray_4544_ = lean_ctor_get(v_toThread_4513_, 8);
v_funcTable_4545_ = lean_ctor_get(v_toThread_4513_, 9);
v_isSharedCheck_4590_ = !lean_is_exclusive(v_toThread_4513_);
if (v_isSharedCheck_4590_ == 0)
{
lean_object* v_unused_4591_; 
v_unused_4591_ = lean_ctor_get(v_toThread_4513_, 2);
lean_dec(v_unused_4591_);
v___x_4547_ = v_toThread_4513_;
v_isShared_4548_ = v_isSharedCheck_4590_;
goto v_resetjp_4546_;
}
else
{
lean_inc(v_funcTable_4545_);
lean_inc(v_stringArray_4544_);
lean_inc(v_nativeSymbols_4543_);
lean_inc(v_resourceTable_4542_);
lean_inc(v_frameTable_4541_);
lean_inc(v_stackTable_4540_);
lean_inc(v_markers_4539_);
lean_inc(v_processType_4537_);
lean_inc(v_name_4536_);
lean_dec(v_toThread_4513_);
v___x_4547_ = lean_box(0);
v_isShared_4548_ = v_isSharedCheck_4590_;
goto v_resetjp_4546_;
}
v_resetjp_4546_:
{
lean_object* v_stack_4549_; lean_object* v_time_4550_; lean_object* v_weight_4551_; lean_object* v_threadCPUDelta_4552_; lean_object* v_length_4553_; lean_object* v___x_4555_; uint8_t v_isShared_4556_; uint8_t v_isSharedCheck_4588_; 
v_stack_4549_ = lean_ctor_get(v_samples_4534_, 0);
v_time_4550_ = lean_ctor_get(v_samples_4534_, 1);
v_weight_4551_ = lean_ctor_get(v_samples_4534_, 2);
v_threadCPUDelta_4552_ = lean_ctor_get(v_samples_4534_, 4);
v_length_4553_ = lean_ctor_get(v_samples_4534_, 5);
v_isSharedCheck_4588_ = !lean_is_exclusive(v_samples_4534_);
if (v_isSharedCheck_4588_ == 0)
{
lean_object* v_unused_4589_; 
v_unused_4589_ = lean_ctor_get(v_samples_4534_, 3);
lean_dec(v_unused_4589_);
v___x_4555_ = v_samples_4534_;
v_isShared_4556_ = v_isSharedCheck_4588_;
goto v_resetjp_4554_;
}
else
{
lean_inc(v_length_4553_);
lean_inc(v_threadCPUDelta_4552_);
lean_inc(v_weight_4551_);
lean_inc(v_time_4550_);
lean_inc(v_stack_4549_);
lean_dec(v_samples_4534_);
v___x_4555_ = lean_box(0);
v_isShared_4556_ = v_isSharedCheck_4588_;
goto v_resetjp_4554_;
}
v_resetjp_4554_:
{
lean_object* v___x_4557_; lean_object* v___x_4558_; lean_object* v___x_4559_; double v___x_4560_; double v___x_4561_; lean_object* v___x_4562_; lean_object* v___x_4563_; double v___x_4564_; double v___x_4565_; lean_object* v___x_4566_; lean_object* v___x_4567_; lean_object* v___x_4568_; lean_object* v___x_4569_; lean_object* v___x_4570_; lean_object* v___x_4571_; lean_object* v___x_4572_; lean_object* v___x_4573_; lean_object* v___x_4574_; lean_object* v___x_4575_; lean_object* v___x_4576_; lean_object* v___x_4577_; lean_object* v___x_4578_; lean_object* v___x_4580_; 
v___x_4557_ = lean_unsigned_to_nat(0u);
v___x_4558_ = lean_array_push(v_stack_4549_, v___x_4557_);
v___x_4559_ = lean_array_push(v___x_4558_, v___x_4557_);
v___x_4560_ = lean_float_of_bits(4652007308841189376ULL);
v___x_4561_ = lean_float_mul(v_lastTime_4517_, v___x_4560_);
v___x_4562_ = lean_box_float(v___x_4561_);
v___x_4563_ = lean_array_push(v_time_4550_, v___x_4562_);
v___x_4564_ = lean_unbox_float(v_val_4535_);
lean_dec(v_val_4535_);
v___x_4565_ = lean_float_mul(v___x_4564_, v___x_4560_);
v___x_4566_ = lean_box_float(v___x_4565_);
v___x_4567_ = lean_array_push(v___x_4563_, v___x_4566_);
v___x_4568_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___boxed__const__1));
v___x_4569_ = lean_array_push(v_weight_4551_, v___x_4568_);
v___x_4570_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___boxed__const__1));
v___x_4571_ = lean_array_push(v___x_4569_, v___x_4570_);
v___x_4572_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___closed__0));
v___x_4573_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___boxed__const__1));
v___x_4574_ = lean_array_push(v_threadCPUDelta_4552_, v___x_4573_);
v___x_4575_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___boxed__const__1));
v___x_4576_ = lean_array_push(v___x_4574_, v___x_4575_);
v___x_4577_ = lean_unsigned_to_nat(2u);
v___x_4578_ = lean_nat_add(v_length_4553_, v___x_4577_);
lean_dec(v_length_4553_);
if (v_isShared_4556_ == 0)
{
lean_ctor_set(v___x_4555_, 5, v___x_4578_);
lean_ctor_set(v___x_4555_, 4, v___x_4576_);
lean_ctor_set(v___x_4555_, 3, v___x_4572_);
lean_ctor_set(v___x_4555_, 2, v___x_4571_);
lean_ctor_set(v___x_4555_, 1, v___x_4567_);
lean_ctor_set(v___x_4555_, 0, v___x_4559_);
v___x_4580_ = v___x_4555_;
goto v_reusejp_4579_;
}
else
{
lean_object* v_reuseFailAlloc_4587_; 
v_reuseFailAlloc_4587_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_4587_, 0, v___x_4559_);
lean_ctor_set(v_reuseFailAlloc_4587_, 1, v___x_4567_);
lean_ctor_set(v_reuseFailAlloc_4587_, 2, v___x_4571_);
lean_ctor_set(v_reuseFailAlloc_4587_, 3, v___x_4572_);
lean_ctor_set(v_reuseFailAlloc_4587_, 4, v___x_4576_);
lean_ctor_set(v_reuseFailAlloc_4587_, 5, v___x_4578_);
v___x_4580_ = v_reuseFailAlloc_4587_;
goto v_reusejp_4579_;
}
v_reusejp_4579_:
{
lean_object* v___x_4582_; 
if (v_isShared_4548_ == 0)
{
lean_ctor_set(v___x_4547_, 2, v___x_4580_);
v___x_4582_ = v___x_4547_;
goto v_reusejp_4581_;
}
else
{
lean_object* v_reuseFailAlloc_4586_; 
v_reuseFailAlloc_4586_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_4586_, 0, v_name_4536_);
lean_ctor_set(v_reuseFailAlloc_4586_, 1, v_processType_4537_);
lean_ctor_set(v_reuseFailAlloc_4586_, 2, v___x_4580_);
lean_ctor_set(v_reuseFailAlloc_4586_, 3, v_markers_4539_);
lean_ctor_set(v_reuseFailAlloc_4586_, 4, v_stackTable_4540_);
lean_ctor_set(v_reuseFailAlloc_4586_, 5, v_frameTable_4541_);
lean_ctor_set(v_reuseFailAlloc_4586_, 6, v_resourceTable_4542_);
lean_ctor_set(v_reuseFailAlloc_4586_, 7, v_nativeSymbols_4543_);
lean_ctor_set(v_reuseFailAlloc_4586_, 8, v_stringArray_4544_);
lean_ctor_set(v_reuseFailAlloc_4586_, 9, v_funcTable_4545_);
lean_ctor_set_uint8(v_reuseFailAlloc_4586_, sizeof(void*)*10, v_isMainThread_4538_);
v___x_4582_ = v_reuseFailAlloc_4586_;
goto v_reusejp_4581_;
}
v_reusejp_4581_:
{
lean_object* v___x_4584_; 
if (v_isShared_4533_ == 0)
{
lean_ctor_set(v___x_4532_, 0, v___x_4582_);
v___x_4584_ = v___x_4532_;
goto v_reusejp_4583_;
}
else
{
lean_object* v_reuseFailAlloc_4585_; 
v_reuseFailAlloc_4585_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v_reuseFailAlloc_4585_, 0, v___x_4582_);
lean_ctor_set(v_reuseFailAlloc_4585_, 1, v_stringMap_4514_);
lean_ctor_set(v_reuseFailAlloc_4585_, 2, v_funcMap_4515_);
lean_ctor_set(v_reuseFailAlloc_4585_, 3, v_stackMap_4516_);
lean_ctor_set_float(v_reuseFailAlloc_4585_, sizeof(void*)*4, v_lastTime_4517_);
v___x_4584_ = v_reuseFailAlloc_4585_;
goto v_reusejp_4583_;
}
v_reusejp_4583_:
{
v_thread_4520_ = v___x_4584_;
goto v___jp_4519_;
}
}
}
}
}
}
}
else
{
lean_dec(v___x_4530_);
lean_dec_ref(v_toThread_4513_);
v_thread_4520_ = v_b_4509_;
goto v___jp_4519_;
}
}
v___jp_4519_:
{
lean_object* v___x_4521_; uint8_t v___x_4522_; lean_object* v___x_4523_; 
v___x_4521_ = l_Lean_trace_profiler_output_pp;
v___x_4522_ = l_Lean_Option_get___at___00Lean_Firefox_Profile_export_spec__1(v_opts_4505_, v___x_4521_);
lean_inc(v_a_4518_);
v___x_4523_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace(v___x_4522_, v_thread_4520_, v_a_4518_);
if (lean_ptr_tag(v___x_4523_) == 0)
{
lean_object* v_a_4524_; size_t v___x_4525_; size_t v___x_4526_; 
v_a_4524_ = lean_ctor_get(v___x_4523_, 0);
lean_inc(v_a_4524_);
lean_dec_ref_known(v___x_4523_, 1);
v___x_4525_ = ((size_t)1ULL);
v___x_4526_ = lean_usize_add(v_i_4508_, v___x_4525_);
v_i_4508_ = v___x_4526_;
v_b_4509_ = v_a_4524_;
goto _start;
}
else
{
return v___x_4523_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Firefox_Profile_export_spec__2___boxed(lean_object* v_opts_4597_, lean_object* v_as_4598_, lean_object* v_sz_4599_, lean_object* v_i_4600_, lean_object* v_b_4601_, lean_object* v___y_4602_){
_start:
{
size_t v_sz_boxed_4603_; size_t v_i_boxed_4604_; lean_object* v_res_4605_; 
v_sz_boxed_4603_ = lean_unbox_usize(v_sz_4599_);
lean_dec(v_sz_4599_);
v_i_boxed_4604_ = lean_unbox_usize(v_i_4600_);
lean_dec(v_i_4600_);
v_res_4605_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Firefox_Profile_export_spec__2(v_opts_4597_, v_as_4598_, v_sz_boxed_4603_, v_i_boxed_4604_, v_b_4601_);
lean_dec_ref(v_as_4598_);
lean_dec_ref(v_opts_4597_);
return v_res_4605_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__5(size_t v_sz_4606_, size_t v_i_4607_, lean_object* v_bs_4608_){
_start:
{
uint8_t v___x_4609_; 
v___x_4609_ = lean_usize_dec_lt(v_i_4607_, v_sz_4606_);
if (v___x_4609_ == 0)
{
return v_bs_4608_;
}
else
{
lean_object* v_v_4610_; lean_object* v_traces_4611_; lean_object* v___x_4612_; lean_object* v_bs_x27_4613_; lean_object* v___x_4614_; size_t v___x_4615_; size_t v___x_4616_; lean_object* v___x_4617_; 
v_v_4610_ = lean_array_uget_borrowed(v_bs_4608_, v_i_4607_);
v_traces_4611_ = lean_ctor_get(v_v_4610_, 0);
lean_inc_ref(v_traces_4611_);
v___x_4612_ = lean_unsigned_to_nat(0u);
v_bs_x27_4613_ = lean_array_uset(v_bs_4608_, v_i_4607_, v___x_4612_);
v___x_4614_ = l_Lean_PersistentArray_toArray___redArg(v_traces_4611_);
lean_dec_ref(v_traces_4611_);
v___x_4615_ = ((size_t)1ULL);
v___x_4616_ = lean_usize_add(v_i_4607_, v___x_4615_);
v___x_4617_ = lean_array_uset(v_bs_x27_4613_, v_i_4607_, v___x_4614_);
v_i_4607_ = v___x_4616_;
v_bs_4608_ = v___x_4617_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__5___boxed(lean_object* v_sz_4619_, lean_object* v_i_4620_, lean_object* v_bs_4621_){
_start:
{
size_t v_sz_boxed_4622_; size_t v_i_boxed_4623_; lean_object* v_res_4624_; 
v_sz_boxed_4622_ = lean_unbox_usize(v_sz_4619_);
lean_dec(v_sz_4619_);
v_i_boxed_4623_ = lean_unbox_usize(v_i_4620_);
lean_dec(v_i_4620_);
v_res_4624_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__5(v_sz_boxed_4622_, v_i_boxed_4623_, v_bs_4621_);
return v_res_4624_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__1(lean_object* v___f_4625_, lean_object* v_tr1_4626_, lean_object* v_tr2_4627_){
_start:
{
lean_object* v___x_4628_; lean_object* v___x_4629_; double v___x_4630_; double v___x_4631_; uint8_t v___x_4632_; 
lean_inc_ref(v___f_4625_);
v___x_4628_ = lean_apply_1(v___f_4625_, v_tr1_4626_);
v___x_4629_ = lean_apply_1(v___f_4625_, v_tr2_4627_);
v___x_4630_ = lean_unbox_float(v___x_4628_);
lean_dec_ref(v___x_4628_);
v___x_4631_ = lean_unbox_float(v___x_4629_);
lean_dec_ref(v___x_4629_);
v___x_4632_ = lean_float_decLt(v___x_4630_, v___x_4631_);
return v___x_4632_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__1___boxed(lean_object* v___f_4633_, lean_object* v_tr1_4634_, lean_object* v_tr2_4635_){
_start:
{
uint8_t v_res_4636_; lean_object* v_r_4637_; 
v_res_4636_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__1(v___f_4633_, v_tr1_4634_, v_tr2_4635_);
v_r_4637_ = lean_box(v_res_4636_);
return v_r_4637_;
}
}
LEAN_EXPORT double l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__0(lean_object* v___x_4638_, double v___x_4639_, lean_object* v_tr_4640_){
_start:
{
lean_object* v___x_4641_; uint8_t v___x_4642_; 
v___x_4641_ = lean_array_get_size(v_tr_4640_);
v___x_4642_ = lean_nat_dec_lt(v___x_4638_, v___x_4641_);
if (v___x_4642_ == 0)
{
return v___x_4639_;
}
else
{
lean_object* v___x_4643_; lean_object* v_msg_4644_; lean_object* v___x_4645_; 
v___x_4643_ = lean_array_fget_borrowed(v_tr_4640_, v___x_4638_);
v_msg_4644_ = lean_ctor_get(v___x_4643_, 1);
v___x_4645_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f(v_msg_4644_);
if (!lean_is_scalar(v___x_4645_))
{
lean_object* v_val_4646_; double v___x_4647_; 
v_val_4646_ = lean_ctor_get(v___x_4645_, 0);
lean_inc(v_val_4646_);
lean_dec_ref_known(v___x_4645_, 1);
v___x_4647_ = lean_unbox_float(v_val_4646_);
lean_dec(v_val_4646_);
return v___x_4647_;
}
else
{
return v___x_4639_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__0___boxed(lean_object* v___x_4648_, lean_object* v___x_4649_, lean_object* v_tr_4650_){
_start:
{
double v___x_3757__boxed_4651_; double v_res_4652_; lean_object* v_r_4653_; 
v___x_3757__boxed_4651_ = lean_unbox_float(v___x_4649_);
lean_dec_ref(v___x_4649_);
v_res_4652_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__0(v___x_4648_, v___x_3757__boxed_4651_, v_tr_4650_);
lean_dec_ref(v_tr_4650_);
lean_dec(v___x_4648_);
v_r_4653_ = lean_box_float(v_res_4652_);
return v_r_4653_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6_spec__8___redArg(lean_object* v_hi_4654_, lean_object* v_pivot_4655_, lean_object* v_as_4656_, lean_object* v_i_4657_, lean_object* v_k_4658_){
_start:
{
uint8_t v___x_4659_; 
v___x_4659_ = lean_nat_dec_lt(v_k_4658_, v_hi_4654_);
if (v___x_4659_ == 0)
{
lean_object* v___x_4660_; lean_object* v___x_4661_; 
lean_dec(v_k_4658_);
v___x_4660_ = lean_array_fswap(v_as_4656_, v_i_4657_, v_hi_4654_);
v___x_4661_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4661_, 0, v_i_4657_);
lean_ctor_set(v___x_4661_, 1, v___x_4660_);
return v___x_4661_;
}
else
{
lean_object* v___x_4662_; double v___x_4663_; lean_object* v___x_4664_; double v___x_4665_; double v___x_4666_; uint8_t v___x_4667_; 
v___x_4662_ = lean_unsigned_to_nat(0u);
v___x_4663_ = lean_float_of_bits(0ULL);
v___x_4664_ = lean_array_fget_borrowed(v_as_4656_, v_k_4658_);
v___x_4665_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__0(v___x_4662_, v___x_4663_, v___x_4664_);
v___x_4666_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__0(v___x_4662_, v___x_4663_, v_pivot_4655_);
v___x_4667_ = lean_float_decLt(v___x_4665_, v___x_4666_);
if (v___x_4667_ == 0)
{
lean_object* v___x_4668_; lean_object* v___x_4669_; 
v___x_4668_ = lean_unsigned_to_nat(1u);
v___x_4669_ = lean_nat_add(v_k_4658_, v___x_4668_);
lean_dec(v_k_4658_);
v_k_4658_ = v___x_4669_;
goto _start;
}
else
{
lean_object* v___x_4671_; lean_object* v___x_4672_; lean_object* v___x_4673_; lean_object* v___x_4674_; 
v___x_4671_ = lean_array_fswap(v_as_4656_, v_i_4657_, v_k_4658_);
v___x_4672_ = lean_unsigned_to_nat(1u);
v___x_4673_ = lean_nat_add(v_i_4657_, v___x_4672_);
lean_dec(v_i_4657_);
v___x_4674_ = lean_nat_add(v_k_4658_, v___x_4672_);
lean_dec(v_k_4658_);
v_as_4656_ = v___x_4671_;
v_i_4657_ = v___x_4673_;
v_k_4658_ = v___x_4674_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6_spec__8___redArg___boxed(lean_object* v_hi_4676_, lean_object* v_pivot_4677_, lean_object* v_as_4678_, lean_object* v_i_4679_, lean_object* v_k_4680_){
_start:
{
lean_object* v_res_4681_; 
v_res_4681_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6_spec__8___redArg(v_hi_4676_, v_pivot_4677_, v_as_4678_, v_i_4679_, v_k_4680_);
lean_dec_ref(v_pivot_4677_);
lean_dec(v_hi_4676_);
return v_res_4681_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg(lean_object* v_n_4685_, lean_object* v_as_4686_, lean_object* v_lo_4687_, lean_object* v_hi_4688_){
_start:
{
lean_object* v___y_4690_; uint8_t v___x_4700_; 
v___x_4700_ = lean_nat_dec_lt(v_lo_4687_, v_hi_4688_);
if (v___x_4700_ == 0)
{
lean_dec(v_lo_4687_);
return v_as_4686_;
}
else
{
lean_object* v___f_4701_; lean_object* v___x_4702_; lean_object* v___x_4703_; lean_object* v_mid_4704_; lean_object* v___y_4706_; lean_object* v___y_4712_; lean_object* v___x_4717_; lean_object* v___x_4718_; uint8_t v___x_4719_; 
v___f_4701_ = ((lean_object*)(l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___closed__0));
v___x_4702_ = lean_nat_add(v_lo_4687_, v_hi_4688_);
v___x_4703_ = lean_unsigned_to_nat(1u);
v_mid_4704_ = lean_nat_shiftr(v___x_4702_, v___x_4703_);
lean_dec(v___x_4702_);
v___x_4717_ = lean_array_fget_borrowed(v_as_4686_, v_mid_4704_);
v___x_4718_ = lean_array_fget_borrowed(v_as_4686_, v_lo_4687_);
lean_inc(v___x_4718_);
lean_inc(v___x_4717_);
v___x_4719_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__1(v___f_4701_, v___x_4717_, v___x_4718_);
if (v___x_4719_ == 0)
{
v___y_4712_ = v_as_4686_;
goto v___jp_4711_;
}
else
{
lean_object* v___x_4720_; 
v___x_4720_ = lean_array_fswap(v_as_4686_, v_lo_4687_, v_mid_4704_);
v___y_4712_ = v___x_4720_;
goto v___jp_4711_;
}
v___jp_4705_:
{
lean_object* v___x_4707_; lean_object* v___x_4708_; uint8_t v___x_4709_; 
v___x_4707_ = lean_array_fget_borrowed(v___y_4706_, v_mid_4704_);
v___x_4708_ = lean_array_fget_borrowed(v___y_4706_, v_hi_4688_);
lean_inc(v___x_4708_);
lean_inc(v___x_4707_);
v___x_4709_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__1(v___f_4701_, v___x_4707_, v___x_4708_);
if (v___x_4709_ == 0)
{
lean_dec(v_mid_4704_);
v___y_4690_ = v___y_4706_;
goto v___jp_4689_;
}
else
{
lean_object* v___x_4710_; 
v___x_4710_ = lean_array_fswap(v___y_4706_, v_mid_4704_, v_hi_4688_);
lean_dec(v_mid_4704_);
v___y_4690_ = v___x_4710_;
goto v___jp_4689_;
}
}
v___jp_4711_:
{
lean_object* v___x_4713_; lean_object* v___x_4714_; uint8_t v___x_4715_; 
v___x_4713_ = lean_array_fget_borrowed(v___y_4712_, v_hi_4688_);
v___x_4714_ = lean_array_fget_borrowed(v___y_4712_, v_lo_4687_);
lean_inc(v___x_4714_);
lean_inc(v___x_4713_);
v___x_4715_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__1(v___f_4701_, v___x_4713_, v___x_4714_);
if (v___x_4715_ == 0)
{
v___y_4706_ = v___y_4712_;
goto v___jp_4705_;
}
else
{
lean_object* v___x_4716_; 
v___x_4716_ = lean_array_fswap(v___y_4712_, v_lo_4687_, v_hi_4688_);
v___y_4706_ = v___x_4716_;
goto v___jp_4705_;
}
}
}
v___jp_4689_:
{
lean_object* v_pivot_4691_; lean_object* v___x_4692_; lean_object* v_fst_4693_; lean_object* v_snd_4694_; uint8_t v___x_4695_; 
v_pivot_4691_ = lean_array_fget(v___y_4690_, v_hi_4688_);
lean_inc_n(v_lo_4687_, 2);
v___x_4692_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6_spec__8___redArg(v_hi_4688_, v_pivot_4691_, v___y_4690_, v_lo_4687_, v_lo_4687_);
lean_dec(v_pivot_4691_);
v_fst_4693_ = lean_ctor_get(v___x_4692_, 0);
lean_inc(v_fst_4693_);
v_snd_4694_ = lean_ctor_get(v___x_4692_, 1);
lean_inc(v_snd_4694_);
lean_dec_ref(v___x_4692_);
v___x_4695_ = lean_nat_dec_le(v_hi_4688_, v_fst_4693_);
if (v___x_4695_ == 0)
{
lean_object* v___x_4696_; lean_object* v___x_4697_; lean_object* v___x_4698_; 
v___x_4696_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg(v_n_4685_, v_snd_4694_, v_lo_4687_, v_fst_4693_);
v___x_4697_ = lean_unsigned_to_nat(1u);
v___x_4698_ = lean_nat_add(v_fst_4693_, v___x_4697_);
lean_dec(v_fst_4693_);
v_as_4686_ = v___x_4696_;
v_lo_4687_ = v___x_4698_;
goto _start;
}
else
{
lean_dec(v_fst_4693_);
lean_dec(v_lo_4687_);
return v_snd_4694_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___boxed(lean_object* v_n_4721_, lean_object* v_as_4722_, lean_object* v_lo_4723_, lean_object* v_hi_4724_){
_start:
{
lean_object* v_res_4725_; 
v_res_4725_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg(v_n_4721_, v_as_4722_, v_lo_4723_, v_hi_4724_);
lean_dec(v_hi_4724_);
lean_dec(v_n_4721_);
return v_res_4725_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__3(size_t v_sz_4726_, size_t v_i_4727_, lean_object* v_bs_4728_){
_start:
{
uint8_t v___x_4729_; 
v___x_4729_ = lean_usize_dec_lt(v_i_4727_, v_sz_4726_);
if (v___x_4729_ == 0)
{
return v_bs_4728_;
}
else
{
lean_object* v_v_4730_; lean_object* v_msg_4731_; lean_object* v___x_4732_; lean_object* v_bs_x27_4733_; size_t v___x_4734_; size_t v___x_4735_; lean_object* v___x_4736_; 
v_v_4730_ = lean_array_uget_borrowed(v_bs_4728_, v_i_4727_);
v_msg_4731_ = lean_ctor_get(v_v_4730_, 1);
lean_inc_ref(v_msg_4731_);
v___x_4732_ = lean_unsigned_to_nat(0u);
v_bs_x27_4733_ = lean_array_uset(v_bs_4728_, v_i_4727_, v___x_4732_);
v___x_4734_ = ((size_t)1ULL);
v___x_4735_ = lean_usize_add(v_i_4727_, v___x_4734_);
v___x_4736_ = lean_array_uset(v_bs_x27_4733_, v_i_4727_, v_msg_4731_);
v_i_4727_ = v___x_4735_;
v_bs_4728_ = v___x_4736_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__3___boxed(lean_object* v_sz_4738_, lean_object* v_i_4739_, lean_object* v_bs_4740_){
_start:
{
size_t v_sz_boxed_4741_; size_t v_i_boxed_4742_; lean_object* v_res_4743_; 
v_sz_boxed_4741_ = lean_unbox_usize(v_sz_4738_);
lean_dec(v_sz_4738_);
v_i_boxed_4742_ = lean_unbox_usize(v_i_4739_);
lean_dec(v_i_4739_);
v_res_4743_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__3(v_sz_boxed_4741_, v_i_boxed_4742_, v_bs_4740_);
return v_res_4743_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__4(void){
_start:
{
lean_object* v___x_4750_; lean_object* v___x_4751_; 
v___x_4750_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__3));
v___x_4751_ = l_Lean_MessageData_ofFormat(v___x_4750_);
return v___x_4751_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__6(void){
_start:
{
lean_object* v___x_4754_; lean_object* v___x_4755_; lean_object* v___x_4756_; 
v___x_4754_ = lean_box(0);
v___x_4755_ = lean_unsigned_to_nat(16u);
v___x_4756_ = lean_mk_array(v___x_4755_, v___x_4754_);
return v___x_4756_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7(void){
_start:
{
lean_object* v___x_4757_; lean_object* v___x_4758_; lean_object* v___x_4759_; 
v___x_4757_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__6, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__6);
v___x_4758_ = lean_unsigned_to_nat(0u);
v___x_4759_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4759_, 0, v___x_4758_);
lean_ctor_set(v___x_4759_, 1, v___x_4757_);
return v___x_4759_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7(lean_object* v_opts_4760_, double v_startTime_4761_, double v___x_4762_, lean_object* v_name_4763_, size_t v_sz_4764_, size_t v_i_4765_, lean_object* v_bs_4766_){
_start:
{
uint8_t v___x_4768_; 
v___x_4768_ = lean_usize_dec_lt(v_i_4765_, v_sz_4764_);
if (v___x_4768_ == 0)
{
lean_object* v___x_4769_; 
lean_dec_ref(v_name_4763_);
v___x_4769_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4769_, 0, v_bs_4766_);
return v___x_4769_;
}
else
{
lean_object* v_v_4770_; lean_object* v_fst_4771_; lean_object* v_snd_4772_; lean_object* v___x_4773_; lean_object* v_bs_x27_4774_; lean_object* v___y_4776_; lean_object* v_traces_4777_; uint64_t v___x_4794_; uint64_t v___x_4795_; uint8_t v___x_4796_; lean_object* v___y_4798_; lean_object* v___y_4799_; lean_object* v___y_4813_; lean_object* v___y_4814_; lean_object* v___y_4822_; lean_object* v___y_4823_; lean_object* v___y_4824_; lean_object* v___y_4825_; lean_object* v___y_4826_; lean_object* v___y_4829_; lean_object* v___y_4830_; lean_object* v___y_4831_; lean_object* v___y_4832_; lean_object* v___y_4833_; lean_object* v___y_4836_; 
v_v_4770_ = lean_array_uget_borrowed(v_bs_4766_, v_i_4765_);
v_fst_4771_ = lean_ctor_get(v_v_4770_, 0);
lean_inc(v_fst_4771_);
v_snd_4772_ = lean_ctor_get(v_v_4770_, 1);
lean_inc(v_snd_4772_);
v___x_4773_ = lean_unsigned_to_nat(0u);
v_bs_x27_4774_ = lean_array_uset(v_bs_4766_, v_i_4765_, v___x_4773_);
v___x_4794_ = 0ULL;
v___x_4795_ = lean_unbox_uint64(v_fst_4771_);
v___x_4796_ = lean_uint64_dec_eq(v___x_4795_, v___x_4794_);
if (v___x_4796_ == 0)
{
uint64_t v___x_4866_; lean_object* v___x_4867_; lean_object* v___x_4868_; 
v___x_4866_ = lean_unbox_uint64(v_fst_4771_);
lean_dec(v_fst_4771_);
v___x_4867_ = lean_uint64_to_nat(v___x_4866_);
v___x_4868_ = l_Nat_reprFast(v___x_4867_);
lean_dec(v___x_4867_);
v___y_4836_ = v___x_4868_;
goto v___jp_4835_;
}
else
{
lean_dec(v_fst_4771_);
lean_inc_ref(v_name_4763_);
v___y_4836_ = v_name_4763_;
goto v___jp_4835_;
}
v___jp_4775_:
{
size_t v_sz_4778_; size_t v___x_4779_; lean_object* v___x_4780_; 
v_sz_4778_ = lean_array_size(v_traces_4777_);
v___x_4779_ = ((size_t)0ULL);
v___x_4780_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Firefox_Profile_export_spec__2(v_opts_4760_, v_traces_4777_, v_sz_4778_, v___x_4779_, v___y_4776_);
lean_dec_ref(v_traces_4777_);
if (lean_ptr_tag(v___x_4780_) == 0)
{
lean_object* v_a_4781_; size_t v___x_4782_; size_t v___x_4783_; lean_object* v___x_4784_; 
v_a_4781_ = lean_ctor_get(v___x_4780_, 0);
lean_inc(v_a_4781_);
lean_dec_ref_known(v___x_4780_, 1);
v___x_4782_ = ((size_t)1ULL);
v___x_4783_ = lean_usize_add(v_i_4765_, v___x_4782_);
v___x_4784_ = lean_array_uset(v_bs_x27_4774_, v_i_4765_, v_a_4781_);
v_i_4765_ = v___x_4783_;
v_bs_4766_ = v___x_4784_;
goto _start;
}
else
{
lean_object* v_a_4786_; lean_object* v___x_4788_; uint8_t v_isShared_4789_; uint8_t v_isSharedCheck_4793_; 
lean_dec_ref(v_bs_x27_4774_);
lean_dec_ref(v_name_4763_);
v_a_4786_ = lean_ctor_get(v___x_4780_, 0);
v_isSharedCheck_4793_ = !lean_is_exclusive(v___x_4780_);
if (v_isSharedCheck_4793_ == 0)
{
v___x_4788_ = v___x_4780_;
v_isShared_4789_ = v_isSharedCheck_4793_;
goto v_resetjp_4787_;
}
else
{
lean_inc(v_a_4786_);
lean_dec(v___x_4780_);
v___x_4788_ = lean_box(0);
v_isShared_4789_ = v_isSharedCheck_4793_;
goto v_resetjp_4787_;
}
v_resetjp_4787_:
{
lean_object* v___x_4791_; 
if (v_isShared_4789_ == 0)
{
v___x_4791_ = v___x_4788_;
goto v_reusejp_4790_;
}
else
{
lean_object* v_reuseFailAlloc_4792_; 
v_reuseFailAlloc_4792_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4792_, 0, v_a_4786_);
v___x_4791_ = v_reuseFailAlloc_4792_;
goto v_reusejp_4790_;
}
v_reusejp_4790_:
{
return v___x_4791_;
}
}
}
}
v___jp_4797_:
{
size_t v_sz_4800_; size_t v___x_4801_; lean_object* v___x_4802_; 
v_sz_4800_ = lean_array_size(v___y_4799_);
v___x_4801_ = ((size_t)0ULL);
v___x_4802_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__3(v_sz_4800_, v___x_4801_, v___y_4799_);
if (v___x_4796_ == 0)
{
v___y_4776_ = v___y_4798_;
v_traces_4777_ = v___x_4802_;
goto v___jp_4775_;
}
else
{
lean_object* v___x_4803_; lean_object* v___x_4804_; lean_object* v___x_4805_; lean_object* v___x_4806_; lean_object* v___x_4807_; lean_object* v___x_4808_; lean_object* v___x_4809_; lean_object* v___x_4810_; lean_object* v___x_4811_; 
v___x_4803_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__1));
v___x_4804_ = lean_box(0);
v___x_4805_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__2));
v___x_4806_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_4806_, 0, v___x_4803_);
lean_ctor_set(v___x_4806_, 1, v___x_4804_);
lean_ctor_set(v___x_4806_, 2, v___x_4805_);
lean_ctor_set_float(v___x_4806_, sizeof(void*)*3, v_startTime_4761_);
lean_ctor_set_float(v___x_4806_, sizeof(void*)*3 + 8, v___x_4762_);
lean_ctor_set_uint8(v___x_4806_, sizeof(void*)*3 + 16, v___x_4796_);
v___x_4807_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__4, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__4);
v___x_4808_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_4808_, 0, v___x_4806_);
lean_ctor_set(v___x_4808_, 1, v___x_4807_);
lean_ctor_set(v___x_4808_, 2, v___x_4802_);
v___x_4809_ = lean_unsigned_to_nat(1u);
v___x_4810_ = lean_mk_empty_array_with_capacity(v___x_4809_);
v___x_4811_ = lean_array_push(v___x_4810_, v___x_4808_);
v___y_4776_ = v___y_4798_;
v_traces_4777_ = v___x_4811_;
goto v___jp_4775_;
}
}
v___jp_4812_:
{
lean_object* v___x_4815_; lean_object* v___x_4816_; uint8_t v___x_4817_; 
v___x_4815_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__5));
v___x_4816_ = lean_array_get_size(v___y_4814_);
v___x_4817_ = lean_nat_dec_lt(v___x_4773_, v___x_4816_);
if (v___x_4817_ == 0)
{
lean_dec_ref(v___y_4814_);
v___y_4798_ = v___y_4813_;
v___y_4799_ = v___x_4815_;
goto v___jp_4797_;
}
else
{
size_t v___x_4818_; size_t v___x_4819_; lean_object* v___x_4820_; 
v___x_4818_ = ((size_t)0ULL);
v___x_4819_ = lean_usize_of_nat(v___x_4816_);
v___x_4820_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__4(v___y_4814_, v___x_4818_, v___x_4819_, v___x_4815_);
lean_dec_ref(v___y_4814_);
v___y_4798_ = v___y_4813_;
v___y_4799_ = v___x_4820_;
goto v___jp_4797_;
}
}
v___jp_4821_:
{
lean_object* v___x_4827_; 
v___x_4827_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg(v___y_4825_, v___y_4823_, v___y_4824_, v___y_4826_);
lean_dec(v___y_4826_);
lean_dec(v___y_4825_);
v___y_4813_ = v___y_4822_;
v___y_4814_ = v___x_4827_;
goto v___jp_4812_;
}
v___jp_4828_:
{
uint8_t v___x_4834_; 
v___x_4834_ = lean_nat_dec_le(v___y_4833_, v___y_4831_);
if (v___x_4834_ == 0)
{
lean_dec(v___y_4831_);
lean_inc(v___y_4833_);
v___y_4822_ = v___y_4829_;
v___y_4823_ = v___y_4830_;
v___y_4824_ = v___y_4833_;
v___y_4825_ = v___y_4832_;
v___y_4826_ = v___y_4833_;
goto v___jp_4821_;
}
else
{
v___y_4822_ = v___y_4829_;
v___y_4823_ = v___y_4830_;
v___y_4824_ = v___y_4833_;
v___y_4825_ = v___y_4832_;
v___y_4826_ = v___y_4831_;
goto v___jp_4821_;
}
}
v___jp_4835_:
{
lean_object* v___x_4837_; lean_object* v_name_4838_; lean_object* v_processType_4839_; lean_object* v_samples_4840_; lean_object* v_markers_4841_; lean_object* v_stackTable_4842_; lean_object* v_frameTable_4843_; lean_object* v_resourceTable_4844_; lean_object* v_nativeSymbols_4845_; lean_object* v_stringArray_4846_; lean_object* v_funcTable_4847_; lean_object* v___x_4849_; uint8_t v_isShared_4850_; uint8_t v_isSharedCheck_4865_; 
v___x_4837_ = l_Lean_Firefox_Thread_new(v___y_4836_);
v_name_4838_ = lean_ctor_get(v___x_4837_, 0);
v_processType_4839_ = lean_ctor_get(v___x_4837_, 1);
v_samples_4840_ = lean_ctor_get(v___x_4837_, 2);
v_markers_4841_ = lean_ctor_get(v___x_4837_, 3);
v_stackTable_4842_ = lean_ctor_get(v___x_4837_, 4);
v_frameTable_4843_ = lean_ctor_get(v___x_4837_, 5);
v_resourceTable_4844_ = lean_ctor_get(v___x_4837_, 6);
v_nativeSymbols_4845_ = lean_ctor_get(v___x_4837_, 7);
v_stringArray_4846_ = lean_ctor_get(v___x_4837_, 8);
v_funcTable_4847_ = lean_ctor_get(v___x_4837_, 9);
v_isSharedCheck_4865_ = !lean_is_exclusive(v___x_4837_);
if (v_isSharedCheck_4865_ == 0)
{
v___x_4849_ = v___x_4837_;
v_isShared_4850_ = v_isSharedCheck_4865_;
goto v_resetjp_4848_;
}
else
{
lean_inc(v_funcTable_4847_);
lean_inc(v_stringArray_4846_);
lean_inc(v_nativeSymbols_4845_);
lean_inc(v_resourceTable_4844_);
lean_inc(v_frameTable_4843_);
lean_inc(v_stackTable_4842_);
lean_inc(v_markers_4841_);
lean_inc(v_samples_4840_);
lean_inc(v_processType_4839_);
lean_inc(v_name_4838_);
lean_dec(v___x_4837_);
v___x_4849_ = lean_box(0);
v_isShared_4850_ = v_isSharedCheck_4865_;
goto v_resetjp_4848_;
}
v_resetjp_4848_:
{
lean_object* v___x_4852_; 
if (v_isShared_4850_ == 0)
{
v___x_4852_ = v___x_4849_;
goto v_reusejp_4851_;
}
else
{
lean_object* v_reuseFailAlloc_4864_; 
v_reuseFailAlloc_4864_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_4864_, 0, v_name_4838_);
lean_ctor_set(v_reuseFailAlloc_4864_, 1, v_processType_4839_);
lean_ctor_set(v_reuseFailAlloc_4864_, 2, v_samples_4840_);
lean_ctor_set(v_reuseFailAlloc_4864_, 3, v_markers_4841_);
lean_ctor_set(v_reuseFailAlloc_4864_, 4, v_stackTable_4842_);
lean_ctor_set(v_reuseFailAlloc_4864_, 5, v_frameTable_4843_);
lean_ctor_set(v_reuseFailAlloc_4864_, 6, v_resourceTable_4844_);
lean_ctor_set(v_reuseFailAlloc_4864_, 7, v_nativeSymbols_4845_);
lean_ctor_set(v_reuseFailAlloc_4864_, 8, v_stringArray_4846_);
lean_ctor_set(v_reuseFailAlloc_4864_, 9, v_funcTable_4847_);
v___x_4852_ = v_reuseFailAlloc_4864_;
goto v_reusejp_4851_;
}
v_reusejp_4851_:
{
lean_object* v___x_4853_; double v___x_4854_; lean_object* v___x_4855_; size_t v_sz_4856_; size_t v___x_4857_; lean_object* v___x_4858_; lean_object* v___x_4859_; uint8_t v___x_4860_; 
lean_ctor_set_uint8(v___x_4852_, sizeof(void*)*10, v___x_4796_);
v___x_4853_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7);
v___x_4854_ = lean_float_of_bits(0ULL);
v___x_4855_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v___x_4855_, 0, v___x_4852_);
lean_ctor_set(v___x_4855_, 1, v___x_4853_);
lean_ctor_set(v___x_4855_, 2, v___x_4853_);
lean_ctor_set(v___x_4855_, 3, v___x_4853_);
lean_ctor_set_float(v___x_4855_, sizeof(void*)*4, v___x_4854_);
v_sz_4856_ = lean_array_size(v_snd_4772_);
v___x_4857_ = ((size_t)0ULL);
v___x_4858_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__5(v_sz_4856_, v___x_4857_, v_snd_4772_);
v___x_4859_ = lean_array_get_size(v___x_4858_);
v___x_4860_ = lean_nat_dec_eq(v___x_4859_, v___x_4773_);
if (v___x_4860_ == 0)
{
lean_object* v___x_4861_; lean_object* v___x_4862_; uint8_t v___x_4863_; 
v___x_4861_ = lean_unsigned_to_nat(1u);
v___x_4862_ = lean_nat_sub(v___x_4859_, v___x_4861_);
v___x_4863_ = lean_nat_dec_le(v___x_4773_, v___x_4862_);
if (v___x_4863_ == 0)
{
lean_inc(v___x_4862_);
v___y_4829_ = v___x_4855_;
v___y_4830_ = v___x_4858_;
v___y_4831_ = v___x_4862_;
v___y_4832_ = v___x_4859_;
v___y_4833_ = v___x_4862_;
goto v___jp_4828_;
}
else
{
v___y_4829_ = v___x_4855_;
v___y_4830_ = v___x_4858_;
v___y_4831_ = v___x_4862_;
v___y_4832_ = v___x_4859_;
v___y_4833_ = v___x_4773_;
goto v___jp_4828_;
}
}
else
{
v___y_4813_ = v___x_4855_;
v___y_4814_ = v___x_4858_;
goto v___jp_4812_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___boxed(lean_object* v_opts_4869_, lean_object* v_startTime_4870_, lean_object* v___x_4871_, lean_object* v_name_4872_, lean_object* v_sz_4873_, lean_object* v_i_4874_, lean_object* v_bs_4875_, lean_object* v___y_4876_){
_start:
{
double v_startTime_boxed_4877_; double v___x_3924__boxed_4878_; size_t v_sz_boxed_4879_; size_t v_i_boxed_4880_; lean_object* v_res_4881_; 
v_startTime_boxed_4877_ = lean_unbox_float(v_startTime_4870_);
lean_dec_ref(v_startTime_4870_);
v___x_3924__boxed_4878_ = lean_unbox_float(v___x_4871_);
lean_dec_ref(v___x_4871_);
v_sz_boxed_4879_ = lean_unbox_usize(v_sz_4873_);
lean_dec(v_sz_4873_);
v_i_boxed_4880_ = lean_unbox_usize(v_i_4874_);
lean_dec(v_i_4874_);
v_res_4881_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7(v_opts_4869_, v_startTime_boxed_4877_, v___x_3924__boxed_4878_, v_name_4872_, v_sz_boxed_4879_, v_i_boxed_4880_, v_bs_4875_);
lean_dec_ref(v_opts_4869_);
return v_res_4881_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2___redArg(uint64_t v_a_4882_, lean_object* v_x_4883_){
_start:
{
if (!lean_is_scalar(v_x_4883_))
{
lean_object* v_key_4885_; lean_object* v_tail_4886_; uint64_t v___x_4887_; uint8_t v___x_4888_; 
v_key_4885_ = lean_ctor_get(v_x_4883_, 0);
v_tail_4886_ = lean_ctor_get(v_x_4883_, 2);
v___x_4887_ = lean_unbox_uint64(v_key_4885_);
v___x_4888_ = lean_uint64_dec_eq(v___x_4887_, v_a_4882_);
if (v___x_4888_ == 0)
{
v_x_4883_ = v_tail_4886_;
goto _start;
}
else
{
return v___x_4888_;
}
}
else
{
uint8_t v___x_4884_; 
v___x_4884_ = 0;
return v___x_4884_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_a_4890_, lean_object* v_x_4891_){
_start:
{
uint64_t v_a_boxed_4892_; uint8_t v_res_4893_; lean_object* v_r_4894_; 
v_a_boxed_4892_ = lean_unbox_uint64(v_a_4890_);
lean_dec_ref(v_a_4890_);
v_res_4893_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2___redArg(v_a_boxed_4892_, v_x_4891_);
lean_dec(v_x_4891_);
v_r_4894_ = lean_box(v_res_4893_);
return v_r_4894_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___lam__0(lean_object* v_a_4897_, lean_object* v_x_4898_){
_start:
{
lean_object* v___y_4900_; 
if (!lean_is_scalar(v_x_4898_))
{
lean_object* v_val_4904_; 
v_val_4904_ = lean_ctor_get(v_x_4898_, 0);
lean_inc(v_val_4904_);
lean_dec_ref_known(v_x_4898_, 1);
v___y_4900_ = v_val_4904_;
goto v___jp_4899_;
}
else
{
lean_object* v___x_4903_; 
v___x_4903_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___lam__0___closed__0));
v___y_4900_ = v___x_4903_;
goto v___jp_4899_;
}
v___jp_4899_:
{
lean_object* v___x_4901_; lean_object* v___x_4902_; 
v___x_4901_ = lean_array_push(v___y_4900_, v_a_4897_);
v___x_4902_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4902_, 0, v___x_4901_);
return v___x_4902_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg(lean_object* v_a_4905_, uint64_t v_a_4906_, lean_object* v_x_4907_){
_start:
{
if (!lean_is_scalar(v_x_4907_))
{
lean_object* v_key_4913_; lean_object* v_value_4914_; lean_object* v_tail_4915_; lean_object* v___x_4917_; uint8_t v_isShared_4918_; uint8_t v_isSharedCheck_4932_; 
v_key_4913_ = lean_ctor_get(v_x_4907_, 0);
v_value_4914_ = lean_ctor_get(v_x_4907_, 1);
v_tail_4915_ = lean_ctor_get(v_x_4907_, 2);
v_isSharedCheck_4932_ = !lean_is_exclusive(v_x_4907_);
if (v_isSharedCheck_4932_ == 0)
{
v___x_4917_ = v_x_4907_;
v_isShared_4918_ = v_isSharedCheck_4932_;
goto v_resetjp_4916_;
}
else
{
lean_inc(v_tail_4915_);
lean_inc(v_value_4914_);
lean_inc(v_key_4913_);
lean_dec(v_x_4907_);
v___x_4917_ = lean_box(0);
v_isShared_4918_ = v_isSharedCheck_4932_;
goto v_resetjp_4916_;
}
v_resetjp_4916_:
{
uint64_t v___x_4919_; uint8_t v___x_4920_; 
v___x_4919_ = lean_unbox_uint64(v_key_4913_);
v___x_4920_ = lean_uint64_dec_eq(v___x_4919_, v_a_4906_);
if (v___x_4920_ == 0)
{
lean_object* v_tail_4921_; lean_object* v___x_4923_; 
v_tail_4921_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg(v_a_4905_, v_a_4906_, v_tail_4915_);
if (v_isShared_4918_ == 0)
{
lean_ctor_set(v___x_4917_, 2, v_tail_4921_);
v___x_4923_ = v___x_4917_;
goto v_reusejp_4922_;
}
else
{
lean_object* v_reuseFailAlloc_4924_; 
v_reuseFailAlloc_4924_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4924_, 0, v_key_4913_);
lean_ctor_set(v_reuseFailAlloc_4924_, 1, v_value_4914_);
lean_ctor_set(v_reuseFailAlloc_4924_, 2, v_tail_4921_);
v___x_4923_ = v_reuseFailAlloc_4924_;
goto v_reusejp_4922_;
}
v_reusejp_4922_:
{
return v___x_4923_;
}
}
else
{
lean_object* v___x_4925_; lean_object* v___x_4926_; lean_object* v_val_4927_; lean_object* v___x_4928_; lean_object* v___x_4930_; 
lean_dec(v_key_4913_);
v___x_4925_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4925_, 0, v_value_4914_);
v___x_4926_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___lam__0(v_a_4905_, v___x_4925_);
v_val_4927_ = lean_ctor_get(v___x_4926_, 0);
lean_inc(v_val_4927_);
lean_dec(v___x_4926_);
v___x_4928_ = lean_box_uint64(v_a_4906_);
if (v_isShared_4918_ == 0)
{
lean_ctor_set(v___x_4917_, 1, v_val_4927_);
lean_ctor_set(v___x_4917_, 0, v___x_4928_);
v___x_4930_ = v___x_4917_;
goto v_reusejp_4929_;
}
else
{
lean_object* v_reuseFailAlloc_4931_; 
v_reuseFailAlloc_4931_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4931_, 0, v___x_4928_);
lean_ctor_set(v_reuseFailAlloc_4931_, 1, v_val_4927_);
lean_ctor_set(v_reuseFailAlloc_4931_, 2, v_tail_4915_);
v___x_4930_ = v_reuseFailAlloc_4931_;
goto v_reusejp_4929_;
}
v_reusejp_4929_:
{
return v___x_4930_;
}
}
}
}
else
{
lean_object* v___x_4908_; lean_object* v___x_4909_; lean_object* v_val_4910_; lean_object* v___x_4911_; lean_object* v___x_4912_; 
v___x_4908_ = lean_box(0);
v___x_4909_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___lam__0(v_a_4905_, v___x_4908_);
v_val_4910_ = lean_ctor_get(v___x_4909_, 0);
lean_inc(v_val_4910_);
lean_dec(v___x_4909_);
v___x_4911_ = lean_box_uint64(v_a_4906_);
v___x_4912_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4912_, 0, v___x_4911_);
lean_ctor_set(v___x_4912_, 1, v_val_4910_);
lean_ctor_set(v___x_4912_, 2, v_x_4907_);
return v___x_4912_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___boxed(lean_object* v_a_4933_, lean_object* v_a_4934_, lean_object* v_x_4935_){
_start:
{
uint64_t v_a_boxed_4936_; lean_object* v_res_4937_; 
v_a_boxed_4936_ = lean_unbox_uint64(v_a_4934_);
lean_dec_ref(v_a_4934_);
v_res_4937_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg(v_a_4933_, v_a_boxed_4936_, v_x_4935_);
return v_res_4937_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14_spec__18___redArg(lean_object* v_x_4938_, lean_object* v_x_4939_){
_start:
{
if (!lean_is_scalar(v_x_4939_))
{
lean_object* v_key_4940_; lean_object* v_value_4941_; lean_object* v_tail_4942_; lean_object* v___x_4944_; uint8_t v_isShared_4945_; uint8_t v_isSharedCheck_4966_; 
v_key_4940_ = lean_ctor_get(v_x_4939_, 0);
v_value_4941_ = lean_ctor_get(v_x_4939_, 1);
v_tail_4942_ = lean_ctor_get(v_x_4939_, 2);
v_isSharedCheck_4966_ = !lean_is_exclusive(v_x_4939_);
if (v_isSharedCheck_4966_ == 0)
{
v___x_4944_ = v_x_4939_;
v_isShared_4945_ = v_isSharedCheck_4966_;
goto v_resetjp_4943_;
}
else
{
lean_inc(v_tail_4942_);
lean_inc(v_value_4941_);
lean_inc(v_key_4940_);
lean_dec(v_x_4939_);
v___x_4944_ = lean_box(0);
v_isShared_4945_ = v_isSharedCheck_4966_;
goto v_resetjp_4943_;
}
v_resetjp_4943_:
{
lean_object* v___x_4946_; uint64_t v___x_4947_; uint64_t v___x_4948_; uint64_t v___x_4949_; uint64_t v___x_4950_; uint64_t v_fold_4951_; uint64_t v___x_4952_; uint64_t v___x_4953_; uint64_t v___x_4954_; size_t v___x_4955_; size_t v___x_4956_; size_t v___x_4957_; size_t v___x_4958_; size_t v___x_4959_; lean_object* v___x_4960_; lean_object* v___x_4962_; 
v___x_4946_ = lean_array_get_size(v_x_4938_);
v___x_4947_ = 32ULL;
v___x_4948_ = lean_unbox_uint64(v_key_4940_);
v___x_4949_ = lean_uint64_shift_right(v___x_4948_, v___x_4947_);
v___x_4950_ = lean_unbox_uint64(v_key_4940_);
v_fold_4951_ = lean_uint64_xor(v___x_4950_, v___x_4949_);
v___x_4952_ = 16ULL;
v___x_4953_ = lean_uint64_shift_right(v_fold_4951_, v___x_4952_);
v___x_4954_ = lean_uint64_xor(v_fold_4951_, v___x_4953_);
v___x_4955_ = lean_uint64_to_usize(v___x_4954_);
v___x_4956_ = lean_usize_of_nat(v___x_4946_);
v___x_4957_ = ((size_t)1ULL);
v___x_4958_ = lean_usize_sub(v___x_4956_, v___x_4957_);
v___x_4959_ = lean_usize_land(v___x_4955_, v___x_4958_);
v___x_4960_ = lean_array_uget_borrowed(v_x_4938_, v___x_4959_);
lean_inc(v___x_4960_);
if (v_isShared_4945_ == 0)
{
lean_ctor_set(v___x_4944_, 2, v___x_4960_);
v___x_4962_ = v___x_4944_;
goto v_reusejp_4961_;
}
else
{
lean_object* v_reuseFailAlloc_4965_; 
v_reuseFailAlloc_4965_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4965_, 0, v_key_4940_);
lean_ctor_set(v_reuseFailAlloc_4965_, 1, v_value_4941_);
lean_ctor_set(v_reuseFailAlloc_4965_, 2, v___x_4960_);
v___x_4962_ = v_reuseFailAlloc_4965_;
goto v_reusejp_4961_;
}
v_reusejp_4961_:
{
lean_object* v___x_4963_; 
v___x_4963_ = lean_array_uset(v_x_4938_, v___x_4959_, v___x_4962_);
v_x_4938_ = v___x_4963_;
v_x_4939_ = v_tail_4942_;
goto _start;
}
}
}
else
{
return v_x_4938_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14___redArg(lean_object* v_i_4967_, lean_object* v_source_4968_, lean_object* v_target_4969_){
_start:
{
lean_object* v___x_4970_; uint8_t v___x_4971_; 
v___x_4970_ = lean_array_get_size(v_source_4968_);
v___x_4971_ = lean_nat_dec_lt(v_i_4967_, v___x_4970_);
if (v___x_4971_ == 0)
{
lean_dec_ref(v_source_4968_);
lean_dec(v_i_4967_);
return v_target_4969_;
}
else
{
lean_object* v_xs_4972_; lean_object* v_es_4973_; lean_object* v___x_4974_; lean_object* v_source_4975_; lean_object* v_target_4976_; lean_object* v___x_4977_; lean_object* v___x_4978_; 
v_xs_4972_ = lean_ensure_exclusive_array(v_source_4968_);
v_es_4973_ = lean_array_fget_borrowed(v_xs_4972_, v_i_4967_);
v___x_4974_ = lean_box(0);
v_source_4975_ = lean_array_fset_exclusive_no_dec(v_xs_4972_, v_i_4967_, v___x_4974_);
v_target_4976_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14_spec__18___redArg(v_target_4969_, v_es_4973_);
v___x_4977_ = lean_unsigned_to_nat(1u);
v___x_4978_ = lean_nat_add(v_i_4967_, v___x_4977_);
lean_dec(v_i_4967_);
v_i_4967_ = v___x_4978_;
v_source_4968_ = v_source_4975_;
v_target_4969_ = v_target_4976_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3___redArg(lean_object* v_data_4980_){
_start:
{
lean_object* v___x_4981_; lean_object* v___x_4982_; lean_object* v_nbuckets_4983_; lean_object* v___x_4984_; lean_object* v___x_4985_; lean_object* v___x_4986_; lean_object* v___x_4987_; lean_object* v___x_4988_; 
v___x_4981_ = lean_array_get_size(v_data_4980_);
v___x_4982_ = lean_unsigned_to_nat(2u);
v_nbuckets_4983_ = lean_nat_mul(v___x_4981_, v___x_4982_);
v___x_4984_ = lean_unsigned_to_nat(0u);
v___x_4985_ = lean_box(0);
v___x_4986_ = lean_mk_array(v_nbuckets_4983_, v___x_4985_);
v___x_4987_ = lean_array_propagate_mark(v_data_4980_, v___x_4986_);
v___x_4988_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14___redArg(v___x_4984_, v_data_4980_, v___x_4987_);
return v___x_4988_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0___redArg(lean_object* v_a_4989_, lean_object* v_m_4990_, uint64_t v_a_4991_){
_start:
{
lean_object* v_size_4992_; lean_object* v_buckets_4993_; lean_object* v___x_4995_; uint8_t v_isShared_4996_; uint8_t v_isSharedCheck_5043_; 
v_size_4992_ = lean_ctor_get(v_m_4990_, 0);
v_buckets_4993_ = lean_ctor_get(v_m_4990_, 1);
v_isSharedCheck_5043_ = !lean_is_exclusive(v_m_4990_);
if (v_isSharedCheck_5043_ == 0)
{
v___x_4995_ = v_m_4990_;
v_isShared_4996_ = v_isSharedCheck_5043_;
goto v_resetjp_4994_;
}
else
{
lean_inc(v_buckets_4993_);
lean_inc(v_size_4992_);
lean_dec(v_m_4990_);
v___x_4995_ = lean_box(0);
v_isShared_4996_ = v_isSharedCheck_5043_;
goto v_resetjp_4994_;
}
v_resetjp_4994_:
{
lean_object* v___x_4997_; uint64_t v___x_4998_; uint64_t v___x_4999_; uint64_t v_fold_5000_; uint64_t v___x_5001_; uint64_t v___x_5002_; uint64_t v___x_5003_; size_t v___x_5004_; size_t v___x_5005_; size_t v___x_5006_; size_t v___x_5007_; size_t v___x_5008_; lean_object* v_bkt_5009_; uint8_t v___x_5010_; 
v___x_4997_ = lean_array_get_size(v_buckets_4993_);
v___x_4998_ = 32ULL;
v___x_4999_ = lean_uint64_shift_right(v_a_4991_, v___x_4998_);
v_fold_5000_ = lean_uint64_xor(v_a_4991_, v___x_4999_);
v___x_5001_ = 16ULL;
v___x_5002_ = lean_uint64_shift_right(v_fold_5000_, v___x_5001_);
v___x_5003_ = lean_uint64_xor(v_fold_5000_, v___x_5002_);
v___x_5004_ = lean_uint64_to_usize(v___x_5003_);
v___x_5005_ = lean_usize_of_nat(v___x_4997_);
v___x_5006_ = ((size_t)1ULL);
v___x_5007_ = lean_usize_sub(v___x_5005_, v___x_5006_);
v___x_5008_ = lean_usize_land(v___x_5004_, v___x_5007_);
v_bkt_5009_ = lean_array_uget_borrowed(v_buckets_4993_, v___x_5008_);
v___x_5010_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2___redArg(v_a_4991_, v_bkt_5009_);
if (v___x_5010_ == 0)
{
lean_object* v___x_5011_; lean_object* v___x_5012_; lean_object* v___x_5013_; lean_object* v_size_x27_5014_; lean_object* v___x_5015_; lean_object* v___x_5016_; lean_object* v_buckets_x27_5017_; lean_object* v___x_5018_; lean_object* v___x_5019_; lean_object* v___x_5020_; lean_object* v___x_5021_; lean_object* v___x_5022_; uint8_t v___x_5023_; 
v___x_5011_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___lam__0___closed__0));
v___x_5012_ = lean_array_push(v___x_5011_, v_a_4989_);
v___x_5013_ = lean_unsigned_to_nat(1u);
v_size_x27_5014_ = lean_nat_add(v_size_4992_, v___x_5013_);
lean_dec(v_size_4992_);
v___x_5015_ = lean_box_uint64(v_a_4991_);
lean_inc(v_bkt_5009_);
v___x_5016_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5016_, 0, v___x_5015_);
lean_ctor_set(v___x_5016_, 1, v___x_5012_);
lean_ctor_set(v___x_5016_, 2, v_bkt_5009_);
v_buckets_x27_5017_ = lean_array_uset(v_buckets_4993_, v___x_5008_, v___x_5016_);
v___x_5018_ = lean_unsigned_to_nat(4u);
v___x_5019_ = lean_nat_mul(v_size_x27_5014_, v___x_5018_);
v___x_5020_ = lean_unsigned_to_nat(3u);
v___x_5021_ = lean_nat_div(v___x_5019_, v___x_5020_);
lean_dec(v___x_5019_);
v___x_5022_ = lean_array_get_size(v_buckets_x27_5017_);
v___x_5023_ = lean_nat_dec_le(v___x_5021_, v___x_5022_);
lean_dec(v___x_5021_);
if (v___x_5023_ == 0)
{
lean_object* v_val_5024_; lean_object* v___x_5026_; 
v_val_5024_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3___redArg(v_buckets_x27_5017_);
if (v_isShared_4996_ == 0)
{
lean_ctor_set(v___x_4995_, 1, v_val_5024_);
lean_ctor_set(v___x_4995_, 0, v_size_x27_5014_);
v___x_5026_ = v___x_4995_;
goto v_reusejp_5025_;
}
else
{
lean_object* v_reuseFailAlloc_5027_; 
v_reuseFailAlloc_5027_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5027_, 0, v_size_x27_5014_);
lean_ctor_set(v_reuseFailAlloc_5027_, 1, v_val_5024_);
v___x_5026_ = v_reuseFailAlloc_5027_;
goto v_reusejp_5025_;
}
v_reusejp_5025_:
{
return v___x_5026_;
}
}
else
{
lean_object* v___x_5029_; 
if (v_isShared_4996_ == 0)
{
lean_ctor_set(v___x_4995_, 1, v_buckets_x27_5017_);
lean_ctor_set(v___x_4995_, 0, v_size_x27_5014_);
v___x_5029_ = v___x_4995_;
goto v_reusejp_5028_;
}
else
{
lean_object* v_reuseFailAlloc_5030_; 
v_reuseFailAlloc_5030_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5030_, 0, v_size_x27_5014_);
lean_ctor_set(v_reuseFailAlloc_5030_, 1, v_buckets_x27_5017_);
v___x_5029_ = v_reuseFailAlloc_5030_;
goto v_reusejp_5028_;
}
v_reusejp_5028_:
{
return v___x_5029_;
}
}
}
else
{
lean_object* v___x_5031_; lean_object* v_buckets_x27_5032_; lean_object* v_bkt_x27_5033_; lean_object* v___y_5035_; uint8_t v___x_5040_; 
lean_inc(v_bkt_5009_);
v___x_5031_ = lean_box(0);
v_buckets_x27_5032_ = lean_array_uset(v_buckets_4993_, v___x_5008_, v___x_5031_);
v_bkt_x27_5033_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg(v_a_4989_, v_a_4991_, v_bkt_5009_);
v___x_5040_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2___redArg(v_a_4991_, v_bkt_x27_5033_);
if (v___x_5040_ == 0)
{
lean_object* v___x_5041_; lean_object* v___x_5042_; 
v___x_5041_ = lean_unsigned_to_nat(1u);
v___x_5042_ = lean_nat_sub(v_size_4992_, v___x_5041_);
lean_dec(v_size_4992_);
v___y_5035_ = v___x_5042_;
goto v___jp_5034_;
}
else
{
v___y_5035_ = v_size_4992_;
goto v___jp_5034_;
}
v___jp_5034_:
{
lean_object* v___x_5036_; lean_object* v___x_5038_; 
v___x_5036_ = lean_array_uset(v_buckets_x27_5032_, v___x_5008_, v_bkt_x27_5033_);
if (v_isShared_4996_ == 0)
{
lean_ctor_set(v___x_4995_, 1, v___x_5036_);
lean_ctor_set(v___x_4995_, 0, v___y_5035_);
v___x_5038_ = v___x_4995_;
goto v_reusejp_5037_;
}
else
{
lean_object* v_reuseFailAlloc_5039_; 
v_reuseFailAlloc_5039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5039_, 0, v___y_5035_);
lean_ctor_set(v_reuseFailAlloc_5039_, 1, v___x_5036_);
v___x_5038_ = v_reuseFailAlloc_5039_;
goto v_reusejp_5037_;
}
v_reusejp_5037_:
{
return v___x_5038_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0___redArg___boxed(lean_object* v_a_5044_, lean_object* v_m_5045_, lean_object* v_a_5046_){
_start:
{
uint64_t v_a_boxed_5047_; lean_object* v_res_5048_; 
v_a_boxed_5047_ = lean_unbox_uint64(v_a_5046_);
lean_dec_ref(v_a_5046_);
v_res_5048_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0___redArg(v_a_5044_, v_m_5045_, v_a_boxed_5047_);
return v_res_5048_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1___redArg(lean_object* v_key_5049_, lean_object* v_as_5050_, size_t v_sz_5051_, size_t v_i_5052_, lean_object* v_b_5053_){
_start:
{
uint8_t v___x_5054_; 
v___x_5054_ = lean_usize_dec_lt(v_i_5052_, v_sz_5051_);
if (v___x_5054_ == 0)
{
lean_dec_ref(v_key_5049_);
return v_b_5053_;
}
else
{
lean_object* v_a_5055_; lean_object* v___x_5056_; uint64_t v___x_5057_; lean_object* v___x_5058_; size_t v___x_5059_; size_t v___x_5060_; 
v_a_5055_ = lean_array_uget_borrowed(v_as_5050_, v_i_5052_);
lean_inc_ref(v_key_5049_);
lean_inc_n(v_a_5055_, 2);
v___x_5056_ = lean_apply_1(v_key_5049_, v_a_5055_);
v___x_5057_ = lean_unbox_uint64(v___x_5056_);
lean_dec_ref(v___x_5056_);
v___x_5058_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0___redArg(v_a_5055_, v_b_5053_, v___x_5057_);
v___x_5059_ = ((size_t)1ULL);
v___x_5060_ = lean_usize_add(v_i_5052_, v___x_5059_);
v_i_5052_ = v___x_5060_;
v_b_5053_ = v___x_5058_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1___redArg___boxed(lean_object* v_key_5062_, lean_object* v_as_5063_, lean_object* v_sz_5064_, lean_object* v_i_5065_, lean_object* v_b_5066_){
_start:
{
size_t v_sz_boxed_5067_; size_t v_i_boxed_5068_; lean_object* v_res_5069_; 
v_sz_boxed_5067_ = lean_unbox_usize(v_sz_5064_);
lean_dec(v_sz_5064_);
v_i_boxed_5068_ = lean_unbox_usize(v_i_5065_);
lean_dec(v_i_5065_);
v_res_5069_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1___redArg(v_key_5062_, v_as_5063_, v_sz_boxed_5067_, v_i_boxed_5068_, v_b_5066_);
lean_dec_ref(v_as_5063_);
return v_res_5069_;
}
}
static lean_object* _init_l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_5070_; lean_object* v___x_5071_; lean_object* v___x_5072_; 
v___x_5070_ = lean_box(0);
v___x_5071_ = lean_unsigned_to_nat(16u);
v___x_5072_ = lean_mk_array(v___x_5071_, v___x_5070_);
return v___x_5072_;
}
}
static lean_object* _init_l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_5073_; lean_object* v___x_5074_; lean_object* v_groups_5075_; 
v___x_5073_ = lean_obj_once(&l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__0, &l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__0_once, _init_l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__0);
v___x_5074_ = lean_unsigned_to_nat(0u);
v_groups_5075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_groups_5075_, 0, v___x_5074_);
lean_ctor_set(v_groups_5075_, 1, v___x_5073_);
return v_groups_5075_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg(lean_object* v_key_5076_, lean_object* v_xs_5077_){
_start:
{
lean_object* v_groups_5078_; size_t v_sz_5079_; size_t v___x_5080_; lean_object* v___x_5081_; 
v_groups_5078_ = lean_obj_once(&l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__1, &l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__1_once, _init_l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__1);
v_sz_5079_ = lean_array_size(v_xs_5077_);
v___x_5080_ = ((size_t)0ULL);
v___x_5081_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1___redArg(v_key_5076_, v_xs_5077_, v_sz_5079_, v___x_5080_, v_groups_5078_);
return v___x_5081_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___boxed(lean_object* v_key_5082_, lean_object* v_xs_5083_){
_start:
{
lean_object* v_res_5084_; 
v_res_5084_ = l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg(v_key_5082_, v_xs_5083_);
lean_dec_ref(v_xs_5083_);
return v_res_5084_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg___lam__0(lean_object* v_x_5085_, lean_object* v_x_5086_){
_start:
{
lean_object* v_fst_5087_; lean_object* v_fst_5088_; uint64_t v___x_5089_; uint64_t v___x_5090_; uint8_t v___x_5091_; 
v_fst_5087_ = lean_ctor_get(v_x_5085_, 0);
v_fst_5088_ = lean_ctor_get(v_x_5086_, 0);
v___x_5089_ = lean_unbox_uint64(v_fst_5087_);
v___x_5090_ = lean_unbox_uint64(v_fst_5088_);
v___x_5091_ = lean_uint64_dec_lt(v___x_5089_, v___x_5090_);
return v___x_5091_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg___lam__0___boxed(lean_object* v_x_5092_, lean_object* v_x_5093_){
_start:
{
uint8_t v_res_5094_; lean_object* v_r_5095_; 
v_res_5094_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg___lam__0(v_x_5092_, v_x_5093_);
lean_dec_ref(v_x_5093_);
lean_dec_ref(v_x_5092_);
v_r_5095_ = lean_box(v_res_5094_);
return v_r_5095_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9_spec__12___redArg(lean_object* v_hi_5096_, lean_object* v_pivot_5097_, lean_object* v_as_5098_, lean_object* v_i_5099_, lean_object* v_k_5100_){
_start:
{
uint8_t v___x_5101_; 
v___x_5101_ = lean_nat_dec_lt(v_k_5100_, v_hi_5096_);
if (v___x_5101_ == 0)
{
lean_object* v___x_5102_; lean_object* v___x_5103_; 
lean_dec(v_k_5100_);
v___x_5102_ = lean_array_fswap(v_as_5098_, v_i_5099_, v_hi_5096_);
v___x_5103_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5103_, 0, v_i_5099_);
lean_ctor_set(v___x_5103_, 1, v___x_5102_);
return v___x_5103_;
}
else
{
lean_object* v___x_5104_; lean_object* v_fst_5105_; lean_object* v_fst_5106_; uint64_t v___x_5107_; uint64_t v___x_5108_; uint8_t v___x_5109_; 
v___x_5104_ = lean_array_fget_borrowed(v_as_5098_, v_k_5100_);
v_fst_5105_ = lean_ctor_get(v___x_5104_, 0);
v_fst_5106_ = lean_ctor_get(v_pivot_5097_, 0);
v___x_5107_ = lean_unbox_uint64(v_fst_5105_);
v___x_5108_ = lean_unbox_uint64(v_fst_5106_);
v___x_5109_ = lean_uint64_dec_lt(v___x_5107_, v___x_5108_);
if (v___x_5109_ == 0)
{
lean_object* v___x_5110_; lean_object* v___x_5111_; 
v___x_5110_ = lean_unsigned_to_nat(1u);
v___x_5111_ = lean_nat_add(v_k_5100_, v___x_5110_);
lean_dec(v_k_5100_);
v_k_5100_ = v___x_5111_;
goto _start;
}
else
{
lean_object* v___x_5113_; lean_object* v___x_5114_; lean_object* v___x_5115_; lean_object* v___x_5116_; 
v___x_5113_ = lean_array_fswap(v_as_5098_, v_i_5099_, v_k_5100_);
v___x_5114_ = lean_unsigned_to_nat(1u);
v___x_5115_ = lean_nat_add(v_i_5099_, v___x_5114_);
lean_dec(v_i_5099_);
v___x_5116_ = lean_nat_add(v_k_5100_, v___x_5114_);
lean_dec(v_k_5100_);
v_as_5098_ = v___x_5113_;
v_i_5099_ = v___x_5115_;
v_k_5100_ = v___x_5116_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9_spec__12___redArg___boxed(lean_object* v_hi_5118_, lean_object* v_pivot_5119_, lean_object* v_as_5120_, lean_object* v_i_5121_, lean_object* v_k_5122_){
_start:
{
lean_object* v_res_5123_; 
v_res_5123_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9_spec__12___redArg(v_hi_5118_, v_pivot_5119_, v_as_5120_, v_i_5121_, v_k_5122_);
lean_dec_ref(v_pivot_5119_);
lean_dec(v_hi_5118_);
return v_res_5123_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg(lean_object* v_n_5124_, lean_object* v_as_5125_, lean_object* v_lo_5126_, lean_object* v_hi_5127_){
_start:
{
lean_object* v___y_5129_; uint8_t v___x_5139_; 
v___x_5139_ = lean_nat_dec_lt(v_lo_5126_, v_hi_5127_);
if (v___x_5139_ == 0)
{
lean_dec(v_lo_5126_);
return v_as_5125_;
}
else
{
lean_object* v___x_5140_; lean_object* v___x_5141_; lean_object* v_mid_5142_; lean_object* v___y_5144_; lean_object* v___y_5150_; lean_object* v___x_5155_; lean_object* v___x_5156_; uint8_t v___x_5157_; 
v___x_5140_ = lean_nat_add(v_lo_5126_, v_hi_5127_);
v___x_5141_ = lean_unsigned_to_nat(1u);
v_mid_5142_ = lean_nat_shiftr(v___x_5140_, v___x_5141_);
lean_dec(v___x_5140_);
v___x_5155_ = lean_array_fget_borrowed(v_as_5125_, v_mid_5142_);
v___x_5156_ = lean_array_fget_borrowed(v_as_5125_, v_lo_5126_);
v___x_5157_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg___lam__0(v___x_5155_, v___x_5156_);
if (v___x_5157_ == 0)
{
v___y_5150_ = v_as_5125_;
goto v___jp_5149_;
}
else
{
lean_object* v___x_5158_; 
v___x_5158_ = lean_array_fswap(v_as_5125_, v_lo_5126_, v_mid_5142_);
v___y_5150_ = v___x_5158_;
goto v___jp_5149_;
}
v___jp_5143_:
{
lean_object* v___x_5145_; lean_object* v___x_5146_; uint8_t v___x_5147_; 
v___x_5145_ = lean_array_fget_borrowed(v___y_5144_, v_mid_5142_);
v___x_5146_ = lean_array_fget_borrowed(v___y_5144_, v_hi_5127_);
v___x_5147_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg___lam__0(v___x_5145_, v___x_5146_);
if (v___x_5147_ == 0)
{
lean_dec(v_mid_5142_);
v___y_5129_ = v___y_5144_;
goto v___jp_5128_;
}
else
{
lean_object* v___x_5148_; 
v___x_5148_ = lean_array_fswap(v___y_5144_, v_mid_5142_, v_hi_5127_);
lean_dec(v_mid_5142_);
v___y_5129_ = v___x_5148_;
goto v___jp_5128_;
}
}
v___jp_5149_:
{
lean_object* v___x_5151_; lean_object* v___x_5152_; uint8_t v___x_5153_; 
v___x_5151_ = lean_array_fget_borrowed(v___y_5150_, v_hi_5127_);
v___x_5152_ = lean_array_fget_borrowed(v___y_5150_, v_lo_5126_);
v___x_5153_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg___lam__0(v___x_5151_, v___x_5152_);
if (v___x_5153_ == 0)
{
v___y_5144_ = v___y_5150_;
goto v___jp_5143_;
}
else
{
lean_object* v___x_5154_; 
v___x_5154_ = lean_array_fswap(v___y_5150_, v_lo_5126_, v_hi_5127_);
v___y_5144_ = v___x_5154_;
goto v___jp_5143_;
}
}
}
v___jp_5128_:
{
lean_object* v_pivot_5130_; lean_object* v___x_5131_; lean_object* v_fst_5132_; lean_object* v_snd_5133_; uint8_t v___x_5134_; 
v_pivot_5130_ = lean_array_fget(v___y_5129_, v_hi_5127_);
lean_inc_n(v_lo_5126_, 2);
v___x_5131_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9_spec__12___redArg(v_hi_5127_, v_pivot_5130_, v___y_5129_, v_lo_5126_, v_lo_5126_);
lean_dec(v_pivot_5130_);
v_fst_5132_ = lean_ctor_get(v___x_5131_, 0);
lean_inc(v_fst_5132_);
v_snd_5133_ = lean_ctor_get(v___x_5131_, 1);
lean_inc(v_snd_5133_);
lean_dec_ref(v___x_5131_);
v___x_5134_ = lean_nat_dec_le(v_hi_5127_, v_fst_5132_);
if (v___x_5134_ == 0)
{
lean_object* v___x_5135_; lean_object* v___x_5136_; lean_object* v___x_5137_; 
v___x_5135_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg(v_n_5124_, v_snd_5133_, v_lo_5126_, v_fst_5132_);
v___x_5136_ = lean_unsigned_to_nat(1u);
v___x_5137_ = lean_nat_add(v_fst_5132_, v___x_5136_);
lean_dec(v_fst_5132_);
v_as_5125_ = v___x_5135_;
v_lo_5126_ = v___x_5137_;
goto _start;
}
else
{
lean_dec(v_fst_5132_);
lean_dec(v_lo_5126_);
return v_snd_5133_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg___boxed(lean_object* v_n_5159_, lean_object* v_as_5160_, lean_object* v_lo_5161_, lean_object* v_hi_5162_){
_start:
{
lean_object* v_res_5163_; 
v_res_5163_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg(v_n_5159_, v_as_5160_, v_lo_5161_, v_hi_5162_);
lean_dec(v_hi_5162_);
lean_dec(v_n_5159_);
return v_res_5163_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Firefox_Profile_export_spec__10(lean_object* v_x_5164_, lean_object* v_x_5165_){
_start:
{
if (!lean_is_scalar(v_x_5165_))
{
lean_object* v_key_5166_; lean_object* v_value_5167_; lean_object* v_tail_5168_; lean_object* v___x_5169_; lean_object* v___x_5170_; 
v_key_5166_ = lean_ctor_get(v_x_5165_, 0);
v_value_5167_ = lean_ctor_get(v_x_5165_, 1);
v_tail_5168_ = lean_ctor_get(v_x_5165_, 2);
lean_inc(v_value_5167_);
lean_inc(v_key_5166_);
v___x_5169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5169_, 0, v_key_5166_);
lean_ctor_set(v___x_5169_, 1, v_value_5167_);
v___x_5170_ = lean_array_push(v_x_5164_, v___x_5169_);
v_x_5164_ = v___x_5170_;
v_x_5165_ = v_tail_5168_;
goto _start;
}
else
{
return v_x_5164_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Firefox_Profile_export_spec__10___boxed(lean_object* v_x_5172_, lean_object* v_x_5173_){
_start:
{
lean_object* v_res_5174_; 
v_res_5174_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Firefox_Profile_export_spec__10(v_x_5172_, v_x_5173_);
lean_dec(v_x_5173_);
return v_res_5174_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__11(lean_object* v_as_5175_, size_t v_i_5176_, size_t v_stop_5177_, lean_object* v_b_5178_){
_start:
{
uint8_t v___x_5179_; 
v___x_5179_ = lean_usize_dec_eq(v_i_5176_, v_stop_5177_);
if (v___x_5179_ == 0)
{
lean_object* v___x_5180_; lean_object* v___x_5181_; size_t v___x_5182_; size_t v___x_5183_; 
v___x_5180_ = lean_array_uget_borrowed(v_as_5175_, v_i_5176_);
v___x_5181_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Firefox_Profile_export_spec__10(v_b_5178_, v___x_5180_);
v___x_5182_ = ((size_t)1ULL);
v___x_5183_ = lean_usize_add(v_i_5176_, v___x_5182_);
v_i_5176_ = v___x_5183_;
v_b_5178_ = v___x_5181_;
goto _start;
}
else
{
return v_b_5178_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__11___boxed(lean_object* v_as_5185_, lean_object* v_i_5186_, lean_object* v_stop_5187_, lean_object* v_b_5188_){
_start:
{
size_t v_i_boxed_5189_; size_t v_stop_boxed_5190_; lean_object* v_res_5191_; 
v_i_boxed_5189_ = lean_unbox_usize(v_i_5186_);
lean_dec(v_i_5186_);
v_stop_boxed_5190_ = lean_unbox_usize(v_stop_5187_);
lean_dec(v_stop_5187_);
v_res_5191_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__11(v_as_5185_, v_i_boxed_5189_, v_stop_boxed_5190_, v_b_5188_);
lean_dec_ref(v_as_5185_);
return v_res_5191_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__8(size_t v_sz_5192_, size_t v_i_5193_, lean_object* v_bs_5194_){
_start:
{
uint8_t v___x_5195_; 
v___x_5195_ = lean_usize_dec_lt(v_i_5193_, v_sz_5192_);
if (v___x_5195_ == 0)
{
return v_bs_5194_;
}
else
{
lean_object* v_v_5196_; lean_object* v_toThread_5197_; lean_object* v___x_5198_; lean_object* v_bs_x27_5199_; size_t v___x_5200_; size_t v___x_5201_; lean_object* v___x_5202_; 
v_v_5196_ = lean_array_uget_borrowed(v_bs_5194_, v_i_5193_);
v_toThread_5197_ = lean_ctor_get(v_v_5196_, 0);
lean_inc_ref(v_toThread_5197_);
v___x_5198_ = lean_unsigned_to_nat(0u);
v_bs_x27_5199_ = lean_array_uset(v_bs_5194_, v_i_5193_, v___x_5198_);
v___x_5200_ = ((size_t)1ULL);
v___x_5201_ = lean_usize_add(v_i_5193_, v___x_5200_);
v___x_5202_ = lean_array_uset(v_bs_x27_5199_, v_i_5193_, v_toThread_5197_);
v_i_5193_ = v___x_5201_;
v_bs_5194_ = v___x_5202_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__8___boxed(lean_object* v_sz_5204_, lean_object* v_i_5205_, lean_object* v_bs_5206_){
_start:
{
size_t v_sz_boxed_5207_; size_t v_i_boxed_5208_; lean_object* v_res_5209_; 
v_sz_boxed_5207_ = lean_unbox_usize(v_sz_5204_);
lean_dec(v_sz_5204_);
v_i_boxed_5208_ = lean_unbox_usize(v_i_5205_);
lean_dec(v_i_5205_);
v_res_5209_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__8(v_sz_boxed_5207_, v_i_boxed_5208_, v_bs_5206_);
return v_res_5209_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_Profile_export(lean_object* v_name_5217_, double v_startTime_5218_, lean_object* v_traceStates_5219_, lean_object* v_opts_5220_){
_start:
{
lean_object* v___f_5222_; lean_object* v_tids_5223_; lean_object* v___x_5224_; lean_object* v_size_5225_; lean_object* v_buckets_5226_; double v___x_5227_; double v___x_5228_; double v___x_5229_; lean_object* v___y_5231_; lean_object* v___y_5232_; lean_object* v___y_5265_; lean_object* v___y_5266_; lean_object* v___y_5267_; lean_object* v___y_5268_; lean_object* v___y_5269_; lean_object* v___y_5272_; lean_object* v___y_5273_; lean_object* v___y_5274_; lean_object* v___y_5275_; lean_object* v___y_5276_; lean_object* v___y_5279_; lean_object* v___x_5286_; lean_object* v___x_5287_; lean_object* v___x_5288_; uint8_t v___x_5289_; 
v___f_5222_ = ((lean_object*)(l_Lean_Firefox_Profile_export___closed__0));
v_tids_5223_ = l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg(v___f_5222_, v_traceStates_5219_);
v___x_5224_ = lean_io_mono_nanos_now();
v_size_5225_ = lean_ctor_get(v_tids_5223_, 0);
lean_inc(v_size_5225_);
v_buckets_5226_ = lean_ctor_get(v_tids_5223_, 1);
lean_inc_ref(v_buckets_5226_);
lean_dec_ref(v_tids_5223_);
v___x_5227_ = lean_float_of_nat(v___x_5224_);
lean_dec(v___x_5224_);
v___x_5228_ = lean_float_of_bits(4741671816366391296ULL);
v___x_5229_ = lean_float_div(v___x_5227_, v___x_5228_);
v___x_5286_ = lean_mk_empty_array_with_capacity(v_size_5225_);
lean_dec(v_size_5225_);
v___x_5287_ = lean_unsigned_to_nat(0u);
v___x_5288_ = lean_array_get_size(v_buckets_5226_);
v___x_5289_ = lean_nat_dec_lt(v___x_5287_, v___x_5288_);
if (v___x_5289_ == 0)
{
lean_dec_ref(v_buckets_5226_);
v___y_5279_ = v___x_5286_;
goto v___jp_5278_;
}
else
{
size_t v___x_5290_; size_t v___x_5291_; lean_object* v___x_5292_; 
v___x_5290_ = ((size_t)0ULL);
v___x_5291_ = lean_usize_of_nat(v___x_5288_);
v___x_5292_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__11(v_buckets_5226_, v___x_5290_, v___x_5291_, v___x_5286_);
lean_dec_ref(v_buckets_5226_);
v___y_5279_ = v___x_5292_;
goto v___jp_5278_;
}
v___jp_5230_:
{
size_t v_sz_5233_; size_t v___x_5234_; lean_object* v___x_5235_; 
v_sz_5233_ = lean_array_size(v___y_5232_);
v___x_5234_ = ((size_t)0ULL);
v___x_5235_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7(v_opts_5220_, v_startTime_5218_, v___x_5229_, v_name_5217_, v_sz_5233_, v___x_5234_, v___y_5232_);
if (lean_ptr_tag(v___x_5235_) == 0)
{
lean_object* v_a_5236_; lean_object* v___x_5238_; uint8_t v_isShared_5239_; uint8_t v_isSharedCheck_5255_; 
v_a_5236_ = lean_ctor_get(v___x_5235_, 0);
v_isSharedCheck_5255_ = !lean_is_exclusive(v___x_5235_);
if (v_isSharedCheck_5255_ == 0)
{
v___x_5238_ = v___x_5235_;
v_isShared_5239_ = v_isSharedCheck_5255_;
goto v_resetjp_5237_;
}
else
{
lean_inc(v_a_5236_);
lean_dec(v___x_5235_);
v___x_5238_ = lean_box(0);
v_isShared_5239_ = v_isSharedCheck_5255_;
goto v_resetjp_5237_;
}
v_resetjp_5237_:
{
double v___x_5240_; double v___x_5241_; double v___x_5242_; lean_object* v___x_5243_; lean_object* v___x_5244_; lean_object* v___x_5245_; lean_object* v___x_5246_; lean_object* v___x_5247_; lean_object* v___x_5248_; size_t v_sz_5249_; lean_object* v___x_5250_; lean_object* v___x_5251_; lean_object* v___x_5253_; 
v___x_5240_ = lean_float_of_bits(0ULL);
v___x_5241_ = lean_float_of_bits(4652007308841189376ULL);
v___x_5242_ = lean_float_mul(v_startTime_5218_, v___x_5241_);
v___x_5243_ = ((lean_object*)(l_Lean_Firefox_categories));
v___x_5244_ = ((lean_object*)(l_Lean_Firefox_Profile_export___closed__1));
v___x_5245_ = lean_unsigned_to_nat(48u);
v___x_5246_ = lean_mk_empty_array_with_capacity(v___y_5231_);
v___x_5247_ = ((lean_object*)(l_Lean_Firefox_Profile_export___closed__4));
lean_inc_ref(v___x_5246_);
v___x_5248_ = lean_alloc_ctor(0, 6, 16);
lean_ctor_set(v___x_5248_, 0, v___x_5243_);
lean_ctor_set(v___x_5248_, 1, v___y_5231_);
lean_ctor_set(v___x_5248_, 2, v___x_5244_);
lean_ctor_set(v___x_5248_, 3, v___x_5245_);
lean_ctor_set(v___x_5248_, 4, v___x_5246_);
lean_ctor_set(v___x_5248_, 5, v___x_5247_);
lean_ctor_set_float(v___x_5248_, sizeof(void*)*6, v___x_5240_);
lean_ctor_set_float(v___x_5248_, sizeof(void*)*6 + 8, v___x_5242_);
v_sz_5249_ = lean_array_size(v_a_5236_);
v___x_5250_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__8(v_sz_5249_, v___x_5234_, v_a_5236_);
v___x_5251_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5251_, 0, v___x_5248_);
lean_ctor_set(v___x_5251_, 1, v___x_5246_);
lean_ctor_set(v___x_5251_, 2, v___x_5250_);
if (v_isShared_5239_ == 0)
{
lean_ctor_set(v___x_5238_, 0, v___x_5251_);
v___x_5253_ = v___x_5238_;
goto v_reusejp_5252_;
}
else
{
lean_object* v_reuseFailAlloc_5254_; 
v_reuseFailAlloc_5254_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5254_, 0, v___x_5251_);
v___x_5253_ = v_reuseFailAlloc_5254_;
goto v_reusejp_5252_;
}
v_reusejp_5252_:
{
return v___x_5253_;
}
}
}
else
{
lean_object* v_a_5256_; lean_object* v___x_5258_; uint8_t v_isShared_5259_; uint8_t v_isSharedCheck_5263_; 
lean_dec(v___y_5231_);
v_a_5256_ = lean_ctor_get(v___x_5235_, 0);
v_isSharedCheck_5263_ = !lean_is_exclusive(v___x_5235_);
if (v_isSharedCheck_5263_ == 0)
{
v___x_5258_ = v___x_5235_;
v_isShared_5259_ = v_isSharedCheck_5263_;
goto v_resetjp_5257_;
}
else
{
lean_inc(v_a_5256_);
lean_dec(v___x_5235_);
v___x_5258_ = lean_box(0);
v_isShared_5259_ = v_isSharedCheck_5263_;
goto v_resetjp_5257_;
}
v_resetjp_5257_:
{
lean_object* v___x_5261_; 
if (v_isShared_5259_ == 0)
{
v___x_5261_ = v___x_5258_;
goto v_reusejp_5260_;
}
else
{
lean_object* v_reuseFailAlloc_5262_; 
v_reuseFailAlloc_5262_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5262_, 0, v_a_5256_);
v___x_5261_ = v_reuseFailAlloc_5262_;
goto v_reusejp_5260_;
}
v_reusejp_5260_:
{
return v___x_5261_;
}
}
}
}
v___jp_5264_:
{
lean_object* v___x_5270_; 
v___x_5270_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg(v___y_5268_, v___y_5267_, v___y_5265_, v___y_5269_);
lean_dec(v___y_5269_);
lean_dec(v___y_5268_);
v___y_5231_ = v___y_5266_;
v___y_5232_ = v___x_5270_;
goto v___jp_5230_;
}
v___jp_5271_:
{
uint8_t v___x_5277_; 
v___x_5277_ = lean_nat_dec_le(v___y_5276_, v___y_5272_);
if (v___x_5277_ == 0)
{
lean_dec(v___y_5272_);
lean_inc(v___y_5276_);
v___y_5265_ = v___y_5276_;
v___y_5266_ = v___y_5273_;
v___y_5267_ = v___y_5275_;
v___y_5268_ = v___y_5274_;
v___y_5269_ = v___y_5276_;
goto v___jp_5264_;
}
else
{
v___y_5265_ = v___y_5276_;
v___y_5266_ = v___y_5273_;
v___y_5267_ = v___y_5275_;
v___y_5268_ = v___y_5274_;
v___y_5269_ = v___y_5272_;
goto v___jp_5264_;
}
}
v___jp_5278_:
{
lean_object* v___x_5280_; lean_object* v___x_5281_; uint8_t v___x_5282_; 
v___x_5280_ = lean_unsigned_to_nat(0u);
v___x_5281_ = lean_array_get_size(v___y_5279_);
v___x_5282_ = lean_nat_dec_eq(v___x_5281_, v___x_5280_);
if (v___x_5282_ == 0)
{
lean_object* v___x_5283_; lean_object* v___x_5284_; uint8_t v___x_5285_; 
v___x_5283_ = lean_unsigned_to_nat(1u);
v___x_5284_ = lean_nat_sub(v___x_5281_, v___x_5283_);
v___x_5285_ = lean_nat_dec_le(v___x_5280_, v___x_5284_);
if (v___x_5285_ == 0)
{
lean_inc(v___x_5284_);
v___y_5272_ = v___x_5284_;
v___y_5273_ = v___x_5280_;
v___y_5274_ = v___x_5281_;
v___y_5275_ = v___y_5279_;
v___y_5276_ = v___x_5284_;
goto v___jp_5271_;
}
else
{
v___y_5272_ = v___x_5284_;
v___y_5273_ = v___x_5280_;
v___y_5274_ = v___x_5281_;
v___y_5275_ = v___y_5279_;
v___y_5276_ = v___x_5280_;
goto v___jp_5271_;
}
}
else
{
v___y_5231_ = v___x_5280_;
v___y_5232_ = v___y_5279_;
goto v___jp_5230_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_Profile_export___boxed(lean_object* v_name_5293_, lean_object* v_startTime_5294_, lean_object* v_traceStates_5295_, lean_object* v_opts_5296_, lean_object* v_a_5297_){
_start:
{
double v_startTime_boxed_5298_; lean_object* v_res_5299_; 
v_startTime_boxed_5298_ = lean_unbox_float(v_startTime_5294_);
lean_dec_ref(v_startTime_5294_);
v_res_5299_ = l_Lean_Firefox_Profile_export(v_name_5293_, v_startTime_boxed_5298_, v_traceStates_5295_, v_opts_5296_);
lean_dec_ref(v_opts_5296_);
lean_dec_ref(v_traceStates_5295_);
return v_res_5299_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0(lean_object* v_00_u03b2_5300_, lean_object* v_key_5301_, lean_object* v_xs_5302_){
_start:
{
lean_object* v___x_5303_; 
v___x_5303_ = l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg(v_key_5301_, v_xs_5302_);
return v___x_5303_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___boxed(lean_object* v_00_u03b2_5304_, lean_object* v_key_5305_, lean_object* v_xs_5306_){
_start:
{
lean_object* v_res_5307_; 
v_res_5307_ = l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0(v_00_u03b2_5304_, v_key_5305_, v_xs_5306_);
lean_dec_ref(v_xs_5306_);
return v_res_5307_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6(lean_object* v_n_5308_, lean_object* v_as_5309_, lean_object* v_lo_5310_, lean_object* v_hi_5311_, lean_object* v_w_5312_, lean_object* v_hlo_5313_, lean_object* v_hhi_5314_){
_start:
{
lean_object* v___x_5315_; 
v___x_5315_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg(v_n_5308_, v_as_5309_, v_lo_5310_, v_hi_5311_);
return v___x_5315_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___boxed(lean_object* v_n_5316_, lean_object* v_as_5317_, lean_object* v_lo_5318_, lean_object* v_hi_5319_, lean_object* v_w_5320_, lean_object* v_hlo_5321_, lean_object* v_hhi_5322_){
_start:
{
lean_object* v_res_5323_; 
v_res_5323_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6(v_n_5316_, v_as_5317_, v_lo_5318_, v_hi_5319_, v_w_5320_, v_hlo_5321_, v_hhi_5322_);
lean_dec(v_hi_5319_);
lean_dec(v_n_5316_);
return v_res_5323_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9(lean_object* v_n_5324_, lean_object* v_as_5325_, lean_object* v_lo_5326_, lean_object* v_hi_5327_, lean_object* v_w_5328_, lean_object* v_hlo_5329_, lean_object* v_hhi_5330_){
_start:
{
lean_object* v___x_5331_; 
v___x_5331_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg(v_n_5324_, v_as_5325_, v_lo_5326_, v_hi_5327_);
return v___x_5331_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___boxed(lean_object* v_n_5332_, lean_object* v_as_5333_, lean_object* v_lo_5334_, lean_object* v_hi_5335_, lean_object* v_w_5336_, lean_object* v_hlo_5337_, lean_object* v_hhi_5338_){
_start:
{
lean_object* v_res_5339_; 
v_res_5339_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9(v_n_5332_, v_as_5333_, v_lo_5334_, v_hi_5335_, v_w_5336_, v_hlo_5337_, v_hhi_5338_);
lean_dec(v_hi_5335_);
lean_dec(v_n_5332_);
return v_res_5339_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0(lean_object* v_00_u03b2_5340_, lean_object* v_a_5341_, lean_object* v_m_5342_, uint64_t v_a_5343_){
_start:
{
lean_object* v___x_5344_; 
v___x_5344_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0___redArg(v_a_5341_, v_m_5342_, v_a_5343_);
return v___x_5344_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0___boxed(lean_object* v_00_u03b2_5345_, lean_object* v_a_5346_, lean_object* v_m_5347_, lean_object* v_a_5348_){
_start:
{
uint64_t v_a_boxed_5349_; lean_object* v_res_5350_; 
v_a_boxed_5349_ = lean_unbox_uint64(v_a_5348_);
lean_dec_ref(v_a_5348_);
v_res_5350_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0(v_00_u03b2_5345_, v_a_5346_, v_m_5347_, v_a_boxed_5349_);
return v_res_5350_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1(lean_object* v_00_u03b2_5351_, lean_object* v_key_5352_, lean_object* v_as_5353_, size_t v_sz_5354_, size_t v_i_5355_, lean_object* v_b_5356_){
_start:
{
lean_object* v___x_5357_; 
v___x_5357_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1___redArg(v_key_5352_, v_as_5353_, v_sz_5354_, v_i_5355_, v_b_5356_);
return v___x_5357_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1___boxed(lean_object* v_00_u03b2_5358_, lean_object* v_key_5359_, lean_object* v_as_5360_, lean_object* v_sz_5361_, lean_object* v_i_5362_, lean_object* v_b_5363_){
_start:
{
size_t v_sz_boxed_5364_; size_t v_i_boxed_5365_; lean_object* v_res_5366_; 
v_sz_boxed_5364_ = lean_unbox_usize(v_sz_5361_);
lean_dec(v_sz_5361_);
v_i_boxed_5365_ = lean_unbox_usize(v_i_5362_);
lean_dec(v_i_5362_);
v_res_5366_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1(v_00_u03b2_5358_, v_key_5359_, v_as_5360_, v_sz_boxed_5364_, v_i_boxed_5365_, v_b_5363_);
lean_dec_ref(v_as_5360_);
return v_res_5366_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6_spec__8(lean_object* v_n_5367_, lean_object* v_lo_5368_, lean_object* v_hi_5369_, lean_object* v_hhi_5370_, lean_object* v_pivot_5371_, lean_object* v_as_5372_, lean_object* v_i_5373_, lean_object* v_k_5374_, lean_object* v_ilo_5375_, lean_object* v_ik_5376_, lean_object* v_w_5377_){
_start:
{
lean_object* v___x_5378_; 
v___x_5378_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6_spec__8___redArg(v_hi_5369_, v_pivot_5371_, v_as_5372_, v_i_5373_, v_k_5374_);
return v___x_5378_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6_spec__8___boxed(lean_object* v_n_5379_, lean_object* v_lo_5380_, lean_object* v_hi_5381_, lean_object* v_hhi_5382_, lean_object* v_pivot_5383_, lean_object* v_as_5384_, lean_object* v_i_5385_, lean_object* v_k_5386_, lean_object* v_ilo_5387_, lean_object* v_ik_5388_, lean_object* v_w_5389_){
_start:
{
lean_object* v_res_5390_; 
v_res_5390_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6_spec__8(v_n_5379_, v_lo_5380_, v_hi_5381_, v_hhi_5382_, v_pivot_5383_, v_as_5384_, v_i_5385_, v_k_5386_, v_ilo_5387_, v_ik_5388_, v_w_5389_);
lean_dec_ref(v_pivot_5383_);
lean_dec(v_hi_5381_);
lean_dec(v_lo_5380_);
lean_dec(v_n_5379_);
return v_res_5390_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9_spec__12(lean_object* v_n_5391_, lean_object* v_lo_5392_, lean_object* v_hi_5393_, lean_object* v_hhi_5394_, lean_object* v_pivot_5395_, lean_object* v_as_5396_, lean_object* v_i_5397_, lean_object* v_k_5398_, lean_object* v_ilo_5399_, lean_object* v_ik_5400_, lean_object* v_w_5401_){
_start:
{
lean_object* v___x_5402_; 
v___x_5402_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9_spec__12___redArg(v_hi_5393_, v_pivot_5395_, v_as_5396_, v_i_5397_, v_k_5398_);
return v___x_5402_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9_spec__12___boxed(lean_object* v_n_5403_, lean_object* v_lo_5404_, lean_object* v_hi_5405_, lean_object* v_hhi_5406_, lean_object* v_pivot_5407_, lean_object* v_as_5408_, lean_object* v_i_5409_, lean_object* v_k_5410_, lean_object* v_ilo_5411_, lean_object* v_ik_5412_, lean_object* v_w_5413_){
_start:
{
lean_object* v_res_5414_; 
v_res_5414_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9_spec__12(v_n_5403_, v_lo_5404_, v_hi_5405_, v_hhi_5406_, v_pivot_5407_, v_as_5408_, v_i_5409_, v_k_5410_, v_ilo_5411_, v_ik_5412_, v_w_5413_);
lean_dec_ref(v_pivot_5407_);
lean_dec(v_hi_5405_);
lean_dec(v_lo_5404_);
lean_dec(v_n_5403_);
return v_res_5414_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_5415_, uint64_t v_a_5416_, lean_object* v_x_5417_){
_start:
{
uint8_t v___x_5418_; 
v___x_5418_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2___redArg(v_a_5416_, v_x_5417_);
return v___x_5418_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_5419_, lean_object* v_a_5420_, lean_object* v_x_5421_){
_start:
{
uint64_t v_a_boxed_5422_; uint8_t v_res_5423_; lean_object* v_r_5424_; 
v_a_boxed_5422_ = lean_unbox_uint64(v_a_5420_);
lean_dec_ref(v_a_5420_);
v_res_5423_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2(v_00_u03b2_5419_, v_a_boxed_5422_, v_x_5421_);
lean_dec(v_x_5421_);
v_r_5424_ = lean_box(v_res_5423_);
return v_r_5424_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3(lean_object* v_00_u03b2_5425_, lean_object* v_data_5426_){
_start:
{
lean_object* v___x_5427_; 
v___x_5427_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3___redArg(v_data_5426_);
return v___x_5427_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4(lean_object* v_00_u03b2_5428_, lean_object* v_a_5429_, uint64_t v_a_5430_, lean_object* v_x_5431_){
_start:
{
lean_object* v___x_5432_; 
v___x_5432_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg(v_a_5429_, v_a_5430_, v_x_5431_);
return v___x_5432_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___boxed(lean_object* v_00_u03b2_5433_, lean_object* v_a_5434_, lean_object* v_a_5435_, lean_object* v_x_5436_){
_start:
{
uint64_t v_a_boxed_5437_; lean_object* v_res_5438_; 
v_a_boxed_5437_ = lean_unbox_uint64(v_a_5435_);
lean_dec_ref(v_a_5435_);
v_res_5438_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4(v_00_u03b2_5433_, v_a_5434_, v_a_boxed_5437_, v_x_5436_);
return v_res_5438_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14(lean_object* v_00_u03b2_5439_, lean_object* v_i_5440_, lean_object* v_source_5441_, lean_object* v_target_5442_){
_start:
{
lean_object* v___x_5443_; 
v___x_5443_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14___redArg(v_i_5440_, v_source_5441_, v_target_5442_);
return v___x_5443_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14_spec__18(lean_object* v_00_u03b2_5444_, lean_object* v_x_5445_, lean_object* v_x_5446_){
_start:
{
lean_object* v___x_5447_; 
v___x_5447_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14_spec__18___redArg(v_x_5445_, v_x_5446_);
return v___x_5447_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_getStrIdx(lean_object* v_s_5448_, lean_object* v_a_5449_){
_start:
{
lean_object* v_toThreadWithMaps_5450_; lean_object* v_sampleMap_5451_; lean_object* v_toThread_5452_; lean_object* v_stringMap_5453_; lean_object* v_funcMap_5454_; lean_object* v_stackMap_5455_; double v_lastTime_5456_; lean_object* v___x_5458_; uint8_t v_isShared_5459_; uint8_t v_isSharedCheck_5497_; 
v_toThreadWithMaps_5450_ = lean_ctor_get(v_a_5449_, 0);
lean_inc_ref(v_toThreadWithMaps_5450_);
v_sampleMap_5451_ = lean_ctor_get(v_a_5449_, 1);
v_toThread_5452_ = lean_ctor_get(v_toThreadWithMaps_5450_, 0);
v_stringMap_5453_ = lean_ctor_get(v_toThreadWithMaps_5450_, 1);
v_funcMap_5454_ = lean_ctor_get(v_toThreadWithMaps_5450_, 2);
v_stackMap_5455_ = lean_ctor_get(v_toThreadWithMaps_5450_, 3);
v_lastTime_5456_ = lean_ctor_get_float(v_toThreadWithMaps_5450_, sizeof(void*)*4);
v_isSharedCheck_5497_ = !lean_is_exclusive(v_toThreadWithMaps_5450_);
if (v_isSharedCheck_5497_ == 0)
{
v___x_5458_ = v_toThreadWithMaps_5450_;
v_isShared_5459_ = v_isSharedCheck_5497_;
goto v_resetjp_5457_;
}
else
{
lean_inc(v_stackMap_5455_);
lean_inc(v_funcMap_5454_);
lean_inc(v_stringMap_5453_);
lean_inc(v_toThread_5452_);
lean_dec(v_toThreadWithMaps_5450_);
v___x_5458_ = lean_box(0);
v_isShared_5459_ = v_isSharedCheck_5497_;
goto v_resetjp_5457_;
}
v_resetjp_5457_:
{
lean_object* v___x_5460_; 
v___x_5460_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6___redArg(v_stringMap_5453_, v_s_5448_);
if (lean_obj_tag(v___x_5460_) == 1)
{
lean_object* v_val_5461_; lean_object* v___x_5462_; 
lean_del_object(v___x_5458_);
lean_dec_ref(v_stackMap_5455_);
lean_dec_ref(v_funcMap_5454_);
lean_dec_ref(v_stringMap_5453_);
lean_dec_ref(v_toThread_5452_);
lean_dec_ref(v_s_5448_);
v_val_5461_ = lean_ctor_get(v___x_5460_, 0);
lean_inc(v_val_5461_);
lean_dec_ref_known(v___x_5460_, 1);
v___x_5462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5462_, 0, v_val_5461_);
lean_ctor_set(v___x_5462_, 1, v_a_5449_);
return v___x_5462_;
}
else
{
lean_object* v___x_5464_; uint8_t v_isShared_5465_; uint8_t v_isSharedCheck_5494_; 
lean_inc_ref(v_sampleMap_5451_);
lean_dec(v___x_5460_);
v_isSharedCheck_5494_ = !lean_is_exclusive(v_a_5449_);
if (v_isSharedCheck_5494_ == 0)
{
lean_object* v_unused_5495_; lean_object* v_unused_5496_; 
v_unused_5495_ = lean_ctor_get(v_a_5449_, 1);
lean_dec(v_unused_5495_);
v_unused_5496_ = lean_ctor_get(v_a_5449_, 0);
lean_dec(v_unused_5496_);
v___x_5464_ = v_a_5449_;
v_isShared_5465_ = v_isSharedCheck_5494_;
goto v_resetjp_5463_;
}
else
{
lean_dec(v_a_5449_);
v___x_5464_ = lean_box(0);
v_isShared_5465_ = v_isSharedCheck_5494_;
goto v_resetjp_5463_;
}
v_resetjp_5463_:
{
lean_object* v_size_5466_; lean_object* v_name_5467_; lean_object* v_processType_5468_; uint8_t v_isMainThread_5469_; lean_object* v_samples_5470_; lean_object* v_markers_5471_; lean_object* v_stackTable_5472_; lean_object* v_frameTable_5473_; lean_object* v_resourceTable_5474_; lean_object* v_nativeSymbols_5475_; lean_object* v_stringArray_5476_; lean_object* v_funcTable_5477_; lean_object* v___x_5479_; uint8_t v_isShared_5480_; uint8_t v_isSharedCheck_5493_; 
v_size_5466_ = lean_ctor_get(v_stringMap_5453_, 0);
lean_inc(v_size_5466_);
v_name_5467_ = lean_ctor_get(v_toThread_5452_, 0);
v_processType_5468_ = lean_ctor_get(v_toThread_5452_, 1);
v_isMainThread_5469_ = lean_ctor_get_uint8(v_toThread_5452_, sizeof(void*)*10);
v_samples_5470_ = lean_ctor_get(v_toThread_5452_, 2);
v_markers_5471_ = lean_ctor_get(v_toThread_5452_, 3);
v_stackTable_5472_ = lean_ctor_get(v_toThread_5452_, 4);
v_frameTable_5473_ = lean_ctor_get(v_toThread_5452_, 5);
v_resourceTable_5474_ = lean_ctor_get(v_toThread_5452_, 6);
v_nativeSymbols_5475_ = lean_ctor_get(v_toThread_5452_, 7);
v_stringArray_5476_ = lean_ctor_get(v_toThread_5452_, 8);
v_funcTable_5477_ = lean_ctor_get(v_toThread_5452_, 9);
v_isSharedCheck_5493_ = !lean_is_exclusive(v_toThread_5452_);
if (v_isSharedCheck_5493_ == 0)
{
v___x_5479_ = v_toThread_5452_;
v_isShared_5480_ = v_isSharedCheck_5493_;
goto v_resetjp_5478_;
}
else
{
lean_inc(v_funcTable_5477_);
lean_inc(v_stringArray_5476_);
lean_inc(v_nativeSymbols_5475_);
lean_inc(v_resourceTable_5474_);
lean_inc(v_frameTable_5473_);
lean_inc(v_stackTable_5472_);
lean_inc(v_markers_5471_);
lean_inc(v_samples_5470_);
lean_inc(v_processType_5468_);
lean_inc(v_name_5467_);
lean_dec(v_toThread_5452_);
v___x_5479_ = lean_box(0);
v_isShared_5480_ = v_isSharedCheck_5493_;
goto v_resetjp_5478_;
}
v_resetjp_5478_:
{
lean_object* v___x_5481_; lean_object* v___x_5483_; 
lean_inc_ref(v_s_5448_);
v___x_5481_ = lean_array_push(v_stringArray_5476_, v_s_5448_);
if (v_isShared_5480_ == 0)
{
lean_ctor_set(v___x_5479_, 8, v___x_5481_);
v___x_5483_ = v___x_5479_;
goto v_reusejp_5482_;
}
else
{
lean_object* v_reuseFailAlloc_5492_; 
v_reuseFailAlloc_5492_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_5492_, 0, v_name_5467_);
lean_ctor_set(v_reuseFailAlloc_5492_, 1, v_processType_5468_);
lean_ctor_set(v_reuseFailAlloc_5492_, 2, v_samples_5470_);
lean_ctor_set(v_reuseFailAlloc_5492_, 3, v_markers_5471_);
lean_ctor_set(v_reuseFailAlloc_5492_, 4, v_stackTable_5472_);
lean_ctor_set(v_reuseFailAlloc_5492_, 5, v_frameTable_5473_);
lean_ctor_set(v_reuseFailAlloc_5492_, 6, v_resourceTable_5474_);
lean_ctor_set(v_reuseFailAlloc_5492_, 7, v_nativeSymbols_5475_);
lean_ctor_set(v_reuseFailAlloc_5492_, 8, v___x_5481_);
lean_ctor_set(v_reuseFailAlloc_5492_, 9, v_funcTable_5477_);
lean_ctor_set_uint8(v_reuseFailAlloc_5492_, sizeof(void*)*10, v_isMainThread_5469_);
v___x_5483_ = v_reuseFailAlloc_5492_;
goto v_reusejp_5482_;
}
v_reusejp_5482_:
{
lean_object* v___x_5484_; lean_object* v___x_5486_; 
lean_inc(v_size_5466_);
v___x_5484_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7___redArg(v_stringMap_5453_, v_s_5448_, v_size_5466_);
if (v_isShared_5459_ == 0)
{
lean_ctor_set(v___x_5458_, 1, v___x_5484_);
lean_ctor_set(v___x_5458_, 0, v___x_5483_);
v___x_5486_ = v___x_5458_;
goto v_reusejp_5485_;
}
else
{
lean_object* v_reuseFailAlloc_5491_; 
v_reuseFailAlloc_5491_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v_reuseFailAlloc_5491_, 0, v___x_5483_);
lean_ctor_set(v_reuseFailAlloc_5491_, 1, v___x_5484_);
lean_ctor_set(v_reuseFailAlloc_5491_, 2, v_funcMap_5454_);
lean_ctor_set(v_reuseFailAlloc_5491_, 3, v_stackMap_5455_);
lean_ctor_set_float(v_reuseFailAlloc_5491_, sizeof(void*)*4, v_lastTime_5456_);
v___x_5486_ = v_reuseFailAlloc_5491_;
goto v_reusejp_5485_;
}
v_reusejp_5485_:
{
lean_object* v___x_5488_; 
if (v_isShared_5465_ == 0)
{
lean_ctor_set(v___x_5464_, 0, v___x_5486_);
v___x_5488_ = v___x_5464_;
goto v_reusejp_5487_;
}
else
{
lean_object* v_reuseFailAlloc_5490_; 
v_reuseFailAlloc_5490_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5490_, 0, v___x_5486_);
lean_ctor_set(v_reuseFailAlloc_5490_, 1, v_sampleMap_5451_);
v___x_5488_ = v_reuseFailAlloc_5490_;
goto v_reusejp_5487_;
}
v_reusejp_5487_:
{
lean_object* v___x_5489_; 
v___x_5489_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5489_, 0, v_size_5466_);
lean_ctor_set(v___x_5489_, 1, v___x_5488_);
return v___x_5489_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideStacks(lean_object* v_add_5498_, lean_object* v_oldStackIdx_5499_, lean_object* v_a_5500_){
_start:
{
lean_object* v_stackTable_5501_; lean_object* v_frameTable_5502_; lean_object* v_stringArray_5503_; lean_object* v_funcTable_5504_; lean_object* v_frame_5505_; lean_object* v_category_5506_; lean_object* v_subcategory_5507_; lean_object* v_prefix_5508_; lean_object* v___x_5509_; lean_object* v___x_5510_; lean_object* v___y_5512_; lean_object* v_fst_5513_; lean_object* v_snd_5514_; lean_object* v_toThread_5515_; lean_object* v_stringMap_5516_; lean_object* v_funcMap_5517_; lean_object* v_stackMap_5518_; double v_lastTime_5519_; lean_object* v_sampleMap_5520_; lean_object* v___x_5568_; lean_object* v_fst_5570_; lean_object* v_snd_5571_; lean_object* v_oldParentStackIdx_x3f_5652_; 
v_stackTable_5501_ = lean_ctor_get(v_add_5498_, 4);
v_frameTable_5502_ = lean_ctor_get(v_add_5498_, 5);
v_stringArray_5503_ = lean_ctor_get(v_add_5498_, 8);
v_funcTable_5504_ = lean_ctor_get(v_add_5498_, 9);
v_frame_5505_ = lean_ctor_get(v_stackTable_5501_, 0);
v_category_5506_ = lean_ctor_get(v_stackTable_5501_, 1);
v_subcategory_5507_ = lean_ctor_get(v_stackTable_5501_, 2);
v_prefix_5508_ = lean_ctor_get(v_stackTable_5501_, 3);
v___x_5509_ = lean_box(0);
v___x_5510_ = lean_unsigned_to_nat(0u);
v___x_5568_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__2));
v_oldParentStackIdx_x3f_5652_ = lean_array_get(v___x_5509_, v_prefix_5508_, v_oldStackIdx_5499_);
if (!lean_is_scalar(v_oldParentStackIdx_x3f_5652_))
{
lean_object* v_val_5653_; lean_object* v___x_5655_; uint8_t v_isShared_5656_; uint8_t v_isSharedCheck_5663_; 
v_val_5653_ = lean_ctor_get(v_oldParentStackIdx_x3f_5652_, 0);
v_isSharedCheck_5663_ = !lean_is_exclusive(v_oldParentStackIdx_x3f_5652_);
if (v_isSharedCheck_5663_ == 0)
{
v___x_5655_ = v_oldParentStackIdx_x3f_5652_;
v_isShared_5656_ = v_isSharedCheck_5663_;
goto v_resetjp_5654_;
}
else
{
lean_inc(v_val_5653_);
lean_dec(v_oldParentStackIdx_x3f_5652_);
v___x_5655_ = lean_box(0);
v_isShared_5656_ = v_isSharedCheck_5663_;
goto v_resetjp_5654_;
}
v_resetjp_5654_:
{
lean_object* v___x_5657_; lean_object* v_fst_5658_; lean_object* v_snd_5659_; lean_object* v___x_5661_; 
v___x_5657_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideStacks(v_add_5498_, v_val_5653_, v_a_5500_);
lean_dec(v_val_5653_);
v_fst_5658_ = lean_ctor_get(v___x_5657_, 0);
lean_inc(v_fst_5658_);
v_snd_5659_ = lean_ctor_get(v___x_5657_, 1);
lean_inc(v_snd_5659_);
lean_dec_ref(v___x_5657_);
if (v_isShared_5656_ == 0)
{
lean_ctor_set(v___x_5655_, 0, v_fst_5658_);
v___x_5661_ = v___x_5655_;
goto v_reusejp_5660_;
}
else
{
lean_object* v_reuseFailAlloc_5662_; 
v_reuseFailAlloc_5662_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5662_, 0, v_fst_5658_);
v___x_5661_ = v_reuseFailAlloc_5662_;
goto v_reusejp_5660_;
}
v_reusejp_5660_:
{
v_fst_5570_ = v___x_5661_;
v_snd_5571_ = v_snd_5659_;
goto v___jp_5569_;
}
}
}
else
{
v_fst_5570_ = v_oldParentStackIdx_x3f_5652_;
v_snd_5571_ = v_a_5500_;
goto v___jp_5569_;
}
v___jp_5511_:
{
lean_object* v___x_5521_; lean_object* v___x_5522_; 
lean_inc(v___y_5512_);
lean_inc(v_fst_5513_);
v___x_5521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5521_, 0, v_fst_5513_);
lean_ctor_set(v___x_5521_, 1, v___y_5512_);
v___x_5522_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1___redArg(v_stackMap_5518_, v___x_5521_);
if (lean_obj_tag(v___x_5522_) == 1)
{
lean_object* v_val_5523_; lean_object* v___x_5524_; 
lean_dec_ref_known(v___x_5521_, 2);
lean_dec_ref(v_sampleMap_5520_);
lean_dec_ref(v_stackMap_5518_);
lean_dec_ref(v_funcMap_5517_);
lean_dec_ref(v_stringMap_5516_);
lean_dec_ref(v_toThread_5515_);
lean_dec(v_fst_5513_);
lean_dec(v___y_5512_);
v_val_5523_ = lean_ctor_get(v___x_5522_, 0);
lean_inc(v_val_5523_);
lean_dec_ref_known(v___x_5522_, 1);
v___x_5524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5524_, 0, v_val_5523_);
lean_ctor_set(v___x_5524_, 1, v_snd_5514_);
return v___x_5524_;
}
else
{
lean_object* v_stackTable_5525_; lean_object* v_name_5526_; lean_object* v_processType_5527_; uint8_t v_isMainThread_5528_; lean_object* v_samples_5529_; lean_object* v_markers_5530_; lean_object* v_frameTable_5531_; lean_object* v_resourceTable_5532_; lean_object* v_nativeSymbols_5533_; lean_object* v_stringArray_5534_; lean_object* v_funcTable_5535_; lean_object* v___x_5537_; uint8_t v_isShared_5538_; uint8_t v_isSharedCheck_5567_; 
lean_dec(v___x_5522_);
lean_dec_ref(v_snd_5514_);
v_stackTable_5525_ = lean_ctor_get(v_toThread_5515_, 4);
v_name_5526_ = lean_ctor_get(v_toThread_5515_, 0);
v_processType_5527_ = lean_ctor_get(v_toThread_5515_, 1);
v_isMainThread_5528_ = lean_ctor_get_uint8(v_toThread_5515_, sizeof(void*)*10);
v_samples_5529_ = lean_ctor_get(v_toThread_5515_, 2);
v_markers_5530_ = lean_ctor_get(v_toThread_5515_, 3);
v_frameTable_5531_ = lean_ctor_get(v_toThread_5515_, 5);
v_resourceTable_5532_ = lean_ctor_get(v_toThread_5515_, 6);
v_nativeSymbols_5533_ = lean_ctor_get(v_toThread_5515_, 7);
v_stringArray_5534_ = lean_ctor_get(v_toThread_5515_, 8);
v_funcTable_5535_ = lean_ctor_get(v_toThread_5515_, 9);
v_isSharedCheck_5567_ = !lean_is_exclusive(v_toThread_5515_);
if (v_isSharedCheck_5567_ == 0)
{
v___x_5537_ = v_toThread_5515_;
v_isShared_5538_ = v_isSharedCheck_5567_;
goto v_resetjp_5536_;
}
else
{
lean_inc(v_funcTable_5535_);
lean_inc(v_stringArray_5534_);
lean_inc(v_nativeSymbols_5533_);
lean_inc(v_resourceTable_5532_);
lean_inc(v_frameTable_5531_);
lean_inc(v_stackTable_5525_);
lean_inc(v_markers_5530_);
lean_inc(v_samples_5529_);
lean_inc(v_processType_5527_);
lean_inc(v_name_5526_);
lean_dec(v_toThread_5515_);
v___x_5537_ = lean_box(0);
v_isShared_5538_ = v_isSharedCheck_5567_;
goto v_resetjp_5536_;
}
v_resetjp_5536_:
{
lean_object* v_frame_5539_; lean_object* v_category_5540_; lean_object* v_subcategory_5541_; lean_object* v_prefix_5542_; lean_object* v_length_5543_; lean_object* v___x_5545_; uint8_t v_isShared_5546_; uint8_t v_isSharedCheck_5566_; 
v_frame_5539_ = lean_ctor_get(v_stackTable_5525_, 0);
v_category_5540_ = lean_ctor_get(v_stackTable_5525_, 1);
v_subcategory_5541_ = lean_ctor_get(v_stackTable_5525_, 2);
v_prefix_5542_ = lean_ctor_get(v_stackTable_5525_, 3);
v_length_5543_ = lean_ctor_get(v_stackTable_5525_, 4);
v_isSharedCheck_5566_ = !lean_is_exclusive(v_stackTable_5525_);
if (v_isSharedCheck_5566_ == 0)
{
v___x_5545_ = v_stackTable_5525_;
v_isShared_5546_ = v_isSharedCheck_5566_;
goto v_resetjp_5544_;
}
else
{
lean_inc(v_length_5543_);
lean_inc(v_prefix_5542_);
lean_inc(v_subcategory_5541_);
lean_inc(v_category_5540_);
lean_inc(v_frame_5539_);
lean_dec(v_stackTable_5525_);
v___x_5545_ = lean_box(0);
v_isShared_5546_ = v_isSharedCheck_5566_;
goto v_resetjp_5544_;
}
v_resetjp_5544_:
{
lean_object* v_size_5547_; lean_object* v___x_5548_; lean_object* v___x_5549_; lean_object* v___x_5550_; lean_object* v___x_5551_; lean_object* v___x_5552_; lean_object* v___x_5553_; lean_object* v___x_5554_; lean_object* v___x_5555_; lean_object* v___x_5557_; 
v_size_5547_ = lean_ctor_get(v_stackMap_5518_, 0);
lean_inc(v_size_5547_);
v___x_5548_ = lean_array_push(v_frame_5539_, v_fst_5513_);
v___x_5549_ = lean_array_get_borrowed(v___x_5510_, v_category_5506_, v_oldStackIdx_5499_);
lean_inc(v___x_5549_);
v___x_5550_ = lean_array_push(v_category_5540_, v___x_5549_);
v___x_5551_ = lean_array_get_borrowed(v___x_5510_, v_subcategory_5507_, v_oldStackIdx_5499_);
lean_inc(v___x_5551_);
v___x_5552_ = lean_array_push(v_subcategory_5541_, v___x_5551_);
v___x_5553_ = lean_array_push(v_prefix_5542_, v___y_5512_);
v___x_5554_ = lean_unsigned_to_nat(1u);
v___x_5555_ = lean_nat_add(v_length_5543_, v___x_5554_);
lean_dec(v_length_5543_);
if (v_isShared_5546_ == 0)
{
lean_ctor_set(v___x_5545_, 4, v___x_5555_);
lean_ctor_set(v___x_5545_, 3, v___x_5553_);
lean_ctor_set(v___x_5545_, 2, v___x_5552_);
lean_ctor_set(v___x_5545_, 1, v___x_5550_);
lean_ctor_set(v___x_5545_, 0, v___x_5548_);
v___x_5557_ = v___x_5545_;
goto v_reusejp_5556_;
}
else
{
lean_object* v_reuseFailAlloc_5565_; 
v_reuseFailAlloc_5565_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5565_, 0, v___x_5548_);
lean_ctor_set(v_reuseFailAlloc_5565_, 1, v___x_5550_);
lean_ctor_set(v_reuseFailAlloc_5565_, 2, v___x_5552_);
lean_ctor_set(v_reuseFailAlloc_5565_, 3, v___x_5553_);
lean_ctor_set(v_reuseFailAlloc_5565_, 4, v___x_5555_);
v___x_5557_ = v_reuseFailAlloc_5565_;
goto v_reusejp_5556_;
}
v_reusejp_5556_:
{
lean_object* v___x_5558_; lean_object* v___x_5560_; 
lean_inc(v_size_5547_);
v___x_5558_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2___redArg(v_stackMap_5518_, v___x_5521_, v_size_5547_);
if (v_isShared_5538_ == 0)
{
lean_ctor_set(v___x_5537_, 4, v___x_5557_);
v___x_5560_ = v___x_5537_;
goto v_reusejp_5559_;
}
else
{
lean_object* v_reuseFailAlloc_5564_; 
v_reuseFailAlloc_5564_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_5564_, 0, v_name_5526_);
lean_ctor_set(v_reuseFailAlloc_5564_, 1, v_processType_5527_);
lean_ctor_set(v_reuseFailAlloc_5564_, 2, v_samples_5529_);
lean_ctor_set(v_reuseFailAlloc_5564_, 3, v_markers_5530_);
lean_ctor_set(v_reuseFailAlloc_5564_, 4, v___x_5557_);
lean_ctor_set(v_reuseFailAlloc_5564_, 5, v_frameTable_5531_);
lean_ctor_set(v_reuseFailAlloc_5564_, 6, v_resourceTable_5532_);
lean_ctor_set(v_reuseFailAlloc_5564_, 7, v_nativeSymbols_5533_);
lean_ctor_set(v_reuseFailAlloc_5564_, 8, v_stringArray_5534_);
lean_ctor_set(v_reuseFailAlloc_5564_, 9, v_funcTable_5535_);
lean_ctor_set_uint8(v_reuseFailAlloc_5564_, sizeof(void*)*10, v_isMainThread_5528_);
v___x_5560_ = v_reuseFailAlloc_5564_;
goto v_reusejp_5559_;
}
v_reusejp_5559_:
{
lean_object* v___x_5561_; lean_object* v___x_5562_; lean_object* v___x_5563_; 
v___x_5561_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v___x_5561_, 0, v___x_5560_);
lean_ctor_set(v___x_5561_, 1, v_stringMap_5516_);
lean_ctor_set(v___x_5561_, 2, v_funcMap_5517_);
lean_ctor_set(v___x_5561_, 3, v___x_5558_);
lean_ctor_set_float(v___x_5561_, sizeof(void*)*4, v_lastTime_5519_);
v___x_5562_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5562_, 0, v___x_5561_);
lean_ctor_set(v___x_5562_, 1, v_sampleMap_5520_);
v___x_5563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5563_, 0, v_size_5547_);
lean_ctor_set(v___x_5563_, 1, v___x_5562_);
return v___x_5563_;
}
}
}
}
}
}
v___jp_5569_:
{
lean_object* v_func_5572_; lean_object* v_name_5573_; lean_object* v___x_5574_; lean_object* v___x_5575_; lean_object* v___x_5576_; lean_object* v___x_5577_; lean_object* v___x_5578_; lean_object* v_snd_5579_; lean_object* v_toThreadWithMaps_5580_; lean_object* v_fst_5581_; lean_object* v_sampleMap_5582_; lean_object* v_toThread_5583_; lean_object* v_stringMap_5584_; lean_object* v_funcMap_5585_; lean_object* v_stackMap_5586_; double v_lastTime_5587_; lean_object* v___x_5589_; uint8_t v_isShared_5590_; uint8_t v_isSharedCheck_5651_; 
v_func_5572_ = lean_ctor_get(v_frameTable_5502_, 4);
v_name_5573_ = lean_ctor_get(v_funcTable_5504_, 0);
v___x_5574_ = lean_array_get_borrowed(v___x_5510_, v_frame_5505_, v_oldStackIdx_5499_);
v___x_5575_ = lean_array_get_borrowed(v___x_5510_, v_func_5572_, v___x_5574_);
v___x_5576_ = lean_array_get_borrowed(v___x_5510_, v_name_5573_, v___x_5575_);
v___x_5577_ = lean_array_get_borrowed(v___x_5568_, v_stringArray_5503_, v___x_5576_);
lean_inc(v___x_5577_);
v___x_5578_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_getStrIdx(v___x_5577_, v_snd_5571_);
v_snd_5579_ = lean_ctor_get(v___x_5578_, 1);
lean_inc(v_snd_5579_);
v_toThreadWithMaps_5580_ = lean_ctor_get(v_snd_5579_, 0);
lean_inc_ref(v_toThreadWithMaps_5580_);
v_fst_5581_ = lean_ctor_get(v___x_5578_, 0);
lean_inc(v_fst_5581_);
lean_dec_ref(v___x_5578_);
v_sampleMap_5582_ = lean_ctor_get(v_snd_5579_, 1);
lean_inc_ref(v_sampleMap_5582_);
v_toThread_5583_ = lean_ctor_get(v_toThreadWithMaps_5580_, 0);
v_stringMap_5584_ = lean_ctor_get(v_toThreadWithMaps_5580_, 1);
v_funcMap_5585_ = lean_ctor_get(v_toThreadWithMaps_5580_, 2);
v_stackMap_5586_ = lean_ctor_get(v_toThreadWithMaps_5580_, 3);
v_lastTime_5587_ = lean_ctor_get_float(v_toThreadWithMaps_5580_, sizeof(void*)*4);
v_isSharedCheck_5651_ = !lean_is_exclusive(v_toThreadWithMaps_5580_);
if (v_isSharedCheck_5651_ == 0)
{
v___x_5589_ = v_toThreadWithMaps_5580_;
v_isShared_5590_ = v_isSharedCheck_5651_;
goto v_resetjp_5588_;
}
else
{
lean_inc(v_stackMap_5586_);
lean_inc(v_funcMap_5585_);
lean_inc(v_stringMap_5584_);
lean_inc(v_toThread_5583_);
lean_dec(v_toThreadWithMaps_5580_);
v___x_5589_ = lean_box(0);
v_isShared_5590_ = v_isSharedCheck_5651_;
goto v_resetjp_5588_;
}
v_resetjp_5588_:
{
lean_object* v___x_5591_; 
v___x_5591_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3___redArg(v_funcMap_5585_, v_fst_5581_);
if (lean_obj_tag(v___x_5591_) == 1)
{
lean_object* v_val_5592_; 
lean_del_object(v___x_5589_);
lean_dec(v_fst_5581_);
v_val_5592_ = lean_ctor_get(v___x_5591_, 0);
lean_inc(v_val_5592_);
lean_dec_ref_known(v___x_5591_, 1);
v___y_5512_ = v_fst_5570_;
v_fst_5513_ = v_val_5592_;
v_snd_5514_ = v_snd_5579_;
v_toThread_5515_ = v_toThread_5583_;
v_stringMap_5516_ = v_stringMap_5584_;
v_funcMap_5517_ = v_funcMap_5585_;
v_stackMap_5518_ = v_stackMap_5586_;
v_lastTime_5519_ = v_lastTime_5587_;
v_sampleMap_5520_ = v_sampleMap_5582_;
goto v___jp_5511_;
}
else
{
lean_object* v___x_5594_; uint8_t v_isShared_5595_; uint8_t v_isSharedCheck_5648_; 
lean_dec(v___x_5591_);
v_isSharedCheck_5648_ = !lean_is_exclusive(v_snd_5579_);
if (v_isSharedCheck_5648_ == 0)
{
lean_object* v_unused_5649_; lean_object* v_unused_5650_; 
v_unused_5649_ = lean_ctor_get(v_snd_5579_, 1);
lean_dec(v_unused_5649_);
v_unused_5650_ = lean_ctor_get(v_snd_5579_, 0);
lean_dec(v_unused_5650_);
v___x_5594_ = v_snd_5579_;
v_isShared_5595_ = v_isSharedCheck_5648_;
goto v_resetjp_5593_;
}
else
{
lean_dec(v_snd_5579_);
v___x_5594_ = lean_box(0);
v_isShared_5595_ = v_isSharedCheck_5648_;
goto v_resetjp_5593_;
}
v_resetjp_5593_:
{
lean_object* v_size_5596_; lean_object* v_name_5597_; lean_object* v_processType_5598_; uint8_t v_isMainThread_5599_; lean_object* v_samples_5600_; lean_object* v_markers_5601_; lean_object* v_stackTable_5602_; lean_object* v_frameTable_5603_; lean_object* v_resourceTable_5604_; lean_object* v_nativeSymbols_5605_; lean_object* v_stringArray_5606_; lean_object* v_funcTable_5607_; lean_object* v___x_5609_; uint8_t v_isShared_5610_; uint8_t v_isSharedCheck_5647_; 
v_size_5596_ = lean_ctor_get(v_funcMap_5585_, 0);
lean_inc(v_size_5596_);
v_name_5597_ = lean_ctor_get(v_toThread_5583_, 0);
v_processType_5598_ = lean_ctor_get(v_toThread_5583_, 1);
v_isMainThread_5599_ = lean_ctor_get_uint8(v_toThread_5583_, sizeof(void*)*10);
v_samples_5600_ = lean_ctor_get(v_toThread_5583_, 2);
v_markers_5601_ = lean_ctor_get(v_toThread_5583_, 3);
v_stackTable_5602_ = lean_ctor_get(v_toThread_5583_, 4);
v_frameTable_5603_ = lean_ctor_get(v_toThread_5583_, 5);
v_resourceTable_5604_ = lean_ctor_get(v_toThread_5583_, 6);
v_nativeSymbols_5605_ = lean_ctor_get(v_toThread_5583_, 7);
v_stringArray_5606_ = lean_ctor_get(v_toThread_5583_, 8);
v_funcTable_5607_ = lean_ctor_get(v_toThread_5583_, 9);
v_isSharedCheck_5647_ = !lean_is_exclusive(v_toThread_5583_);
if (v_isSharedCheck_5647_ == 0)
{
v___x_5609_ = v_toThread_5583_;
v_isShared_5610_ = v_isSharedCheck_5647_;
goto v_resetjp_5608_;
}
else
{
lean_inc(v_funcTable_5607_);
lean_inc(v_stringArray_5606_);
lean_inc(v_nativeSymbols_5605_);
lean_inc(v_resourceTable_5604_);
lean_inc(v_frameTable_5603_);
lean_inc(v_stackTable_5602_);
lean_inc(v_markers_5601_);
lean_inc(v_samples_5600_);
lean_inc(v_processType_5598_);
lean_inc(v_name_5597_);
lean_dec(v_toThread_5583_);
v___x_5609_ = lean_box(0);
v_isShared_5610_ = v_isSharedCheck_5647_;
goto v_resetjp_5608_;
}
v_resetjp_5608_:
{
lean_object* v___x_5611_; lean_object* v___x_5612_; lean_object* v___x_5613_; lean_object* v_name_5614_; lean_object* v_resource_5615_; lean_object* v_fileName_5616_; lean_object* v_lineNumber_5617_; lean_object* v_columnNumber_5618_; lean_object* v_length_5619_; lean_object* v___x_5621_; uint8_t v_isShared_5622_; uint8_t v_isSharedCheck_5644_; 
v___x_5611_ = lean_unsigned_to_nat(1u);
v___x_5612_ = lean_obj_once(&l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__1, &l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__1_once, _init_l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__1);
lean_inc(v_size_5596_);
v___x_5613_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_5613_, 0, v___x_5612_);
lean_ctor_set(v___x_5613_, 1, v___x_5510_);
lean_ctor_set(v___x_5613_, 2, v___x_5509_);
lean_ctor_set(v___x_5613_, 3, v___x_5509_);
lean_ctor_set(v___x_5613_, 4, v_size_5596_);
lean_ctor_set(v___x_5613_, 5, v___x_5509_);
lean_ctor_set(v___x_5613_, 6, v___x_5509_);
lean_ctor_set(v___x_5613_, 7, v___x_5509_);
lean_ctor_set(v___x_5613_, 8, v___x_5509_);
lean_ctor_set(v___x_5613_, 9, v___x_5509_);
v_name_5614_ = lean_ctor_get(v_funcTable_5607_, 0);
v_resource_5615_ = lean_ctor_get(v_funcTable_5607_, 3);
v_fileName_5616_ = lean_ctor_get(v_funcTable_5607_, 4);
v_lineNumber_5617_ = lean_ctor_get(v_funcTable_5607_, 5);
v_columnNumber_5618_ = lean_ctor_get(v_funcTable_5607_, 6);
v_length_5619_ = lean_ctor_get(v_funcTable_5607_, 7);
v_isSharedCheck_5644_ = !lean_is_exclusive(v_funcTable_5607_);
if (v_isSharedCheck_5644_ == 0)
{
lean_object* v_unused_5645_; lean_object* v_unused_5646_; 
v_unused_5645_ = lean_ctor_get(v_funcTable_5607_, 2);
lean_dec(v_unused_5645_);
v_unused_5646_ = lean_ctor_get(v_funcTable_5607_, 1);
lean_dec(v_unused_5646_);
v___x_5621_ = v_funcTable_5607_;
v_isShared_5622_ = v_isSharedCheck_5644_;
goto v_resetjp_5620_;
}
else
{
lean_inc(v_length_5619_);
lean_inc(v_columnNumber_5618_);
lean_inc(v_lineNumber_5617_);
lean_inc(v_fileName_5616_);
lean_inc(v_resource_5615_);
lean_inc(v_name_5614_);
lean_dec(v_funcTable_5607_);
v___x_5621_ = lean_box(0);
v_isShared_5622_ = v_isSharedCheck_5644_;
goto v_resetjp_5620_;
}
v_resetjp_5620_:
{
lean_object* v___x_5623_; lean_object* v___x_5624_; lean_object* v___x_5625_; lean_object* v___x_5626_; lean_object* v___x_5627_; lean_object* v___x_5628_; lean_object* v___x_5629_; lean_object* v___x_5630_; lean_object* v___x_5632_; 
v___x_5623_ = l_Lean_Firefox_FrameTable_push(v_frameTable_5603_, v___x_5613_);
lean_inc(v_fst_5581_);
v___x_5624_ = lean_array_push(v_name_5614_, v_fst_5581_);
v___x_5625_ = ((lean_object*)(l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__2));
v___x_5626_ = lean_array_push(v_resource_5615_, v___x_5612_);
v___x_5627_ = lean_array_push(v_fileName_5616_, v___x_5509_);
v___x_5628_ = lean_array_push(v_lineNumber_5617_, v___x_5509_);
v___x_5629_ = lean_array_push(v_columnNumber_5618_, v___x_5509_);
v___x_5630_ = lean_nat_add(v_length_5619_, v___x_5611_);
lean_dec(v_length_5619_);
if (v_isShared_5622_ == 0)
{
lean_ctor_set(v___x_5621_, 7, v___x_5630_);
lean_ctor_set(v___x_5621_, 6, v___x_5629_);
lean_ctor_set(v___x_5621_, 5, v___x_5628_);
lean_ctor_set(v___x_5621_, 4, v___x_5627_);
lean_ctor_set(v___x_5621_, 3, v___x_5626_);
lean_ctor_set(v___x_5621_, 2, v___x_5625_);
lean_ctor_set(v___x_5621_, 1, v___x_5625_);
lean_ctor_set(v___x_5621_, 0, v___x_5624_);
v___x_5632_ = v___x_5621_;
goto v_reusejp_5631_;
}
else
{
lean_object* v_reuseFailAlloc_5643_; 
v_reuseFailAlloc_5643_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_5643_, 0, v___x_5624_);
lean_ctor_set(v_reuseFailAlloc_5643_, 1, v___x_5625_);
lean_ctor_set(v_reuseFailAlloc_5643_, 2, v___x_5625_);
lean_ctor_set(v_reuseFailAlloc_5643_, 3, v___x_5626_);
lean_ctor_set(v_reuseFailAlloc_5643_, 4, v___x_5627_);
lean_ctor_set(v_reuseFailAlloc_5643_, 5, v___x_5628_);
lean_ctor_set(v_reuseFailAlloc_5643_, 6, v___x_5629_);
lean_ctor_set(v_reuseFailAlloc_5643_, 7, v___x_5630_);
v___x_5632_ = v_reuseFailAlloc_5643_;
goto v_reusejp_5631_;
}
v_reusejp_5631_:
{
lean_object* v___x_5634_; 
if (v_isShared_5610_ == 0)
{
lean_ctor_set(v___x_5609_, 9, v___x_5632_);
lean_ctor_set(v___x_5609_, 5, v___x_5623_);
v___x_5634_ = v___x_5609_;
goto v_reusejp_5633_;
}
else
{
lean_object* v_reuseFailAlloc_5642_; 
v_reuseFailAlloc_5642_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_5642_, 0, v_name_5597_);
lean_ctor_set(v_reuseFailAlloc_5642_, 1, v_processType_5598_);
lean_ctor_set(v_reuseFailAlloc_5642_, 2, v_samples_5600_);
lean_ctor_set(v_reuseFailAlloc_5642_, 3, v_markers_5601_);
lean_ctor_set(v_reuseFailAlloc_5642_, 4, v_stackTable_5602_);
lean_ctor_set(v_reuseFailAlloc_5642_, 5, v___x_5623_);
lean_ctor_set(v_reuseFailAlloc_5642_, 6, v_resourceTable_5604_);
lean_ctor_set(v_reuseFailAlloc_5642_, 7, v_nativeSymbols_5605_);
lean_ctor_set(v_reuseFailAlloc_5642_, 8, v_stringArray_5606_);
lean_ctor_set(v_reuseFailAlloc_5642_, 9, v___x_5632_);
lean_ctor_set_uint8(v_reuseFailAlloc_5642_, sizeof(void*)*10, v_isMainThread_5599_);
v___x_5634_ = v_reuseFailAlloc_5642_;
goto v_reusejp_5633_;
}
v_reusejp_5633_:
{
lean_object* v___x_5635_; lean_object* v___x_5637_; 
lean_inc(v_size_5596_);
v___x_5635_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4___redArg(v_funcMap_5585_, v_fst_5581_, v_size_5596_);
lean_inc_ref(v_stackMap_5586_);
lean_inc_ref(v___x_5635_);
lean_inc_ref(v_stringMap_5584_);
lean_inc_ref(v___x_5634_);
if (v_isShared_5590_ == 0)
{
lean_ctor_set(v___x_5589_, 2, v___x_5635_);
lean_ctor_set(v___x_5589_, 0, v___x_5634_);
v___x_5637_ = v___x_5589_;
goto v_reusejp_5636_;
}
else
{
lean_object* v_reuseFailAlloc_5641_; 
v_reuseFailAlloc_5641_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v_reuseFailAlloc_5641_, 0, v___x_5634_);
lean_ctor_set(v_reuseFailAlloc_5641_, 1, v_stringMap_5584_);
lean_ctor_set(v_reuseFailAlloc_5641_, 2, v___x_5635_);
lean_ctor_set(v_reuseFailAlloc_5641_, 3, v_stackMap_5586_);
lean_ctor_set_float(v_reuseFailAlloc_5641_, sizeof(void*)*4, v_lastTime_5587_);
v___x_5637_ = v_reuseFailAlloc_5641_;
goto v_reusejp_5636_;
}
v_reusejp_5636_:
{
lean_object* v___x_5639_; 
lean_inc_ref(v_sampleMap_5582_);
if (v_isShared_5595_ == 0)
{
lean_ctor_set(v___x_5594_, 0, v___x_5637_);
v___x_5639_ = v___x_5594_;
goto v_reusejp_5638_;
}
else
{
lean_object* v_reuseFailAlloc_5640_; 
v_reuseFailAlloc_5640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5640_, 0, v___x_5637_);
lean_ctor_set(v_reuseFailAlloc_5640_, 1, v_sampleMap_5582_);
v___x_5639_ = v_reuseFailAlloc_5640_;
goto v_reusejp_5638_;
}
v_reusejp_5638_:
{
v___y_5512_ = v_fst_5570_;
v_fst_5513_ = v_size_5596_;
v_snd_5514_ = v___x_5639_;
v_toThread_5515_ = v___x_5634_;
v_stringMap_5516_ = v_stringMap_5584_;
v_funcMap_5517_ = v___x_5635_;
v_stackMap_5518_ = v_stackMap_5586_;
v_lastTime_5519_ = v_lastTime_5587_;
v_sampleMap_5520_ = v_sampleMap_5582_;
goto v___jp_5511_;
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
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideStacks___boxed(lean_object* v_add_5664_, lean_object* v_oldStackIdx_5665_, lean_object* v_a_5666_){
_start:
{
lean_object* v_res_5667_; 
v_res_5667_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideStacks(v_add_5664_, v_oldStackIdx_5665_, v_a_5666_);
lean_dec(v_oldStackIdx_5665_);
lean_dec_ref(v_add_5664_);
return v_res_5667_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg___boxed__const__1(void){
_start:
{
double v___x_5668_; lean_object* v___x_5669_; 
v___x_5668_ = l_Lean_Firefox_instInhabitedMilliseconds_default;
v___x_5669_ = lean_box_float(v___x_5668_);
return v___x_5669_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg(lean_object* v_upperBound_5672_, lean_object* v___x_5673_, lean_object* v_add_5674_, lean_object* v_a_5675_, lean_object* v_b_5676_, lean_object* v___y_5677_){
_start:
{
lean_object* v_a_5679_; lean_object* v_snd_5680_; uint8_t v___x_5684_; 
v___x_5684_ = lean_nat_dec_lt(v_a_5675_, v_upperBound_5672_);
if (v___x_5684_ == 0)
{
lean_object* v___x_5685_; 
lean_dec(v_a_5675_);
v___x_5685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5685_, 0, v_b_5676_);
lean_ctor_set(v___x_5685_, 1, v___y_5677_);
return v___x_5685_;
}
else
{
lean_object* v_stack_5686_; lean_object* v_weight_5687_; lean_object* v___x_5688_; lean_object* v___x_5689_; lean_object* v___x_5690_; lean_object* v_snd_5691_; lean_object* v_fst_5692_; lean_object* v_toThreadWithMaps_5693_; lean_object* v_sampleMap_5694_; lean_object* v___x_5696_; uint8_t v_isShared_5697_; uint8_t v_isSharedCheck_5823_; 
v_stack_5686_ = lean_ctor_get(v___x_5673_, 0);
v_weight_5687_ = lean_ctor_get(v___x_5673_, 2);
v___x_5688_ = lean_unsigned_to_nat(0u);
v___x_5689_ = lean_array_get_borrowed(v___x_5688_, v_stack_5686_, v_a_5675_);
v___x_5690_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideStacks(v_add_5674_, v___x_5689_, v___y_5677_);
v_snd_5691_ = lean_ctor_get(v___x_5690_, 1);
lean_inc(v_snd_5691_);
v_fst_5692_ = lean_ctor_get(v___x_5690_, 0);
lean_inc(v_fst_5692_);
lean_dec_ref(v___x_5690_);
v_toThreadWithMaps_5693_ = lean_ctor_get(v_snd_5691_, 0);
v_sampleMap_5694_ = lean_ctor_get(v_snd_5691_, 1);
v_isSharedCheck_5823_ = !lean_is_exclusive(v_snd_5691_);
if (v_isSharedCheck_5823_ == 0)
{
v___x_5696_ = v_snd_5691_;
v_isShared_5697_ = v_isSharedCheck_5823_;
goto v_resetjp_5695_;
}
else
{
lean_inc(v_sampleMap_5694_);
lean_inc(v_toThreadWithMaps_5693_);
lean_dec(v_snd_5691_);
v___x_5696_ = lean_box(0);
v_isShared_5697_ = v_isSharedCheck_5823_;
goto v_resetjp_5695_;
}
v_resetjp_5695_:
{
lean_object* v___x_5698_; lean_object* v___x_5699_; 
v___x_5698_ = lean_box(0);
v___x_5699_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3___redArg(v_sampleMap_5694_, v_fst_5692_);
if (lean_obj_tag(v___x_5699_) == 1)
{
lean_object* v_toThread_5700_; lean_object* v_samples_5701_; lean_object* v_val_5702_; lean_object* v_stringMap_5703_; lean_object* v_funcMap_5704_; lean_object* v_stackMap_5705_; double v_lastTime_5706_; lean_object* v___x_5708_; uint8_t v_isShared_5709_; uint8_t v_isSharedCheck_5756_; 
lean_dec(v_fst_5692_);
v_toThread_5700_ = lean_ctor_get(v_toThreadWithMaps_5693_, 0);
lean_inc_ref(v_toThread_5700_);
v_samples_5701_ = lean_ctor_get(v_toThread_5700_, 2);
lean_inc_ref(v_samples_5701_);
v_val_5702_ = lean_ctor_get(v___x_5699_, 0);
lean_inc(v_val_5702_);
lean_dec_ref_known(v___x_5699_, 1);
v_stringMap_5703_ = lean_ctor_get(v_toThreadWithMaps_5693_, 1);
v_funcMap_5704_ = lean_ctor_get(v_toThreadWithMaps_5693_, 2);
v_stackMap_5705_ = lean_ctor_get(v_toThreadWithMaps_5693_, 3);
v_lastTime_5706_ = lean_ctor_get_float(v_toThreadWithMaps_5693_, sizeof(void*)*4);
v_isSharedCheck_5756_ = !lean_is_exclusive(v_toThreadWithMaps_5693_);
if (v_isSharedCheck_5756_ == 0)
{
lean_object* v_unused_5757_; 
v_unused_5757_ = lean_ctor_get(v_toThreadWithMaps_5693_, 0);
lean_dec(v_unused_5757_);
v___x_5708_ = v_toThreadWithMaps_5693_;
v_isShared_5709_ = v_isSharedCheck_5756_;
goto v_resetjp_5707_;
}
else
{
lean_inc(v_stackMap_5705_);
lean_inc(v_funcMap_5704_);
lean_inc(v_stringMap_5703_);
lean_dec(v_toThreadWithMaps_5693_);
v___x_5708_ = lean_box(0);
v_isShared_5709_ = v_isSharedCheck_5756_;
goto v_resetjp_5707_;
}
v_resetjp_5707_:
{
lean_object* v_name_5710_; lean_object* v_processType_5711_; uint8_t v_isMainThread_5712_; lean_object* v_markers_5713_; lean_object* v_stackTable_5714_; lean_object* v_frameTable_5715_; lean_object* v_resourceTable_5716_; lean_object* v_nativeSymbols_5717_; lean_object* v_stringArray_5718_; lean_object* v_funcTable_5719_; lean_object* v___x_5721_; uint8_t v_isShared_5722_; uint8_t v_isSharedCheck_5754_; 
v_name_5710_ = lean_ctor_get(v_toThread_5700_, 0);
v_processType_5711_ = lean_ctor_get(v_toThread_5700_, 1);
v_isMainThread_5712_ = lean_ctor_get_uint8(v_toThread_5700_, sizeof(void*)*10);
v_markers_5713_ = lean_ctor_get(v_toThread_5700_, 3);
v_stackTable_5714_ = lean_ctor_get(v_toThread_5700_, 4);
v_frameTable_5715_ = lean_ctor_get(v_toThread_5700_, 5);
v_resourceTable_5716_ = lean_ctor_get(v_toThread_5700_, 6);
v_nativeSymbols_5717_ = lean_ctor_get(v_toThread_5700_, 7);
v_stringArray_5718_ = lean_ctor_get(v_toThread_5700_, 8);
v_funcTable_5719_ = lean_ctor_get(v_toThread_5700_, 9);
v_isSharedCheck_5754_ = !lean_is_exclusive(v_toThread_5700_);
if (v_isSharedCheck_5754_ == 0)
{
lean_object* v_unused_5755_; 
v_unused_5755_ = lean_ctor_get(v_toThread_5700_, 2);
lean_dec(v_unused_5755_);
v___x_5721_ = v_toThread_5700_;
v_isShared_5722_ = v_isSharedCheck_5754_;
goto v_resetjp_5720_;
}
else
{
lean_inc(v_funcTable_5719_);
lean_inc(v_stringArray_5718_);
lean_inc(v_nativeSymbols_5717_);
lean_inc(v_resourceTable_5716_);
lean_inc(v_frameTable_5715_);
lean_inc(v_stackTable_5714_);
lean_inc(v_markers_5713_);
lean_inc(v_processType_5711_);
lean_inc(v_name_5710_);
lean_dec(v_toThread_5700_);
v___x_5721_ = lean_box(0);
v_isShared_5722_ = v_isSharedCheck_5754_;
goto v_resetjp_5720_;
}
v_resetjp_5720_:
{
lean_object* v_stack_5723_; lean_object* v_time_5724_; lean_object* v_weight_5725_; lean_object* v_weightType_5726_; lean_object* v_threadCPUDelta_5727_; lean_object* v_length_5728_; lean_object* v___x_5730_; uint8_t v_isShared_5731_; uint8_t v_isSharedCheck_5753_; 
v_stack_5723_ = lean_ctor_get(v_samples_5701_, 0);
v_time_5724_ = lean_ctor_get(v_samples_5701_, 1);
v_weight_5725_ = lean_ctor_get(v_samples_5701_, 2);
v_weightType_5726_ = lean_ctor_get(v_samples_5701_, 3);
v_threadCPUDelta_5727_ = lean_ctor_get(v_samples_5701_, 4);
v_length_5728_ = lean_ctor_get(v_samples_5701_, 5);
v_isSharedCheck_5753_ = !lean_is_exclusive(v_samples_5701_);
if (v_isSharedCheck_5753_ == 0)
{
v___x_5730_ = v_samples_5701_;
v_isShared_5731_ = v_isSharedCheck_5753_;
goto v_resetjp_5729_;
}
else
{
lean_inc(v_length_5728_);
lean_inc(v_threadCPUDelta_5727_);
lean_inc(v_weightType_5726_);
lean_inc(v_weight_5725_);
lean_inc(v_time_5724_);
lean_inc(v_stack_5723_);
lean_dec(v_samples_5701_);
v___x_5730_ = lean_box(0);
v_isShared_5731_ = v_isSharedCheck_5753_;
goto v_resetjp_5729_;
}
v_resetjp_5729_:
{
lean_object* v___x_5732_; lean_object* v___x_5733_; lean_object* v___x_5734_; lean_object* v___x_5735_; double v___x_5736_; double v___x_5737_; double v___x_5738_; lean_object* v___x_5739_; lean_object* v___x_5740_; lean_object* v___x_5742_; 
v___x_5732_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg___boxed__const__1;
v___x_5733_ = lean_array_get_borrowed(v___x_5732_, v_weight_5725_, v_val_5702_);
v___x_5734_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg___boxed__const__1;
v___x_5735_ = lean_array_get_borrowed(v___x_5734_, v_weight_5687_, v_a_5675_);
v___x_5736_ = lean_unbox_float(v___x_5733_);
v___x_5737_ = lean_unbox_float(v___x_5735_);
v___x_5738_ = lean_float_add(v___x_5736_, v___x_5737_);
v___x_5739_ = lean_box_float(v___x_5738_);
v___x_5740_ = lean_array_set(v_weight_5725_, v_val_5702_, v___x_5739_);
lean_dec(v_val_5702_);
if (v_isShared_5731_ == 0)
{
lean_ctor_set(v___x_5730_, 2, v___x_5740_);
v___x_5742_ = v___x_5730_;
goto v_reusejp_5741_;
}
else
{
lean_object* v_reuseFailAlloc_5752_; 
v_reuseFailAlloc_5752_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_5752_, 0, v_stack_5723_);
lean_ctor_set(v_reuseFailAlloc_5752_, 1, v_time_5724_);
lean_ctor_set(v_reuseFailAlloc_5752_, 2, v___x_5740_);
lean_ctor_set(v_reuseFailAlloc_5752_, 3, v_weightType_5726_);
lean_ctor_set(v_reuseFailAlloc_5752_, 4, v_threadCPUDelta_5727_);
lean_ctor_set(v_reuseFailAlloc_5752_, 5, v_length_5728_);
v___x_5742_ = v_reuseFailAlloc_5752_;
goto v_reusejp_5741_;
}
v_reusejp_5741_:
{
lean_object* v___x_5744_; 
if (v_isShared_5722_ == 0)
{
lean_ctor_set(v___x_5721_, 2, v___x_5742_);
v___x_5744_ = v___x_5721_;
goto v_reusejp_5743_;
}
else
{
lean_object* v_reuseFailAlloc_5751_; 
v_reuseFailAlloc_5751_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_5751_, 0, v_name_5710_);
lean_ctor_set(v_reuseFailAlloc_5751_, 1, v_processType_5711_);
lean_ctor_set(v_reuseFailAlloc_5751_, 2, v___x_5742_);
lean_ctor_set(v_reuseFailAlloc_5751_, 3, v_markers_5713_);
lean_ctor_set(v_reuseFailAlloc_5751_, 4, v_stackTable_5714_);
lean_ctor_set(v_reuseFailAlloc_5751_, 5, v_frameTable_5715_);
lean_ctor_set(v_reuseFailAlloc_5751_, 6, v_resourceTable_5716_);
lean_ctor_set(v_reuseFailAlloc_5751_, 7, v_nativeSymbols_5717_);
lean_ctor_set(v_reuseFailAlloc_5751_, 8, v_stringArray_5718_);
lean_ctor_set(v_reuseFailAlloc_5751_, 9, v_funcTable_5719_);
lean_ctor_set_uint8(v_reuseFailAlloc_5751_, sizeof(void*)*10, v_isMainThread_5712_);
v___x_5744_ = v_reuseFailAlloc_5751_;
goto v_reusejp_5743_;
}
v_reusejp_5743_:
{
lean_object* v___x_5746_; 
if (v_isShared_5709_ == 0)
{
lean_ctor_set(v___x_5708_, 0, v___x_5744_);
v___x_5746_ = v___x_5708_;
goto v_reusejp_5745_;
}
else
{
lean_object* v_reuseFailAlloc_5750_; 
v_reuseFailAlloc_5750_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v_reuseFailAlloc_5750_, 0, v___x_5744_);
lean_ctor_set(v_reuseFailAlloc_5750_, 1, v_stringMap_5703_);
lean_ctor_set(v_reuseFailAlloc_5750_, 2, v_funcMap_5704_);
lean_ctor_set(v_reuseFailAlloc_5750_, 3, v_stackMap_5705_);
lean_ctor_set_float(v_reuseFailAlloc_5750_, sizeof(void*)*4, v_lastTime_5706_);
v___x_5746_ = v_reuseFailAlloc_5750_;
goto v_reusejp_5745_;
}
v_reusejp_5745_:
{
lean_object* v___x_5748_; 
if (v_isShared_5697_ == 0)
{
lean_ctor_set(v___x_5696_, 0, v___x_5746_);
v___x_5748_ = v___x_5696_;
goto v_reusejp_5747_;
}
else
{
lean_object* v_reuseFailAlloc_5749_; 
v_reuseFailAlloc_5749_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5749_, 0, v___x_5746_);
lean_ctor_set(v_reuseFailAlloc_5749_, 1, v_sampleMap_5694_);
v___x_5748_ = v_reuseFailAlloc_5749_;
goto v_reusejp_5747_;
}
v_reusejp_5747_:
{
v_a_5679_ = v___x_5698_;
v_snd_5680_ = v___x_5748_;
goto v___jp_5678_;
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
lean_object* v_toThread_5758_; lean_object* v_samples_5759_; lean_object* v_stringMap_5760_; lean_object* v_funcMap_5761_; lean_object* v_stackMap_5762_; double v_lastTime_5763_; lean_object* v___x_5765_; uint8_t v_isShared_5766_; uint8_t v_isSharedCheck_5821_; 
lean_dec(v___x_5699_);
v_toThread_5758_ = lean_ctor_get(v_toThreadWithMaps_5693_, 0);
lean_inc_ref(v_toThread_5758_);
v_samples_5759_ = lean_ctor_get(v_toThread_5758_, 2);
lean_inc_ref(v_samples_5759_);
v_stringMap_5760_ = lean_ctor_get(v_toThreadWithMaps_5693_, 1);
v_funcMap_5761_ = lean_ctor_get(v_toThreadWithMaps_5693_, 2);
v_stackMap_5762_ = lean_ctor_get(v_toThreadWithMaps_5693_, 3);
v_lastTime_5763_ = lean_ctor_get_float(v_toThreadWithMaps_5693_, sizeof(void*)*4);
v_isSharedCheck_5821_ = !lean_is_exclusive(v_toThreadWithMaps_5693_);
if (v_isSharedCheck_5821_ == 0)
{
lean_object* v_unused_5822_; 
v_unused_5822_ = lean_ctor_get(v_toThreadWithMaps_5693_, 0);
lean_dec(v_unused_5822_);
v___x_5765_ = v_toThreadWithMaps_5693_;
v_isShared_5766_ = v_isSharedCheck_5821_;
goto v_resetjp_5764_;
}
else
{
lean_inc(v_stackMap_5762_);
lean_inc(v_funcMap_5761_);
lean_inc(v_stringMap_5760_);
lean_dec(v_toThreadWithMaps_5693_);
v___x_5765_ = lean_box(0);
v_isShared_5766_ = v_isSharedCheck_5821_;
goto v_resetjp_5764_;
}
v_resetjp_5764_:
{
lean_object* v_name_5767_; lean_object* v_processType_5768_; uint8_t v_isMainThread_5769_; lean_object* v_markers_5770_; lean_object* v_stackTable_5771_; lean_object* v_frameTable_5772_; lean_object* v_resourceTable_5773_; lean_object* v_nativeSymbols_5774_; lean_object* v_stringArray_5775_; lean_object* v_funcTable_5776_; lean_object* v___x_5778_; uint8_t v_isShared_5779_; uint8_t v_isSharedCheck_5819_; 
v_name_5767_ = lean_ctor_get(v_toThread_5758_, 0);
v_processType_5768_ = lean_ctor_get(v_toThread_5758_, 1);
v_isMainThread_5769_ = lean_ctor_get_uint8(v_toThread_5758_, sizeof(void*)*10);
v_markers_5770_ = lean_ctor_get(v_toThread_5758_, 3);
v_stackTable_5771_ = lean_ctor_get(v_toThread_5758_, 4);
v_frameTable_5772_ = lean_ctor_get(v_toThread_5758_, 5);
v_resourceTable_5773_ = lean_ctor_get(v_toThread_5758_, 6);
v_nativeSymbols_5774_ = lean_ctor_get(v_toThread_5758_, 7);
v_stringArray_5775_ = lean_ctor_get(v_toThread_5758_, 8);
v_funcTable_5776_ = lean_ctor_get(v_toThread_5758_, 9);
v_isSharedCheck_5819_ = !lean_is_exclusive(v_toThread_5758_);
if (v_isSharedCheck_5819_ == 0)
{
lean_object* v_unused_5820_; 
v_unused_5820_ = lean_ctor_get(v_toThread_5758_, 2);
lean_dec(v_unused_5820_);
v___x_5778_ = v_toThread_5758_;
v_isShared_5779_ = v_isSharedCheck_5819_;
goto v_resetjp_5777_;
}
else
{
lean_inc(v_funcTable_5776_);
lean_inc(v_stringArray_5775_);
lean_inc(v_nativeSymbols_5774_);
lean_inc(v_resourceTable_5773_);
lean_inc(v_frameTable_5772_);
lean_inc(v_stackTable_5771_);
lean_inc(v_markers_5770_);
lean_inc(v_processType_5768_);
lean_inc(v_name_5767_);
lean_dec(v_toThread_5758_);
v___x_5778_ = lean_box(0);
v_isShared_5779_ = v_isSharedCheck_5819_;
goto v_resetjp_5777_;
}
v_resetjp_5777_:
{
lean_object* v_stack_5780_; lean_object* v_time_5781_; lean_object* v_weight_5782_; lean_object* v_threadCPUDelta_5783_; lean_object* v_length_5784_; lean_object* v___x_5786_; uint8_t v_isShared_5787_; uint8_t v_isSharedCheck_5817_; 
v_stack_5780_ = lean_ctor_get(v_samples_5759_, 0);
v_time_5781_ = lean_ctor_get(v_samples_5759_, 1);
v_weight_5782_ = lean_ctor_get(v_samples_5759_, 2);
v_threadCPUDelta_5783_ = lean_ctor_get(v_samples_5759_, 4);
v_length_5784_ = lean_ctor_get(v_samples_5759_, 5);
v_isSharedCheck_5817_ = !lean_is_exclusive(v_samples_5759_);
if (v_isSharedCheck_5817_ == 0)
{
lean_object* v_unused_5818_; 
v_unused_5818_ = lean_ctor_get(v_samples_5759_, 3);
lean_dec(v_unused_5818_);
v___x_5786_ = v_samples_5759_;
v_isShared_5787_ = v_isSharedCheck_5817_;
goto v_resetjp_5785_;
}
else
{
lean_inc(v_length_5784_);
lean_inc(v_threadCPUDelta_5783_);
lean_inc(v_weight_5782_);
lean_inc(v_time_5781_);
lean_inc(v_stack_5780_);
lean_dec(v_samples_5759_);
v___x_5786_ = lean_box(0);
v_isShared_5787_ = v_isSharedCheck_5817_;
goto v_resetjp_5785_;
}
v_resetjp_5785_:
{
lean_object* v_size_5788_; lean_object* v___x_5789_; lean_object* v___x_5790_; double v___x_5791_; double v___x_5792_; double v___x_5793_; lean_object* v___x_5794_; lean_object* v___x_5795_; lean_object* v___x_5796_; lean_object* v___x_5797_; lean_object* v___x_5798_; lean_object* v___x_5799_; lean_object* v___x_5800_; lean_object* v___x_5801_; lean_object* v___x_5802_; lean_object* v___x_5803_; lean_object* v___x_5805_; 
v_size_5788_ = lean_ctor_get(v_sampleMap_5694_, 0);
lean_inc(v_size_5788_);
v___x_5789_ = lean_array_get_size(v_time_5781_);
lean_inc(v_fst_5692_);
v___x_5790_ = lean_array_push(v_stack_5780_, v_fst_5692_);
v___x_5791_ = lean_float_of_nat(v___x_5789_);
v___x_5792_ = lean_float_of_bits(4652007308841189376ULL);
v___x_5793_ = lean_float_mul(v___x_5791_, v___x_5792_);
v___x_5794_ = lean_box_float(v___x_5793_);
v___x_5795_ = lean_array_push(v_time_5781_, v___x_5794_);
v___x_5796_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg___boxed__const__1;
v___x_5797_ = lean_array_get_borrowed(v___x_5796_, v_weight_5687_, v_a_5675_);
lean_inc(v___x_5797_);
v___x_5798_ = lean_array_push(v_weight_5782_, v___x_5797_);
v___x_5799_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___closed__0));
v___x_5800_ = lean_unsigned_to_nat(1u);
v___x_5801_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg___boxed__const__2));
v___x_5802_ = lean_array_push(v_threadCPUDelta_5783_, v___x_5801_);
v___x_5803_ = lean_nat_add(v_length_5784_, v___x_5800_);
lean_dec(v_length_5784_);
if (v_isShared_5787_ == 0)
{
lean_ctor_set(v___x_5786_, 5, v___x_5803_);
lean_ctor_set(v___x_5786_, 4, v___x_5802_);
lean_ctor_set(v___x_5786_, 3, v___x_5799_);
lean_ctor_set(v___x_5786_, 2, v___x_5798_);
lean_ctor_set(v___x_5786_, 1, v___x_5795_);
lean_ctor_set(v___x_5786_, 0, v___x_5790_);
v___x_5805_ = v___x_5786_;
goto v_reusejp_5804_;
}
else
{
lean_object* v_reuseFailAlloc_5816_; 
v_reuseFailAlloc_5816_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_5816_, 0, v___x_5790_);
lean_ctor_set(v_reuseFailAlloc_5816_, 1, v___x_5795_);
lean_ctor_set(v_reuseFailAlloc_5816_, 2, v___x_5798_);
lean_ctor_set(v_reuseFailAlloc_5816_, 3, v___x_5799_);
lean_ctor_set(v_reuseFailAlloc_5816_, 4, v___x_5802_);
lean_ctor_set(v_reuseFailAlloc_5816_, 5, v___x_5803_);
v___x_5805_ = v_reuseFailAlloc_5816_;
goto v_reusejp_5804_;
}
v_reusejp_5804_:
{
lean_object* v___x_5806_; lean_object* v___x_5808_; 
v___x_5806_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4___redArg(v_sampleMap_5694_, v_fst_5692_, v_size_5788_);
if (v_isShared_5779_ == 0)
{
lean_ctor_set(v___x_5778_, 2, v___x_5805_);
v___x_5808_ = v___x_5778_;
goto v_reusejp_5807_;
}
else
{
lean_object* v_reuseFailAlloc_5815_; 
v_reuseFailAlloc_5815_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_5815_, 0, v_name_5767_);
lean_ctor_set(v_reuseFailAlloc_5815_, 1, v_processType_5768_);
lean_ctor_set(v_reuseFailAlloc_5815_, 2, v___x_5805_);
lean_ctor_set(v_reuseFailAlloc_5815_, 3, v_markers_5770_);
lean_ctor_set(v_reuseFailAlloc_5815_, 4, v_stackTable_5771_);
lean_ctor_set(v_reuseFailAlloc_5815_, 5, v_frameTable_5772_);
lean_ctor_set(v_reuseFailAlloc_5815_, 6, v_resourceTable_5773_);
lean_ctor_set(v_reuseFailAlloc_5815_, 7, v_nativeSymbols_5774_);
lean_ctor_set(v_reuseFailAlloc_5815_, 8, v_stringArray_5775_);
lean_ctor_set(v_reuseFailAlloc_5815_, 9, v_funcTable_5776_);
lean_ctor_set_uint8(v_reuseFailAlloc_5815_, sizeof(void*)*10, v_isMainThread_5769_);
v___x_5808_ = v_reuseFailAlloc_5815_;
goto v_reusejp_5807_;
}
v_reusejp_5807_:
{
lean_object* v___x_5810_; 
if (v_isShared_5766_ == 0)
{
lean_ctor_set(v___x_5765_, 0, v___x_5808_);
v___x_5810_ = v___x_5765_;
goto v_reusejp_5809_;
}
else
{
lean_object* v_reuseFailAlloc_5814_; 
v_reuseFailAlloc_5814_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v_reuseFailAlloc_5814_, 0, v___x_5808_);
lean_ctor_set(v_reuseFailAlloc_5814_, 1, v_stringMap_5760_);
lean_ctor_set(v_reuseFailAlloc_5814_, 2, v_funcMap_5761_);
lean_ctor_set(v_reuseFailAlloc_5814_, 3, v_stackMap_5762_);
lean_ctor_set_float(v_reuseFailAlloc_5814_, sizeof(void*)*4, v_lastTime_5763_);
v___x_5810_ = v_reuseFailAlloc_5814_;
goto v_reusejp_5809_;
}
v_reusejp_5809_:
{
lean_object* v___x_5812_; 
if (v_isShared_5697_ == 0)
{
lean_ctor_set(v___x_5696_, 1, v___x_5806_);
lean_ctor_set(v___x_5696_, 0, v___x_5810_);
v___x_5812_ = v___x_5696_;
goto v_reusejp_5811_;
}
else
{
lean_object* v_reuseFailAlloc_5813_; 
v_reuseFailAlloc_5813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5813_, 0, v___x_5810_);
lean_ctor_set(v_reuseFailAlloc_5813_, 1, v___x_5806_);
v___x_5812_ = v_reuseFailAlloc_5813_;
goto v_reusejp_5811_;
}
v_reusejp_5811_:
{
v_a_5679_ = v___x_5698_;
v_snd_5680_ = v___x_5812_;
goto v___jp_5678_;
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
v___jp_5678_:
{
lean_object* v___x_5681_; lean_object* v___x_5682_; 
v___x_5681_ = lean_unsigned_to_nat(1u);
v___x_5682_ = lean_nat_add(v_a_5675_, v___x_5681_);
lean_dec(v_a_5675_);
v_a_5675_ = v___x_5682_;
v_b_5676_ = v_a_5679_;
v___y_5677_ = v_snd_5680_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg___boxed(lean_object* v_upperBound_5824_, lean_object* v___x_5825_, lean_object* v_add_5826_, lean_object* v_a_5827_, lean_object* v_b_5828_, lean_object* v___y_5829_){
_start:
{
lean_object* v_res_5830_; 
v_res_5830_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg(v_upperBound_5824_, v___x_5825_, v_add_5826_, v_a_5827_, v_b_5828_, v___y_5829_);
lean_dec_ref(v_add_5826_);
lean_dec_ref(v___x_5825_);
lean_dec(v_upperBound_5824_);
return v_res_5830_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples(lean_object* v_add_5831_, lean_object* v_a_5832_){
_start:
{
lean_object* v_samples_5833_; lean_object* v_length_5834_; lean_object* v___x_5835_; lean_object* v___x_5836_; lean_object* v___x_5837_; lean_object* v_snd_5838_; lean_object* v___x_5840_; uint8_t v_isShared_5841_; uint8_t v_isSharedCheck_5845_; 
v_samples_5833_ = lean_ctor_get(v_add_5831_, 2);
v_length_5834_ = lean_ctor_get(v_samples_5833_, 5);
v___x_5835_ = lean_unsigned_to_nat(0u);
v___x_5836_ = lean_box(0);
v___x_5837_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg(v_length_5834_, v_samples_5833_, v_add_5831_, v___x_5835_, v___x_5836_, v_a_5832_);
v_snd_5838_ = lean_ctor_get(v___x_5837_, 1);
v_isSharedCheck_5845_ = !lean_is_exclusive(v___x_5837_);
if (v_isSharedCheck_5845_ == 0)
{
lean_object* v_unused_5846_; 
v_unused_5846_ = lean_ctor_get(v___x_5837_, 0);
lean_dec(v_unused_5846_);
v___x_5840_ = v___x_5837_;
v_isShared_5841_ = v_isSharedCheck_5845_;
goto v_resetjp_5839_;
}
else
{
lean_inc(v_snd_5838_);
lean_dec(v___x_5837_);
v___x_5840_ = lean_box(0);
v_isShared_5841_ = v_isSharedCheck_5845_;
goto v_resetjp_5839_;
}
v_resetjp_5839_:
{
lean_object* v___x_5843_; 
if (v_isShared_5841_ == 0)
{
lean_ctor_set(v___x_5840_, 0, v___x_5836_);
v___x_5843_ = v___x_5840_;
goto v_reusejp_5842_;
}
else
{
lean_object* v_reuseFailAlloc_5844_; 
v_reuseFailAlloc_5844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5844_, 0, v___x_5836_);
lean_ctor_set(v_reuseFailAlloc_5844_, 1, v_snd_5838_);
v___x_5843_ = v_reuseFailAlloc_5844_;
goto v_reusejp_5842_;
}
v_reusejp_5842_:
{
return v___x_5843_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples___boxed(lean_object* v_add_5847_, lean_object* v_a_5848_){
_start:
{
lean_object* v_res_5849_; 
v_res_5849_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples(v_add_5847_, v_a_5848_);
lean_dec_ref(v_add_5847_);
return v_res_5849_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0(lean_object* v_upperBound_5850_, lean_object* v___x_5851_, lean_object* v_add_5852_, lean_object* v_inst_5853_, lean_object* v_R_5854_, lean_object* v_a_5855_, lean_object* v_b_5856_, lean_object* v_c_5857_, lean_object* v___y_5858_){
_start:
{
lean_object* v___x_5859_; 
v___x_5859_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg(v_upperBound_5850_, v___x_5851_, v_add_5852_, v_a_5855_, v_b_5856_, v___y_5858_);
return v___x_5859_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___boxed(lean_object* v_upperBound_5860_, lean_object* v___x_5861_, lean_object* v_add_5862_, lean_object* v_inst_5863_, lean_object* v_R_5864_, lean_object* v_a_5865_, lean_object* v_b_5866_, lean_object* v_c_5867_, lean_object* v___y_5868_){
_start:
{
lean_object* v_res_5869_; 
v_res_5869_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0(v_upperBound_5860_, v___x_5861_, v_add_5862_, v_inst_5863_, v_R_5864_, v_a_5865_, v_b_5866_, v_c_5867_, v___y_5868_);
lean_dec_ref(v_add_5862_);
lean_dec_ref(v___x_5861_);
lean_dec(v_upperBound_5860_);
return v_res_5869_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads(lean_object* v_thread_5870_, lean_object* v_add_5871_){
_start:
{
lean_object* v___x_5872_; lean_object* v_snd_5873_; 
v___x_5872_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples(v_add_5871_, v_thread_5870_);
v_snd_5873_ = lean_ctor_get(v___x_5872_, 1);
lean_inc(v_snd_5873_);
lean_dec_ref(v___x_5872_);
return v_snd_5873_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads___boxed(lean_object* v_thread_5874_, lean_object* v_add_5875_){
_start:
{
lean_object* v_res_5876_; 
v_res_5876_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads(v_thread_5874_, v_add_5875_);
lean_dec_ref(v_add_5875_);
return v_res_5876_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_collide_spec__1(size_t v_sz_5877_, size_t v_i_5878_, lean_object* v_bs_5879_){
_start:
{
uint8_t v___x_5880_; 
v___x_5880_ = lean_usize_dec_lt(v_i_5878_, v_sz_5877_);
if (v___x_5880_ == 0)
{
return v_bs_5879_;
}
else
{
lean_object* v_v_5881_; lean_object* v_threads_5882_; lean_object* v___x_5883_; lean_object* v_bs_x27_5884_; size_t v___x_5885_; size_t v___x_5886_; lean_object* v___x_5887_; 
v_v_5881_ = lean_array_uget_borrowed(v_bs_5879_, v_i_5878_);
v_threads_5882_ = lean_ctor_get(v_v_5881_, 2);
lean_inc_ref(v_threads_5882_);
v___x_5883_ = lean_unsigned_to_nat(0u);
v_bs_x27_5884_ = lean_array_uset(v_bs_5879_, v_i_5878_, v___x_5883_);
v___x_5885_ = ((size_t)1ULL);
v___x_5886_ = lean_usize_add(v_i_5878_, v___x_5885_);
v___x_5887_ = lean_array_uset(v_bs_x27_5884_, v_i_5878_, v_threads_5882_);
v_i_5878_ = v___x_5886_;
v_bs_5879_ = v___x_5887_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_collide_spec__1___boxed(lean_object* v_sz_5889_, lean_object* v_i_5890_, lean_object* v_bs_5891_){
_start:
{
size_t v_sz_boxed_5892_; size_t v_i_boxed_5893_; lean_object* v_res_5894_; 
v_sz_boxed_5892_ = lean_unbox_usize(v_sz_5889_);
lean_dec(v_sz_5889_);
v_i_boxed_5893_ = lean_unbox_usize(v_i_5890_);
lean_dec(v_i_5890_);
v_res_5894_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_collide_spec__1(v_sz_boxed_5892_, v_i_boxed_5893_, v_bs_5891_);
return v_res_5894_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__0(lean_object* v_as_5895_, size_t v_i_5896_, size_t v_stop_5897_, lean_object* v_b_5898_){
_start:
{
uint8_t v___x_5899_; 
v___x_5899_ = lean_usize_dec_eq(v_i_5896_, v_stop_5897_);
if (v___x_5899_ == 0)
{
lean_object* v___x_5900_; lean_object* v___x_5901_; size_t v___x_5902_; size_t v___x_5903_; 
v___x_5900_ = lean_array_uget_borrowed(v_as_5895_, v_i_5896_);
v___x_5901_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads(v_b_5898_, v___x_5900_);
v___x_5902_ = ((size_t)1ULL);
v___x_5903_ = lean_usize_add(v_i_5896_, v___x_5902_);
v_i_5896_ = v___x_5903_;
v_b_5898_ = v___x_5901_;
goto _start;
}
else
{
return v_b_5898_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__0___boxed(lean_object* v_as_5905_, lean_object* v_i_5906_, lean_object* v_stop_5907_, lean_object* v_b_5908_){
_start:
{
size_t v_i_boxed_5909_; size_t v_stop_boxed_5910_; lean_object* v_res_5911_; 
v_i_boxed_5909_ = lean_unbox_usize(v_i_5906_);
lean_dec(v_i_5906_);
v_stop_boxed_5910_ = lean_unbox_usize(v_stop_5907_);
lean_dec(v_stop_5907_);
v_res_5911_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__0(v_as_5905_, v_i_boxed_5909_, v_stop_boxed_5910_, v_b_5908_);
lean_dec_ref(v_as_5905_);
return v_res_5911_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__2(lean_object* v_as_5912_, size_t v_i_5913_, size_t v_stop_5914_, lean_object* v_b_5915_){
_start:
{
uint8_t v___x_5916_; 
v___x_5916_ = lean_usize_dec_eq(v_i_5913_, v_stop_5914_);
if (v___x_5916_ == 0)
{
lean_object* v___x_5917_; lean_object* v___x_5918_; size_t v___x_5919_; size_t v___x_5920_; 
v___x_5917_ = lean_array_uget_borrowed(v_as_5912_, v_i_5913_);
v___x_5918_ = l_Array_append___redArg(v_b_5915_, v___x_5917_);
v___x_5919_ = ((size_t)1ULL);
v___x_5920_ = lean_usize_add(v_i_5913_, v___x_5919_);
v_i_5913_ = v___x_5920_;
v_b_5915_ = v___x_5918_;
goto _start;
}
else
{
return v_b_5915_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__2___boxed(lean_object* v_as_5922_, lean_object* v_i_5923_, lean_object* v_stop_5924_, lean_object* v_b_5925_){
_start:
{
size_t v_i_boxed_5926_; size_t v_stop_boxed_5927_; lean_object* v_res_5928_; 
v_i_boxed_5926_ = lean_unbox_usize(v_i_5923_);
lean_dec(v_i_5923_);
v_stop_boxed_5927_ = lean_unbox_usize(v_stop_5924_);
lean_dec(v_stop_5924_);
v_res_5928_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__2(v_as_5922_, v_i_boxed_5926_, v_stop_boxed_5927_, v_b_5925_);
lean_dec_ref(v_as_5922_);
return v_res_5928_;
}
}
static lean_object* _init_l_Lean_Firefox_Profile_collide___closed__1(void){
_start:
{
lean_object* v___x_5930_; lean_object* v___x_5931_; 
v___x_5930_ = ((lean_object*)(l_Lean_Firefox_Profile_collide___closed__0));
v___x_5931_ = l_Lean_Firefox_Thread_new(v___x_5930_);
return v___x_5931_;
}
}
static lean_object* _init_l_Lean_Firefox_Profile_collide___closed__2(void){
_start:
{
double v___x_5932_; lean_object* v___x_5933_; lean_object* v___x_5934_; lean_object* v___x_5935_; 
v___x_5932_ = lean_float_of_bits(0ULL);
v___x_5933_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7);
v___x_5934_ = lean_obj_once(&l_Lean_Firefox_Profile_collide___closed__1, &l_Lean_Firefox_Profile_collide___closed__1_once, _init_l_Lean_Firefox_Profile_collide___closed__1);
v___x_5935_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v___x_5935_, 0, v___x_5934_);
lean_ctor_set(v___x_5935_, 1, v___x_5933_);
lean_ctor_set(v___x_5935_, 2, v___x_5933_);
lean_ctor_set(v___x_5935_, 3, v___x_5933_);
lean_ctor_set_float(v___x_5935_, sizeof(void*)*4, v___x_5932_);
return v___x_5935_;
}
}
static lean_object* _init_l_Lean_Firefox_Profile_collide___closed__3(void){
_start:
{
lean_object* v___x_5936_; lean_object* v___x_5937_; lean_object* v___x_5938_; 
v___x_5936_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7);
v___x_5937_ = lean_obj_once(&l_Lean_Firefox_Profile_collide___closed__2, &l_Lean_Firefox_Profile_collide___closed__2_once, _init_l_Lean_Firefox_Profile_collide___closed__2);
v___x_5938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5938_, 0, v___x_5937_);
lean_ctor_set(v___x_5938_, 1, v___x_5936_);
return v___x_5938_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_Profile_collide(lean_object* v_ps_5941_){
_start:
{
lean_object* v___x_5942_; lean_object* v___x_5943_; uint8_t v___x_5944_; 
v___x_5942_ = lean_unsigned_to_nat(0u);
v___x_5943_ = lean_array_get_size(v_ps_5941_);
v___x_5944_ = lean_nat_dec_lt(v___x_5942_, v___x_5943_);
if (v___x_5944_ == 0)
{
lean_object* v___x_5945_; 
lean_dec_ref(v_ps_5941_);
v___x_5945_ = lean_box(0);
return v___x_5945_;
}
else
{
lean_object* v___x_5946_; lean_object* v___y_5948_; lean_object* v___x_5965_; lean_object* v___y_5967_; size_t v_sz_5973_; size_t v___x_5974_; lean_object* v___x_5975_; lean_object* v___x_5976_; lean_object* v___x_5977_; uint8_t v___x_5978_; 
v___x_5946_ = lean_array_fget(v_ps_5941_, v___x_5942_);
v___x_5965_ = lean_obj_once(&l_Lean_Firefox_Profile_collide___closed__3, &l_Lean_Firefox_Profile_collide___closed__3_once, _init_l_Lean_Firefox_Profile_collide___closed__3);
v_sz_5973_ = lean_array_size(v_ps_5941_);
v___x_5974_ = ((size_t)0ULL);
v___x_5975_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_collide_spec__1(v_sz_5973_, v___x_5974_, v_ps_5941_);
v___x_5976_ = ((lean_object*)(l_Lean_Firefox_Profile_collide___closed__4));
v___x_5977_ = lean_array_get_size(v___x_5975_);
v___x_5978_ = lean_nat_dec_lt(v___x_5942_, v___x_5977_);
if (v___x_5978_ == 0)
{
lean_dec_ref(v___x_5975_);
v___y_5967_ = v___x_5976_;
goto v___jp_5966_;
}
else
{
size_t v___x_5979_; lean_object* v___x_5980_; 
v___x_5979_ = lean_usize_of_nat(v___x_5977_);
v___x_5980_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__2(v___x_5975_, v___x_5974_, v___x_5979_, v___x_5976_);
lean_dec_ref(v___x_5975_);
v___y_5967_ = v___x_5980_;
goto v___jp_5966_;
}
v___jp_5947_:
{
lean_object* v_toThreadWithMaps_5949_; lean_object* v_meta_5950_; lean_object* v_libs_5951_; lean_object* v___x_5953_; uint8_t v_isShared_5954_; uint8_t v_isSharedCheck_5963_; 
v_toThreadWithMaps_5949_ = lean_ctor_get(v___y_5948_, 0);
lean_inc_ref(v_toThreadWithMaps_5949_);
lean_dec_ref(v___y_5948_);
v_meta_5950_ = lean_ctor_get(v___x_5946_, 0);
v_libs_5951_ = lean_ctor_get(v___x_5946_, 1);
v_isSharedCheck_5963_ = !lean_is_exclusive(v___x_5946_);
if (v_isSharedCheck_5963_ == 0)
{
lean_object* v_unused_5964_; 
v_unused_5964_ = lean_ctor_get(v___x_5946_, 2);
lean_dec(v_unused_5964_);
v___x_5953_ = v___x_5946_;
v_isShared_5954_ = v_isSharedCheck_5963_;
goto v_resetjp_5952_;
}
else
{
lean_inc(v_libs_5951_);
lean_inc(v_meta_5950_);
lean_dec(v___x_5946_);
v___x_5953_ = lean_box(0);
v_isShared_5954_ = v_isSharedCheck_5963_;
goto v_resetjp_5952_;
}
v_resetjp_5952_:
{
lean_object* v_toThread_5955_; lean_object* v___x_5956_; lean_object* v___x_5957_; lean_object* v___x_5958_; lean_object* v___x_5960_; 
v_toThread_5955_ = lean_ctor_get(v_toThreadWithMaps_5949_, 0);
lean_inc_ref(v_toThread_5955_);
lean_dec_ref(v_toThreadWithMaps_5949_);
v___x_5956_ = lean_unsigned_to_nat(1u);
v___x_5957_ = lean_mk_empty_array_with_capacity(v___x_5956_);
v___x_5958_ = lean_array_push(v___x_5957_, v_toThread_5955_);
if (v_isShared_5954_ == 0)
{
lean_ctor_set(v___x_5953_, 2, v___x_5958_);
v___x_5960_ = v___x_5953_;
goto v_reusejp_5959_;
}
else
{
lean_object* v_reuseFailAlloc_5962_; 
v_reuseFailAlloc_5962_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5962_, 0, v_meta_5950_);
lean_ctor_set(v_reuseFailAlloc_5962_, 1, v_libs_5951_);
lean_ctor_set(v_reuseFailAlloc_5962_, 2, v___x_5958_);
v___x_5960_ = v_reuseFailAlloc_5962_;
goto v_reusejp_5959_;
}
v_reusejp_5959_:
{
lean_object* v___x_5961_; 
v___x_5961_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5961_, 0, v___x_5960_);
return v___x_5961_;
}
}
}
v___jp_5966_:
{
lean_object* v___x_5968_; uint8_t v___x_5969_; 
v___x_5968_ = lean_array_get_size(v___y_5967_);
v___x_5969_ = lean_nat_dec_lt(v___x_5942_, v___x_5968_);
if (v___x_5969_ == 0)
{
lean_dec_ref(v___y_5967_);
v___y_5948_ = v___x_5965_;
goto v___jp_5947_;
}
else
{
size_t v___x_5970_; size_t v___x_5971_; lean_object* v___x_5972_; 
v___x_5970_ = ((size_t)0ULL);
v___x_5971_ = lean_usize_of_nat(v___x_5968_);
v___x_5972_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__0(v___y_5967_, v___x_5970_, v___x_5971_, v___x_5965_);
lean_dec_ref(v___y_5967_);
v___y_5948_ = v___x_5972_;
goto v___jp_5947_;
}
}
}
}
}
lean_object* runtime_initialize_Lean_Util_Trace(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Util_Profiler(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Util_Trace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Firefox_instInhabitedMilliseconds_default = _init_l_Lean_Firefox_instInhabitedMilliseconds_default();
l_Lean_Firefox_instInhabitedMilliseconds = _init_l_Lean_Firefox_instInhabitedMilliseconds();
l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg___boxed__const__1 = _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg___boxed__const__1();
lean_mark_persistent(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg___boxed__const__1);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Util_Profiler(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Util_Trace(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Util_Profiler(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Util_Trace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_Profiler(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Util_Profiler(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Util_Profiler(builtin);
}
#ifdef __cplusplus
}
#endif
