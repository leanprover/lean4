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
double lean_float_of_nat(lean_object*);
uint8_t lean_float_beq(double, double);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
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
uint8_t lean_float_decLt(double, double);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint64_t lean_string_hash(lean_object*);
double lean_float_mul(double, double);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l_Lean_Json_getBool_x3f(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Float_ofScientific___boxed(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_trace_profiler_output_pp;
double l_Float_ofScientific(lean_object*, uint8_t, lean_object*);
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
lean_object* lean_io_mono_nanos_now();
double lean_float_div(double, double);
static lean_once_cell_t l_Lean_Firefox_instInhabitedMilliseconds_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_Firefox_instInhabitedMilliseconds_default___closed__0;
LEAN_EXPORT double l_Lean_Firefox_instInhabitedMilliseconds_default;
LEAN_EXPORT double l_Lean_Firefox_instInhabitedMilliseconds;
static lean_once_cell_t l_Lean_Firefox_instCoeFloatMilliseconds___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_Firefox_instCoeFloatMilliseconds___lam__0___closed__0;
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
static lean_once_cell_t l_Lean_Firefox_instCoeFloatMicroseconds___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_Firefox_instCoeFloatMicroseconds___lam__0___closed__0;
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
static lean_once_cell_t l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f___closed__0;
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
static lean_once_cell_t l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___boxed__const__1;
static lean_once_cell_t l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__1;
static lean_once_cell_t l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__2;
static const lean_array_object l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__3 = (const lean_object*)&l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__3_value;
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
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Firefox_Profile_export_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Firefox_Profile_export_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Firefox_Profile_export___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Firefox_Profile_export___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__5(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT double l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__0(lean_object*, double, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___closed__0___boxed__const__1;
static lean_once_cell_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___closed__0;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Firefox_Profile_export_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Firefox_Profile_export_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static lean_once_cell_t l_Lean_Firefox_Profile_export___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_Firefox_Profile_export___closed__1;
static const lean_string_object l_Lean_Firefox_Profile_export___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_Firefox_Profile_export___closed__2 = (const lean_object*)&l_Lean_Firefox_Profile_export___closed__2_value;
static const lean_string_object l_Lean_Firefox_Profile_export___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ms"};
static const lean_object* l_Lean_Firefox_Profile_export___closed__3 = (const lean_object*)&l_Lean_Firefox_Profile_export___closed__3_value;
static const lean_string_object l_Lean_Firefox_Profile_export___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 2, .m_data = "µs"};
static const lean_object* l_Lean_Firefox_Profile_export___closed__4 = (const lean_object*)&l_Lean_Firefox_Profile_export___closed__4_value;
static const lean_ctor_object l_Lean_Firefox_Profile_export___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Firefox_Profile_export___closed__3_value),((lean_object*)&l_Lean_Firefox_Profile_export___closed__3_value),((lean_object*)&l_Lean_Firefox_Profile_export___closed__4_value)}};
static const lean_object* l_Lean_Firefox_Profile_export___closed__5 = (const lean_object*)&l_Lean_Firefox_Profile_export___closed__5_value;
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
static double _init_l_Lean_Firefox_instCoeFloatMilliseconds___lam__0___closed__0(void){
_start:
{
lean_object* v___x_5_; double v___x_6_; 
v___x_5_ = lean_unsigned_to_nat(1000u);
v___x_6_ = lean_float_of_nat(v___x_5_);
return v___x_6_;
}
}
LEAN_EXPORT double l_Lean_Firefox_instCoeFloatMilliseconds___lam__0(double v_s_7_){
_start:
{
double v___x_8_; double v___x_9_; 
v___x_8_ = lean_float_once(&l_Lean_Firefox_instCoeFloatMilliseconds___lam__0___closed__0, &l_Lean_Firefox_instCoeFloatMilliseconds___lam__0___closed__0_once, _init_l_Lean_Firefox_instCoeFloatMilliseconds___lam__0___closed__0);
v___x_9_ = lean_float_mul(v_s_7_, v___x_8_);
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instCoeFloatMilliseconds___lam__0___boxed(lean_object* v_s_10_){
_start:
{
double v_s_boxed_11_; double v_res_12_; lean_object* v_r_13_; 
v_s_boxed_11_ = lean_unbox_float(v_s_10_);
lean_dec_ref(v_s_10_);
v_res_12_ = l_Lean_Firefox_instCoeFloatMilliseconds___lam__0(v_s_boxed_11_);
v_r_13_ = lean_box_float(v_res_12_);
return v_r_13_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonMilliseconds___lam__0(lean_object* v_j_20_){
_start:
{
lean_object* v___x_21_; 
v___x_21_ = l_Lean_Float_fromJson_x3f(v_j_20_);
if (lean_obj_tag(v___x_21_) == 0)
{
lean_object* v_a_22_; lean_object* v___x_24_; uint8_t v_isShared_25_; uint8_t v_isSharedCheck_29_; 
v_a_22_ = lean_ctor_get(v___x_21_, 0);
v_isSharedCheck_29_ = !lean_is_exclusive(v___x_21_);
if (v_isSharedCheck_29_ == 0)
{
v___x_24_ = v___x_21_;
v_isShared_25_ = v_isSharedCheck_29_;
goto v_resetjp_23_;
}
else
{
lean_inc(v_a_22_);
lean_dec(v___x_21_);
v___x_24_ = lean_box(0);
v_isShared_25_ = v_isSharedCheck_29_;
goto v_resetjp_23_;
}
v_resetjp_23_:
{
lean_object* v___x_27_; 
if (v_isShared_25_ == 0)
{
v___x_27_ = v___x_24_;
goto v_reusejp_26_;
}
else
{
lean_object* v_reuseFailAlloc_28_; 
v_reuseFailAlloc_28_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_28_, 0, v_a_22_);
v___x_27_ = v_reuseFailAlloc_28_;
goto v_reusejp_26_;
}
v_reusejp_26_:
{
return v___x_27_;
}
}
}
else
{
lean_object* v_a_30_; lean_object* v___x_32_; uint8_t v_isShared_33_; uint8_t v_isSharedCheck_37_; 
v_a_30_ = lean_ctor_get(v___x_21_, 0);
v_isSharedCheck_37_ = !lean_is_exclusive(v___x_21_);
if (v_isSharedCheck_37_ == 0)
{
v___x_32_ = v___x_21_;
v_isShared_33_ = v_isSharedCheck_37_;
goto v_resetjp_31_;
}
else
{
lean_inc(v_a_30_);
lean_dec(v___x_21_);
v___x_32_ = lean_box(0);
v_isShared_33_ = v_isSharedCheck_37_;
goto v_resetjp_31_;
}
v_resetjp_31_:
{
lean_object* v___x_35_; 
if (v_isShared_33_ == 0)
{
v___x_35_ = v___x_32_;
goto v_reusejp_34_;
}
else
{
lean_object* v_reuseFailAlloc_36_; 
v_reuseFailAlloc_36_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_36_, 0, v_a_30_);
v___x_35_ = v_reuseFailAlloc_36_;
goto v_reusejp_34_;
}
v_reusejp_34_:
{
return v___x_35_;
}
}
}
}
}
static double _init_l_Lean_Firefox_instCoeFloatMicroseconds___lam__0___closed__0(void){
_start:
{
lean_object* v___x_42_; double v___x_43_; 
v___x_42_ = lean_unsigned_to_nat(1000000u);
v___x_43_ = lean_float_of_nat(v___x_42_);
return v___x_43_;
}
}
LEAN_EXPORT double l_Lean_Firefox_instCoeFloatMicroseconds___lam__0(double v_s_44_){
_start:
{
double v___x_45_; double v___x_46_; 
v___x_45_ = lean_float_once(&l_Lean_Firefox_instCoeFloatMicroseconds___lam__0___closed__0, &l_Lean_Firefox_instCoeFloatMicroseconds___lam__0___closed__0_once, _init_l_Lean_Firefox_instCoeFloatMicroseconds___lam__0___closed__0);
v___x_46_ = lean_float_mul(v_s_44_, v___x_45_);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instCoeFloatMicroseconds___lam__0___boxed(lean_object* v_s_47_){
_start:
{
double v_s_boxed_48_; double v_res_49_; lean_object* v_r_50_; 
v_s_boxed_48_ = lean_unbox_float(v_s_47_);
lean_dec_ref(v_s_47_);
v_res_49_ = l_Lean_Firefox_instCoeFloatMicroseconds___lam__0(v_s_boxed_48_);
v_r_50_ = lean_box_float(v_res_49_);
return v_r_50_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__0(lean_object* v_j_56_, lean_object* v_k_57_){
_start:
{
lean_object* v___x_58_; lean_object* v___x_59_; 
v___x_58_ = l_Lean_Json_getObjValD(v_j_56_, v_k_57_);
v___x_59_ = l_Lean_Name_fromJson_x3f(v___x_58_);
return v___x_59_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__0___boxed(lean_object* v_j_60_, lean_object* v_k_61_){
_start:
{
lean_object* v_res_62_; 
v_res_62_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__0(v_j_60_, v_k_61_);
lean_dec_ref(v_k_61_);
return v_res_62_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(lean_object* v_j_63_, lean_object* v_k_64_){
_start:
{
lean_object* v___x_65_; lean_object* v___x_66_; 
v___x_65_ = l_Lean_Json_getObjValD(v_j_63_, v_k_64_);
v___x_66_ = l_Lean_Json_getStr_x3f(v___x_65_);
return v___x_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1___boxed(lean_object* v_j_67_, lean_object* v_k_68_){
_start:
{
lean_object* v_res_69_; 
v_res_69_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(v_j_67_, v_k_68_);
lean_dec_ref(v_k_68_);
return v_res_69_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2_spec__3(size_t v_sz_70_, size_t v_i_71_, lean_object* v_bs_72_){
_start:
{
uint8_t v___x_73_; 
v___x_73_ = lean_usize_dec_lt(v_i_71_, v_sz_70_);
if (v___x_73_ == 0)
{
lean_object* v___x_74_; 
v___x_74_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_74_, 0, v_bs_72_);
return v___x_74_;
}
else
{
lean_object* v_v_75_; lean_object* v___x_76_; 
v_v_75_ = lean_array_uget_borrowed(v_bs_72_, v_i_71_);
lean_inc(v_v_75_);
v___x_76_ = l_Lean_Json_getStr_x3f(v_v_75_);
if (lean_obj_tag(v___x_76_) == 0)
{
lean_object* v_a_77_; lean_object* v___x_79_; uint8_t v_isShared_80_; uint8_t v_isSharedCheck_84_; 
lean_dec_ref(v_bs_72_);
v_a_77_ = lean_ctor_get(v___x_76_, 0);
v_isSharedCheck_84_ = !lean_is_exclusive(v___x_76_);
if (v_isSharedCheck_84_ == 0)
{
v___x_79_ = v___x_76_;
v_isShared_80_ = v_isSharedCheck_84_;
goto v_resetjp_78_;
}
else
{
lean_inc(v_a_77_);
lean_dec(v___x_76_);
v___x_79_ = lean_box(0);
v_isShared_80_ = v_isSharedCheck_84_;
goto v_resetjp_78_;
}
v_resetjp_78_:
{
lean_object* v___x_82_; 
if (v_isShared_80_ == 0)
{
v___x_82_ = v___x_79_;
goto v_reusejp_81_;
}
else
{
lean_object* v_reuseFailAlloc_83_; 
v_reuseFailAlloc_83_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_83_, 0, v_a_77_);
v___x_82_ = v_reuseFailAlloc_83_;
goto v_reusejp_81_;
}
v_reusejp_81_:
{
return v___x_82_;
}
}
}
else
{
lean_object* v_a_85_; lean_object* v___x_86_; lean_object* v_bs_x27_87_; size_t v___x_88_; size_t v___x_89_; lean_object* v___x_90_; 
v_a_85_ = lean_ctor_get(v___x_76_, 0);
lean_inc(v_a_85_);
lean_dec_ref_known(v___x_76_, 1);
v___x_86_ = lean_unsigned_to_nat(0u);
v_bs_x27_87_ = lean_array_uset(v_bs_72_, v_i_71_, v___x_86_);
v___x_88_ = ((size_t)1ULL);
v___x_89_ = lean_usize_add(v_i_71_, v___x_88_);
v___x_90_ = lean_array_uset(v_bs_x27_87_, v_i_71_, v_a_85_);
v_i_71_ = v___x_89_;
v_bs_72_ = v___x_90_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2_spec__3___boxed(lean_object* v_sz_92_, lean_object* v_i_93_, lean_object* v_bs_94_){
_start:
{
size_t v_sz_boxed_95_; size_t v_i_boxed_96_; lean_object* v_res_97_; 
v_sz_boxed_95_ = lean_unbox_usize(v_sz_92_);
lean_dec(v_sz_92_);
v_i_boxed_96_ = lean_unbox_usize(v_i_93_);
lean_dec(v_i_93_);
v_res_97_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2_spec__3(v_sz_boxed_95_, v_i_boxed_96_, v_bs_94_);
return v_res_97_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2(lean_object* v_x_100_){
_start:
{
if (lean_obj_tag(v_x_100_) == 4)
{
lean_object* v_elems_101_; size_t v_sz_102_; size_t v___x_103_; lean_object* v___x_104_; 
v_elems_101_ = lean_ctor_get(v_x_100_, 0);
lean_inc_ref(v_elems_101_);
lean_dec_ref_known(v_x_100_, 1);
v_sz_102_ = lean_array_size(v_elems_101_);
v___x_103_ = ((size_t)0ULL);
v___x_104_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2_spec__3(v_sz_102_, v___x_103_, v_elems_101_);
return v___x_104_;
}
else
{
lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_105_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_106_ = lean_unsigned_to_nat(80u);
v___x_107_ = l_Lean_Json_pretty(v_x_100_, v___x_106_);
v___x_108_ = lean_string_append(v___x_105_, v___x_107_);
lean_dec_ref(v___x_107_);
v___x_109_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_110_ = lean_string_append(v___x_108_, v___x_109_);
v___x_111_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_111_, 0, v___x_110_);
return v___x_111_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2(lean_object* v_j_112_, lean_object* v_k_113_){
_start:
{
lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_114_ = l_Lean_Json_getObjValD(v_j_112_, v_k_113_);
v___x_115_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2(v___x_114_);
return v___x_115_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2___boxed(lean_object* v_j_116_, lean_object* v_k_117_){
_start:
{
lean_object* v_res_118_; 
v_res_118_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2(v_j_116_, v_k_117_);
lean_dec_ref(v_k_117_);
return v_res_118_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__5(void){
_start:
{
uint8_t v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; 
v___x_127_ = 1;
v___x_128_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__4));
v___x_129_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_128_, v___x_127_);
return v___x_129_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7(void){
_start:
{
lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; 
v___x_131_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_132_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__5, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__5_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__5);
v___x_133_ = lean_string_append(v___x_132_, v___x_131_);
return v___x_133_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9(void){
_start:
{
uint8_t v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; 
v___x_136_ = 1;
v___x_137_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__8));
v___x_138_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_137_, v___x_136_);
return v___x_138_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__10(void){
_start:
{
lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; 
v___x_139_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9);
v___x_140_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7);
v___x_141_ = lean_string_append(v___x_140_, v___x_139_);
return v___x_141_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__12(void){
_start:
{
lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; 
v___x_143_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_144_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__10, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__10_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__10);
v___x_145_ = lean_string_append(v___x_144_, v___x_143_);
return v___x_145_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__15(void){
_start:
{
uint8_t v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; 
v___x_149_ = 1;
v___x_150_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__14));
v___x_151_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_150_, v___x_149_);
return v___x_151_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__16(void){
_start:
{
lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; 
v___x_152_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__15, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__15_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__15);
v___x_153_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7);
v___x_154_ = lean_string_append(v___x_153_, v___x_152_);
return v___x_154_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__17(void){
_start:
{
lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; 
v___x_155_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_156_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__16, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__16_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__16);
v___x_157_ = lean_string_append(v___x_156_, v___x_155_);
return v___x_157_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__20(void){
_start:
{
uint8_t v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; 
v___x_161_ = 1;
v___x_162_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__19));
v___x_163_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_162_, v___x_161_);
return v___x_163_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__21(void){
_start:
{
lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; 
v___x_164_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__20, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__20_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__20);
v___x_165_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7);
v___x_166_ = lean_string_append(v___x_165_, v___x_164_);
return v___x_166_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__22(void){
_start:
{
lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; 
v___x_167_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_168_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__21, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__21_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__21);
v___x_169_ = lean_string_append(v___x_168_, v___x_167_);
return v___x_169_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson(lean_object* v_json_170_){
_start:
{
lean_object* v___x_171_; lean_object* v___x_172_; 
v___x_171_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0));
lean_inc(v_json_170_);
v___x_172_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__0(v_json_170_, v___x_171_);
if (lean_obj_tag(v___x_172_) == 0)
{
lean_object* v_a_173_; lean_object* v___x_175_; uint8_t v_isShared_176_; uint8_t v_isSharedCheck_182_; 
lean_dec(v_json_170_);
v_a_173_ = lean_ctor_get(v___x_172_, 0);
v_isSharedCheck_182_ = !lean_is_exclusive(v___x_172_);
if (v_isSharedCheck_182_ == 0)
{
v___x_175_ = v___x_172_;
v_isShared_176_ = v_isSharedCheck_182_;
goto v_resetjp_174_;
}
else
{
lean_inc(v_a_173_);
lean_dec(v___x_172_);
v___x_175_ = lean_box(0);
v_isShared_176_ = v_isSharedCheck_182_;
goto v_resetjp_174_;
}
v_resetjp_174_:
{
lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_180_; 
v___x_177_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__12, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__12_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__12);
v___x_178_ = lean_string_append(v___x_177_, v_a_173_);
lean_dec(v_a_173_);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 0, v___x_178_);
v___x_180_ = v___x_175_;
goto v_reusejp_179_;
}
else
{
lean_object* v_reuseFailAlloc_181_; 
v_reuseFailAlloc_181_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_181_, 0, v___x_178_);
v___x_180_ = v_reuseFailAlloc_181_;
goto v_reusejp_179_;
}
v_reusejp_179_:
{
return v___x_180_;
}
}
}
else
{
lean_object* v_a_183_; lean_object* v___x_184_; lean_object* v___x_185_; 
v_a_183_ = lean_ctor_get(v___x_172_, 0);
lean_inc(v_a_183_);
lean_dec_ref_known(v___x_172_, 1);
v___x_184_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__13));
lean_inc(v_json_170_);
v___x_185_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(v_json_170_, v___x_184_);
if (lean_obj_tag(v___x_185_) == 0)
{
lean_object* v_a_186_; lean_object* v___x_188_; uint8_t v_isShared_189_; uint8_t v_isSharedCheck_195_; 
lean_dec(v_a_183_);
lean_dec(v_json_170_);
v_a_186_ = lean_ctor_get(v___x_185_, 0);
v_isSharedCheck_195_ = !lean_is_exclusive(v___x_185_);
if (v_isSharedCheck_195_ == 0)
{
v___x_188_ = v___x_185_;
v_isShared_189_ = v_isSharedCheck_195_;
goto v_resetjp_187_;
}
else
{
lean_inc(v_a_186_);
lean_dec(v___x_185_);
v___x_188_ = lean_box(0);
v_isShared_189_ = v_isSharedCheck_195_;
goto v_resetjp_187_;
}
v_resetjp_187_:
{
lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_193_; 
v___x_190_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__17, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__17_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__17);
v___x_191_ = lean_string_append(v___x_190_, v_a_186_);
lean_dec(v_a_186_);
if (v_isShared_189_ == 0)
{
lean_ctor_set(v___x_188_, 0, v___x_191_);
v___x_193_ = v___x_188_;
goto v_reusejp_192_;
}
else
{
lean_object* v_reuseFailAlloc_194_; 
v_reuseFailAlloc_194_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_194_, 0, v___x_191_);
v___x_193_ = v_reuseFailAlloc_194_;
goto v_reusejp_192_;
}
v_reusejp_192_:
{
return v___x_193_;
}
}
}
else
{
lean_object* v_a_196_; lean_object* v___x_197_; lean_object* v___x_198_; 
v_a_196_ = lean_ctor_get(v___x_185_, 0);
lean_inc(v_a_196_);
lean_dec_ref_known(v___x_185_, 1);
v___x_197_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__18));
v___x_198_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2(v_json_170_, v___x_197_);
if (lean_obj_tag(v___x_198_) == 0)
{
lean_object* v_a_199_; lean_object* v___x_201_; uint8_t v_isShared_202_; uint8_t v_isSharedCheck_208_; 
lean_dec(v_a_196_);
lean_dec(v_a_183_);
v_a_199_ = lean_ctor_get(v___x_198_, 0);
v_isSharedCheck_208_ = !lean_is_exclusive(v___x_198_);
if (v_isSharedCheck_208_ == 0)
{
v___x_201_ = v___x_198_;
v_isShared_202_ = v_isSharedCheck_208_;
goto v_resetjp_200_;
}
else
{
lean_inc(v_a_199_);
lean_dec(v___x_198_);
v___x_201_ = lean_box(0);
v_isShared_202_ = v_isSharedCheck_208_;
goto v_resetjp_200_;
}
v_resetjp_200_:
{
lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_206_; 
v___x_203_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__22, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__22_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__22);
v___x_204_ = lean_string_append(v___x_203_, v_a_199_);
lean_dec(v_a_199_);
if (v_isShared_202_ == 0)
{
lean_ctor_set(v___x_201_, 0, v___x_204_);
v___x_206_ = v___x_201_;
goto v_reusejp_205_;
}
else
{
lean_object* v_reuseFailAlloc_207_; 
v_reuseFailAlloc_207_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_207_, 0, v___x_204_);
v___x_206_ = v_reuseFailAlloc_207_;
goto v_reusejp_205_;
}
v_reusejp_205_:
{
return v___x_206_;
}
}
}
else
{
lean_object* v_a_209_; lean_object* v___x_211_; uint8_t v_isShared_212_; uint8_t v_isSharedCheck_217_; 
v_a_209_ = lean_ctor_get(v___x_198_, 0);
v_isSharedCheck_217_ = !lean_is_exclusive(v___x_198_);
if (v_isSharedCheck_217_ == 0)
{
v___x_211_ = v___x_198_;
v_isShared_212_ = v_isSharedCheck_217_;
goto v_resetjp_210_;
}
else
{
lean_inc(v_a_209_);
lean_dec(v___x_198_);
v___x_211_ = lean_box(0);
v_isShared_212_ = v_isSharedCheck_217_;
goto v_resetjp_210_;
}
v_resetjp_210_:
{
lean_object* v___x_213_; lean_object* v___x_215_; 
v___x_213_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_213_, 0, v_a_183_);
lean_ctor_set(v___x_213_, 1, v_a_196_);
lean_ctor_set(v___x_213_, 2, v_a_209_);
if (v_isShared_212_ == 0)
{
lean_ctor_set(v___x_211_, 0, v___x_213_);
v___x_215_ = v___x_211_;
goto v_reusejp_214_;
}
else
{
lean_object* v_reuseFailAlloc_216_; 
v_reuseFailAlloc_216_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_216_, 0, v___x_213_);
v___x_215_ = v_reuseFailAlloc_216_;
goto v_reusejp_214_;
}
v_reusejp_214_:
{
return v___x_215_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonCategory_toJson_spec__0_spec__0(size_t v_sz_220_, size_t v_i_221_, lean_object* v_bs_222_){
_start:
{
uint8_t v___x_223_; 
v___x_223_ = lean_usize_dec_lt(v_i_221_, v_sz_220_);
if (v___x_223_ == 0)
{
return v_bs_222_;
}
else
{
lean_object* v_v_224_; lean_object* v___x_225_; lean_object* v_bs_x27_226_; lean_object* v___x_227_; size_t v___x_228_; size_t v___x_229_; lean_object* v___x_230_; 
v_v_224_ = lean_array_uget(v_bs_222_, v_i_221_);
v___x_225_ = lean_unsigned_to_nat(0u);
v_bs_x27_226_ = lean_array_uset(v_bs_222_, v_i_221_, v___x_225_);
v___x_227_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_227_, 0, v_v_224_);
v___x_228_ = ((size_t)1ULL);
v___x_229_ = lean_usize_add(v_i_221_, v___x_228_);
v___x_230_ = lean_array_uset(v_bs_x27_226_, v_i_221_, v___x_227_);
v_i_221_ = v___x_229_;
v_bs_222_ = v___x_230_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonCategory_toJson_spec__0_spec__0___boxed(lean_object* v_sz_232_, lean_object* v_i_233_, lean_object* v_bs_234_){
_start:
{
size_t v_sz_boxed_235_; size_t v_i_boxed_236_; lean_object* v_res_237_; 
v_sz_boxed_235_ = lean_unbox_usize(v_sz_232_);
lean_dec(v_sz_232_);
v_i_boxed_236_ = lean_unbox_usize(v_i_233_);
lean_dec(v_i_233_);
v_res_237_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonCategory_toJson_spec__0_spec__0(v_sz_boxed_235_, v_i_boxed_236_, v_bs_234_);
return v_res_237_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonCategory_toJson_spec__0(lean_object* v_a_238_){
_start:
{
size_t v_sz_239_; size_t v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; 
v_sz_239_ = lean_array_size(v_a_238_);
v___x_240_ = ((size_t)0ULL);
v___x_241_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonCategory_toJson_spec__0_spec__0(v_sz_239_, v___x_240_, v_a_238_);
v___x_242_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_242_, 0, v___x_241_);
return v___x_242_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(lean_object* v_a_243_, lean_object* v_a_244_){
_start:
{
if (lean_obj_tag(v_a_243_) == 0)
{
lean_object* v___x_245_; 
v___x_245_ = lean_array_to_list(v_a_244_);
return v___x_245_;
}
else
{
lean_object* v_head_246_; lean_object* v_tail_247_; lean_object* v___x_248_; 
v_head_246_ = lean_ctor_get(v_a_243_, 0);
lean_inc(v_head_246_);
v_tail_247_ = lean_ctor_get(v_a_243_, 1);
lean_inc(v_tail_247_);
lean_dec_ref_known(v_a_243_, 2);
v___x_248_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_244_, v_head_246_);
v_a_243_ = v_tail_247_;
v_a_244_ = v___x_248_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonCategory_toJson(lean_object* v_x_252_){
_start:
{
lean_object* v_name_253_; lean_object* v_color_254_; lean_object* v_subcategories_255_; lean_object* v___x_256_; uint8_t v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; 
v_name_253_ = lean_ctor_get(v_x_252_, 0);
lean_inc(v_name_253_);
v_color_254_ = lean_ctor_get(v_x_252_, 1);
lean_inc_ref(v_color_254_);
v_subcategories_255_ = lean_ctor_get(v_x_252_, 2);
lean_inc_ref(v_subcategories_255_);
lean_dec_ref(v_x_252_);
v___x_256_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0));
v___x_257_ = 1;
v___x_258_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_253_, v___x_257_);
v___x_259_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_259_, 0, v___x_258_);
v___x_260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_260_, 0, v___x_256_);
lean_ctor_set(v___x_260_, 1, v___x_259_);
v___x_261_ = lean_box(0);
v___x_262_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_262_, 0, v___x_260_);
lean_ctor_set(v___x_262_, 1, v___x_261_);
v___x_263_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__13));
v___x_264_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_264_, 0, v_color_254_);
v___x_265_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_265_, 0, v___x_263_);
lean_ctor_set(v___x_265_, 1, v___x_264_);
v___x_266_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_266_, 0, v___x_265_);
lean_ctor_set(v___x_266_, 1, v___x_261_);
v___x_267_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__18));
v___x_268_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonCategory_toJson_spec__0(v_subcategories_255_);
v___x_269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_269_, 0, v___x_267_);
lean_ctor_set(v___x_269_, 1, v___x_268_);
v___x_270_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_270_, 0, v___x_269_);
lean_ctor_set(v___x_270_, 1, v___x_261_);
v___x_271_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_271_, 0, v___x_270_);
lean_ctor_set(v___x_271_, 1, v___x_261_);
v___x_272_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_272_, 0, v___x_266_);
lean_ctor_set(v___x_272_, 1, v___x_271_);
v___x_273_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_273_, 0, v___x_262_);
lean_ctor_set(v___x_273_, 1, v___x_272_);
v___x_274_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_275_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_273_, v___x_274_);
v___x_276_ = l_Lean_Json_mkObj(v___x_275_);
lean_dec(v___x_275_);
return v___x_276_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__3(void){
_start:
{
uint8_t v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; 
v___x_285_ = 1;
v___x_286_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__2));
v___x_287_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_286_, v___x_285_);
return v___x_287_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4(void){
_start:
{
lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; 
v___x_288_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_289_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__3, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__3);
v___x_290_ = lean_string_append(v___x_289_, v___x_288_);
return v___x_290_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__6(void){
_start:
{
uint8_t v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; 
v___x_293_ = 1;
v___x_294_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__5));
v___x_295_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_294_, v___x_293_);
return v___x_295_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__7(void){
_start:
{
lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; 
v___x_296_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__6, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__6);
v___x_297_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4);
v___x_298_ = lean_string_append(v___x_297_, v___x_296_);
return v___x_298_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__8(void){
_start:
{
lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; 
v___x_299_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_300_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__7, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__7);
v___x_301_ = lean_string_append(v___x_300_, v___x_299_);
return v___x_301_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__11(void){
_start:
{
uint8_t v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; 
v___x_305_ = 1;
v___x_306_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__10));
v___x_307_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_306_, v___x_305_);
return v___x_307_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__12(void){
_start:
{
lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; 
v___x_308_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__11, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__11_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__11);
v___x_309_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4);
v___x_310_ = lean_string_append(v___x_309_, v___x_308_);
return v___x_310_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__13(void){
_start:
{
lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; 
v___x_311_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_312_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__12, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__12_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__12);
v___x_313_ = lean_string_append(v___x_312_, v___x_311_);
return v___x_313_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__16(void){
_start:
{
uint8_t v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; 
v___x_317_ = 1;
v___x_318_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__15));
v___x_319_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_318_, v___x_317_);
return v___x_319_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__17(void){
_start:
{
lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; 
v___x_320_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__16, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__16_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__16);
v___x_321_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4);
v___x_322_ = lean_string_append(v___x_321_, v___x_320_);
return v___x_322_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__18(void){
_start:
{
lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; 
v___x_323_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_324_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__17, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__17_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__17);
v___x_325_ = lean_string_append(v___x_324_, v___x_323_);
return v___x_325_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonSampleUnits_fromJson(lean_object* v_json_326_){
_start:
{
lean_object* v___x_327_; lean_object* v___x_328_; 
v___x_327_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__0));
lean_inc(v_json_326_);
v___x_328_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(v_json_326_, v___x_327_);
if (lean_obj_tag(v___x_328_) == 0)
{
lean_object* v_a_329_; lean_object* v___x_331_; uint8_t v_isShared_332_; uint8_t v_isSharedCheck_338_; 
lean_dec(v_json_326_);
v_a_329_ = lean_ctor_get(v___x_328_, 0);
v_isSharedCheck_338_ = !lean_is_exclusive(v___x_328_);
if (v_isSharedCheck_338_ == 0)
{
v___x_331_ = v___x_328_;
v_isShared_332_ = v_isSharedCheck_338_;
goto v_resetjp_330_;
}
else
{
lean_inc(v_a_329_);
lean_dec(v___x_328_);
v___x_331_ = lean_box(0);
v_isShared_332_ = v_isSharedCheck_338_;
goto v_resetjp_330_;
}
v_resetjp_330_:
{
lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_336_; 
v___x_333_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__8, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__8_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__8);
v___x_334_ = lean_string_append(v___x_333_, v_a_329_);
lean_dec(v_a_329_);
if (v_isShared_332_ == 0)
{
lean_ctor_set(v___x_331_, 0, v___x_334_);
v___x_336_ = v___x_331_;
goto v_reusejp_335_;
}
else
{
lean_object* v_reuseFailAlloc_337_; 
v_reuseFailAlloc_337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_337_, 0, v___x_334_);
v___x_336_ = v_reuseFailAlloc_337_;
goto v_reusejp_335_;
}
v_reusejp_335_:
{
return v___x_336_;
}
}
}
else
{
lean_object* v_a_339_; lean_object* v___x_340_; lean_object* v___x_341_; 
v_a_339_ = lean_ctor_get(v___x_328_, 0);
lean_inc(v_a_339_);
lean_dec_ref_known(v___x_328_, 1);
v___x_340_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__9));
lean_inc(v_json_326_);
v___x_341_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(v_json_326_, v___x_340_);
if (lean_obj_tag(v___x_341_) == 0)
{
lean_object* v_a_342_; lean_object* v___x_344_; uint8_t v_isShared_345_; uint8_t v_isSharedCheck_351_; 
lean_dec(v_a_339_);
lean_dec(v_json_326_);
v_a_342_ = lean_ctor_get(v___x_341_, 0);
v_isSharedCheck_351_ = !lean_is_exclusive(v___x_341_);
if (v_isSharedCheck_351_ == 0)
{
v___x_344_ = v___x_341_;
v_isShared_345_ = v_isSharedCheck_351_;
goto v_resetjp_343_;
}
else
{
lean_inc(v_a_342_);
lean_dec(v___x_341_);
v___x_344_ = lean_box(0);
v_isShared_345_ = v_isSharedCheck_351_;
goto v_resetjp_343_;
}
v_resetjp_343_:
{
lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_349_; 
v___x_346_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__13, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__13_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__13);
v___x_347_ = lean_string_append(v___x_346_, v_a_342_);
lean_dec(v_a_342_);
if (v_isShared_345_ == 0)
{
lean_ctor_set(v___x_344_, 0, v___x_347_);
v___x_349_ = v___x_344_;
goto v_reusejp_348_;
}
else
{
lean_object* v_reuseFailAlloc_350_; 
v_reuseFailAlloc_350_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_350_, 0, v___x_347_);
v___x_349_ = v_reuseFailAlloc_350_;
goto v_reusejp_348_;
}
v_reusejp_348_:
{
return v___x_349_;
}
}
}
else
{
lean_object* v_a_352_; lean_object* v___x_353_; lean_object* v___x_354_; 
v_a_352_ = lean_ctor_get(v___x_341_, 0);
lean_inc(v_a_352_);
lean_dec_ref_known(v___x_341_, 1);
v___x_353_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__14));
v___x_354_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(v_json_326_, v___x_353_);
if (lean_obj_tag(v___x_354_) == 0)
{
lean_object* v_a_355_; lean_object* v___x_357_; uint8_t v_isShared_358_; uint8_t v_isSharedCheck_364_; 
lean_dec(v_a_352_);
lean_dec(v_a_339_);
v_a_355_ = lean_ctor_get(v___x_354_, 0);
v_isSharedCheck_364_ = !lean_is_exclusive(v___x_354_);
if (v_isSharedCheck_364_ == 0)
{
v___x_357_ = v___x_354_;
v_isShared_358_ = v_isSharedCheck_364_;
goto v_resetjp_356_;
}
else
{
lean_inc(v_a_355_);
lean_dec(v___x_354_);
v___x_357_ = lean_box(0);
v_isShared_358_ = v_isSharedCheck_364_;
goto v_resetjp_356_;
}
v_resetjp_356_:
{
lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_362_; 
v___x_359_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__18, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__18_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__18);
v___x_360_ = lean_string_append(v___x_359_, v_a_355_);
lean_dec(v_a_355_);
if (v_isShared_358_ == 0)
{
lean_ctor_set(v___x_357_, 0, v___x_360_);
v___x_362_ = v___x_357_;
goto v_reusejp_361_;
}
else
{
lean_object* v_reuseFailAlloc_363_; 
v_reuseFailAlloc_363_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_363_, 0, v___x_360_);
v___x_362_ = v_reuseFailAlloc_363_;
goto v_reusejp_361_;
}
v_reusejp_361_:
{
return v___x_362_;
}
}
}
else
{
lean_object* v_a_365_; lean_object* v___x_367_; uint8_t v_isShared_368_; uint8_t v_isSharedCheck_373_; 
v_a_365_ = lean_ctor_get(v___x_354_, 0);
v_isSharedCheck_373_ = !lean_is_exclusive(v___x_354_);
if (v_isSharedCheck_373_ == 0)
{
v___x_367_ = v___x_354_;
v_isShared_368_ = v_isSharedCheck_373_;
goto v_resetjp_366_;
}
else
{
lean_inc(v_a_365_);
lean_dec(v___x_354_);
v___x_367_ = lean_box(0);
v_isShared_368_ = v_isSharedCheck_373_;
goto v_resetjp_366_;
}
v_resetjp_366_:
{
lean_object* v___x_369_; lean_object* v___x_371_; 
v___x_369_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_369_, 0, v_a_339_);
lean_ctor_set(v___x_369_, 1, v_a_352_);
lean_ctor_set(v___x_369_, 2, v_a_365_);
if (v_isShared_368_ == 0)
{
lean_ctor_set(v___x_367_, 0, v___x_369_);
v___x_371_ = v___x_367_;
goto v_reusejp_370_;
}
else
{
lean_object* v_reuseFailAlloc_372_; 
v_reuseFailAlloc_372_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_372_, 0, v___x_369_);
v___x_371_ = v_reuseFailAlloc_372_;
goto v_reusejp_370_;
}
v_reusejp_370_:
{
return v___x_371_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonSampleUnits_toJson(lean_object* v_x_376_){
_start:
{
lean_object* v_time_377_; lean_object* v_eventDelay_378_; lean_object* v_threadCPUDelta_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; 
v_time_377_ = lean_ctor_get(v_x_376_, 0);
v_eventDelay_378_ = lean_ctor_get(v_x_376_, 1);
v_threadCPUDelta_379_ = lean_ctor_get(v_x_376_, 2);
v___x_380_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__0));
lean_inc_ref(v_time_377_);
v___x_381_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_381_, 0, v_time_377_);
v___x_382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_382_, 0, v___x_380_);
lean_ctor_set(v___x_382_, 1, v___x_381_);
v___x_383_ = lean_box(0);
v___x_384_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_384_, 0, v___x_382_);
lean_ctor_set(v___x_384_, 1, v___x_383_);
v___x_385_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__9));
lean_inc_ref(v_eventDelay_378_);
v___x_386_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_386_, 0, v_eventDelay_378_);
v___x_387_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_387_, 0, v___x_385_);
lean_ctor_set(v___x_387_, 1, v___x_386_);
v___x_388_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_388_, 0, v___x_387_);
lean_ctor_set(v___x_388_, 1, v___x_383_);
v___x_389_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__14));
lean_inc_ref(v_threadCPUDelta_379_);
v___x_390_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_390_, 0, v_threadCPUDelta_379_);
v___x_391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_391_, 0, v___x_389_);
lean_ctor_set(v___x_391_, 1, v___x_390_);
v___x_392_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_392_, 0, v___x_391_);
lean_ctor_set(v___x_392_, 1, v___x_383_);
v___x_393_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_393_, 0, v___x_392_);
lean_ctor_set(v___x_393_, 1, v___x_383_);
v___x_394_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_394_, 0, v___x_388_);
lean_ctor_set(v___x_394_, 1, v___x_393_);
v___x_395_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_395_, 0, v___x_384_);
lean_ctor_set(v___x_395_, 1, v___x_394_);
v___x_396_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_397_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_395_, v___x_396_);
v___x_398_ = l_Lean_Json_mkObj(v___x_397_);
lean_dec(v___x_397_);
return v___x_398_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonSampleUnits_toJson___boxed(lean_object* v_x_399_){
_start:
{
lean_object* v_res_400_; 
v_res_400_ = l_Lean_Firefox_instToJsonSampleUnits_toJson(v_x_399_);
lean_dec_ref(v_x_399_);
return v_res_400_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__0(lean_object* v_j_403_, lean_object* v_k_404_){
_start:
{
lean_object* v___x_405_; lean_object* v___x_406_; 
v___x_405_ = l_Lean_Json_getObjValD(v_j_403_, v_k_404_);
v___x_406_ = l_Lean_Float_fromJson_x3f(v___x_405_);
if (lean_obj_tag(v___x_406_) == 0)
{
lean_object* v_a_407_; lean_object* v___x_409_; uint8_t v_isShared_410_; uint8_t v_isSharedCheck_414_; 
v_a_407_ = lean_ctor_get(v___x_406_, 0);
v_isSharedCheck_414_ = !lean_is_exclusive(v___x_406_);
if (v_isSharedCheck_414_ == 0)
{
v___x_409_ = v___x_406_;
v_isShared_410_ = v_isSharedCheck_414_;
goto v_resetjp_408_;
}
else
{
lean_inc(v_a_407_);
lean_dec(v___x_406_);
v___x_409_ = lean_box(0);
v_isShared_410_ = v_isSharedCheck_414_;
goto v_resetjp_408_;
}
v_resetjp_408_:
{
lean_object* v___x_412_; 
if (v_isShared_410_ == 0)
{
v___x_412_ = v___x_409_;
goto v_reusejp_411_;
}
else
{
lean_object* v_reuseFailAlloc_413_; 
v_reuseFailAlloc_413_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_413_, 0, v_a_407_);
v___x_412_ = v_reuseFailAlloc_413_;
goto v_reusejp_411_;
}
v_reusejp_411_:
{
return v___x_412_;
}
}
}
else
{
lean_object* v_a_415_; lean_object* v___x_417_; uint8_t v_isShared_418_; uint8_t v_isSharedCheck_422_; 
v_a_415_ = lean_ctor_get(v___x_406_, 0);
v_isSharedCheck_422_ = !lean_is_exclusive(v___x_406_);
if (v_isSharedCheck_422_ == 0)
{
v___x_417_ = v___x_406_;
v_isShared_418_ = v_isSharedCheck_422_;
goto v_resetjp_416_;
}
else
{
lean_inc(v_a_415_);
lean_dec(v___x_406_);
v___x_417_ = lean_box(0);
v_isShared_418_ = v_isSharedCheck_422_;
goto v_resetjp_416_;
}
v_resetjp_416_:
{
lean_object* v___x_420_; 
if (v_isShared_418_ == 0)
{
v___x_420_ = v___x_417_;
goto v_reusejp_419_;
}
else
{
lean_object* v_reuseFailAlloc_421_; 
v_reuseFailAlloc_421_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_421_, 0, v_a_415_);
v___x_420_ = v_reuseFailAlloc_421_;
goto v_reusejp_419_;
}
v_reusejp_419_:
{
return v___x_420_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__0___boxed(lean_object* v_j_423_, lean_object* v_k_424_){
_start:
{
lean_object* v_res_425_; 
v_res_425_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__0(v_j_423_, v_k_424_);
lean_dec_ref(v_k_424_);
return v_res_425_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(lean_object* v_j_426_, lean_object* v_k_427_){
_start:
{
lean_object* v___x_428_; lean_object* v___x_429_; 
v___x_428_ = l_Lean_Json_getObjValD(v_j_426_, v_k_427_);
v___x_429_ = l_Lean_Json_getNat_x3f(v___x_428_);
return v___x_429_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2___boxed(lean_object* v_j_430_, lean_object* v_k_431_){
_start:
{
lean_object* v_res_432_; 
v_res_432_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(v_j_430_, v_k_431_);
lean_dec_ref(v_k_431_);
return v_res_432_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__4(lean_object* v_j_433_, lean_object* v_k_434_){
_start:
{
lean_object* v___x_435_; lean_object* v___x_436_; 
v___x_435_ = l_Lean_Json_getObjValD(v_j_433_, v_k_434_);
v___x_436_ = l_Lean_Firefox_instFromJsonSampleUnits_fromJson(v___x_435_);
return v___x_436_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__4___boxed(lean_object* v_j_437_, lean_object* v_k_438_){
_start:
{
lean_object* v_res_439_; 
v_res_439_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__4(v_j_437_, v_k_438_);
lean_dec_ref(v_k_438_);
return v_res_439_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1_spec__1_spec__4(size_t v_sz_440_, size_t v_i_441_, lean_object* v_bs_442_){
_start:
{
uint8_t v___x_443_; 
v___x_443_ = lean_usize_dec_lt(v_i_441_, v_sz_440_);
if (v___x_443_ == 0)
{
lean_object* v___x_444_; 
v___x_444_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_444_, 0, v_bs_442_);
return v___x_444_;
}
else
{
lean_object* v_v_445_; lean_object* v___x_446_; 
v_v_445_ = lean_array_uget_borrowed(v_bs_442_, v_i_441_);
lean_inc(v_v_445_);
v___x_446_ = l_Lean_Firefox_instFromJsonCategory_fromJson(v_v_445_);
if (lean_obj_tag(v___x_446_) == 0)
{
lean_object* v_a_447_; lean_object* v___x_449_; uint8_t v_isShared_450_; uint8_t v_isSharedCheck_454_; 
lean_dec_ref(v_bs_442_);
v_a_447_ = lean_ctor_get(v___x_446_, 0);
v_isSharedCheck_454_ = !lean_is_exclusive(v___x_446_);
if (v_isSharedCheck_454_ == 0)
{
v___x_449_ = v___x_446_;
v_isShared_450_ = v_isSharedCheck_454_;
goto v_resetjp_448_;
}
else
{
lean_inc(v_a_447_);
lean_dec(v___x_446_);
v___x_449_ = lean_box(0);
v_isShared_450_ = v_isSharedCheck_454_;
goto v_resetjp_448_;
}
v_resetjp_448_:
{
lean_object* v___x_452_; 
if (v_isShared_450_ == 0)
{
v___x_452_ = v___x_449_;
goto v_reusejp_451_;
}
else
{
lean_object* v_reuseFailAlloc_453_; 
v_reuseFailAlloc_453_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_453_, 0, v_a_447_);
v___x_452_ = v_reuseFailAlloc_453_;
goto v_reusejp_451_;
}
v_reusejp_451_:
{
return v___x_452_;
}
}
}
else
{
lean_object* v_a_455_; lean_object* v___x_456_; lean_object* v_bs_x27_457_; size_t v___x_458_; size_t v___x_459_; lean_object* v___x_460_; 
v_a_455_ = lean_ctor_get(v___x_446_, 0);
lean_inc(v_a_455_);
lean_dec_ref_known(v___x_446_, 1);
v___x_456_ = lean_unsigned_to_nat(0u);
v_bs_x27_457_ = lean_array_uset(v_bs_442_, v_i_441_, v___x_456_);
v___x_458_ = ((size_t)1ULL);
v___x_459_ = lean_usize_add(v_i_441_, v___x_458_);
v___x_460_ = lean_array_uset(v_bs_x27_457_, v_i_441_, v_a_455_);
v_i_441_ = v___x_459_;
v_bs_442_ = v___x_460_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1_spec__1_spec__4___boxed(lean_object* v_sz_462_, lean_object* v_i_463_, lean_object* v_bs_464_){
_start:
{
size_t v_sz_boxed_465_; size_t v_i_boxed_466_; lean_object* v_res_467_; 
v_sz_boxed_465_ = lean_unbox_usize(v_sz_462_);
lean_dec(v_sz_462_);
v_i_boxed_466_ = lean_unbox_usize(v_i_463_);
lean_dec(v_i_463_);
v_res_467_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1_spec__1_spec__4(v_sz_boxed_465_, v_i_boxed_466_, v_bs_464_);
return v_res_467_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1_spec__1(lean_object* v_x_468_){
_start:
{
if (lean_obj_tag(v_x_468_) == 4)
{
lean_object* v_elems_469_; size_t v_sz_470_; size_t v___x_471_; lean_object* v___x_472_; 
v_elems_469_ = lean_ctor_get(v_x_468_, 0);
lean_inc_ref(v_elems_469_);
lean_dec_ref_known(v_x_468_, 1);
v_sz_470_ = lean_array_size(v_elems_469_);
v___x_471_ = ((size_t)0ULL);
v___x_472_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1_spec__1_spec__4(v_sz_470_, v___x_471_, v_elems_469_);
return v___x_472_;
}
else
{
lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; 
v___x_473_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_474_ = lean_unsigned_to_nat(80u);
v___x_475_ = l_Lean_Json_pretty(v_x_468_, v___x_474_);
v___x_476_ = lean_string_append(v___x_473_, v___x_475_);
lean_dec_ref(v___x_475_);
v___x_477_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_478_ = lean_string_append(v___x_476_, v___x_477_);
v___x_479_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_479_, 0, v___x_478_);
return v___x_479_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1(lean_object* v_j_480_, lean_object* v_k_481_){
_start:
{
lean_object* v___x_482_; lean_object* v___x_483_; 
v___x_482_ = l_Lean_Json_getObjValD(v_j_480_, v_k_481_);
v___x_483_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1_spec__1(v___x_482_);
return v___x_483_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1___boxed(lean_object* v_j_484_, lean_object* v_k_485_){
_start:
{
lean_object* v_res_486_; 
v_res_486_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1(v_j_484_, v_k_485_);
lean_dec_ref(v_k_485_);
return v_res_486_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3_spec__4_spec__7(size_t v_sz_487_, size_t v_i_488_, lean_object* v_bs_489_){
_start:
{
uint8_t v___x_490_; 
v___x_490_ = lean_usize_dec_lt(v_i_488_, v_sz_487_);
if (v___x_490_ == 0)
{
lean_object* v___x_491_; 
v___x_491_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_491_, 0, v_bs_489_);
return v___x_491_;
}
else
{
lean_object* v_v_492_; lean_object* v___x_493_; lean_object* v_bs_x27_494_; size_t v___x_495_; size_t v___x_496_; lean_object* v___x_497_; 
v_v_492_ = lean_array_uget(v_bs_489_, v_i_488_);
v___x_493_ = lean_unsigned_to_nat(0u);
v_bs_x27_494_ = lean_array_uset(v_bs_489_, v_i_488_, v___x_493_);
v___x_495_ = ((size_t)1ULL);
v___x_496_ = lean_usize_add(v_i_488_, v___x_495_);
v___x_497_ = lean_array_uset(v_bs_x27_494_, v_i_488_, v_v_492_);
v_i_488_ = v___x_496_;
v_bs_489_ = v___x_497_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3_spec__4_spec__7___boxed(lean_object* v_sz_499_, lean_object* v_i_500_, lean_object* v_bs_501_){
_start:
{
size_t v_sz_boxed_502_; size_t v_i_boxed_503_; lean_object* v_res_504_; 
v_sz_boxed_502_ = lean_unbox_usize(v_sz_499_);
lean_dec(v_sz_499_);
v_i_boxed_503_ = lean_unbox_usize(v_i_500_);
lean_dec(v_i_500_);
v_res_504_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3_spec__4_spec__7(v_sz_boxed_502_, v_i_boxed_503_, v_bs_501_);
return v_res_504_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3_spec__4(lean_object* v_x_505_){
_start:
{
if (lean_obj_tag(v_x_505_) == 4)
{
lean_object* v_elems_506_; size_t v_sz_507_; size_t v___x_508_; lean_object* v___x_509_; 
v_elems_506_ = lean_ctor_get(v_x_505_, 0);
lean_inc_ref(v_elems_506_);
lean_dec_ref_known(v_x_505_, 1);
v_sz_507_ = lean_array_size(v_elems_506_);
v___x_508_ = ((size_t)0ULL);
v___x_509_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3_spec__4_spec__7(v_sz_507_, v___x_508_, v_elems_506_);
return v___x_509_;
}
else
{
lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; 
v___x_510_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_511_ = lean_unsigned_to_nat(80u);
v___x_512_ = l_Lean_Json_pretty(v_x_505_, v___x_511_);
v___x_513_ = lean_string_append(v___x_510_, v___x_512_);
lean_dec_ref(v___x_512_);
v___x_514_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_515_ = lean_string_append(v___x_513_, v___x_514_);
v___x_516_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_516_, 0, v___x_515_);
return v___x_516_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(lean_object* v_j_517_, lean_object* v_k_518_){
_start:
{
lean_object* v___x_519_; lean_object* v___x_520_; 
v___x_519_ = l_Lean_Json_getObjValD(v_j_517_, v_k_518_);
v___x_520_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3_spec__4(v___x_519_);
return v___x_520_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3___boxed(lean_object* v_j_521_, lean_object* v_k_522_){
_start:
{
lean_object* v_res_523_; 
v_res_523_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(v_j_521_, v_k_522_);
lean_dec_ref(v_k_522_);
return v_res_523_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__3(void){
_start:
{
uint8_t v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; 
v___x_530_ = 1;
v___x_531_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__2));
v___x_532_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_531_, v___x_530_);
return v___x_532_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4(void){
_start:
{
lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; 
v___x_533_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_534_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__3, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__3);
v___x_535_ = lean_string_append(v___x_534_, v___x_533_);
return v___x_535_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__6(void){
_start:
{
uint8_t v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; 
v___x_538_ = 1;
v___x_539_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__5));
v___x_540_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_539_, v___x_538_);
return v___x_540_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__7(void){
_start:
{
lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; 
v___x_541_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__6, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__6);
v___x_542_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4);
v___x_543_ = lean_string_append(v___x_542_, v___x_541_);
return v___x_543_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__8(void){
_start:
{
lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; 
v___x_544_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_545_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__7, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__7);
v___x_546_ = lean_string_append(v___x_545_, v___x_544_);
return v___x_546_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__11(void){
_start:
{
uint8_t v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; 
v___x_550_ = 1;
v___x_551_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__10));
v___x_552_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_551_, v___x_550_);
return v___x_552_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__12(void){
_start:
{
lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; 
v___x_553_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__11, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__11_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__11);
v___x_554_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4);
v___x_555_ = lean_string_append(v___x_554_, v___x_553_);
return v___x_555_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__13(void){
_start:
{
lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; 
v___x_556_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_557_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__12, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__12_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__12);
v___x_558_ = lean_string_append(v___x_557_, v___x_556_);
return v___x_558_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__16(void){
_start:
{
uint8_t v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; 
v___x_562_ = 1;
v___x_563_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__15));
v___x_564_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_563_, v___x_562_);
return v___x_564_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__17(void){
_start:
{
lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; 
v___x_565_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__16, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__16_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__16);
v___x_566_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4);
v___x_567_ = lean_string_append(v___x_566_, v___x_565_);
return v___x_567_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__18(void){
_start:
{
lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; 
v___x_568_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_569_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__17, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__17_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__17);
v___x_570_ = lean_string_append(v___x_569_, v___x_568_);
return v___x_570_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__21(void){
_start:
{
uint8_t v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; 
v___x_574_ = 1;
v___x_575_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__20));
v___x_576_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_575_, v___x_574_);
return v___x_576_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__22(void){
_start:
{
lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; 
v___x_577_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__21, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__21_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__21);
v___x_578_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4);
v___x_579_ = lean_string_append(v___x_578_, v___x_577_);
return v___x_579_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__23(void){
_start:
{
lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; 
v___x_580_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_581_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__22, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__22_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__22);
v___x_582_ = lean_string_append(v___x_581_, v___x_580_);
return v___x_582_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__26(void){
_start:
{
uint8_t v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; 
v___x_586_ = 1;
v___x_587_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__25));
v___x_588_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_587_, v___x_586_);
return v___x_588_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__27(void){
_start:
{
lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; 
v___x_589_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__26, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__26_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__26);
v___x_590_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4);
v___x_591_ = lean_string_append(v___x_590_, v___x_589_);
return v___x_591_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__28(void){
_start:
{
lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; 
v___x_592_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_593_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__27, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__27_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__27);
v___x_594_ = lean_string_append(v___x_593_, v___x_592_);
return v___x_594_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__31(void){
_start:
{
uint8_t v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; 
v___x_598_ = 1;
v___x_599_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__30));
v___x_600_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_599_, v___x_598_);
return v___x_600_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__32(void){
_start:
{
lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; 
v___x_601_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__31, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__31_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__31);
v___x_602_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4);
v___x_603_ = lean_string_append(v___x_602_, v___x_601_);
return v___x_603_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__33(void){
_start:
{
lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; 
v___x_604_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_605_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__32, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__32_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__32);
v___x_606_ = lean_string_append(v___x_605_, v___x_604_);
return v___x_606_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__36(void){
_start:
{
uint8_t v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; 
v___x_610_ = 1;
v___x_611_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__35));
v___x_612_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_611_, v___x_610_);
return v___x_612_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__37(void){
_start:
{
lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; 
v___x_613_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__36, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__36_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__36);
v___x_614_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4);
v___x_615_ = lean_string_append(v___x_614_, v___x_613_);
return v___x_615_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__38(void){
_start:
{
lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; 
v___x_616_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_617_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__37, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__37_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__37);
v___x_618_ = lean_string_append(v___x_617_, v___x_616_);
return v___x_618_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__41(void){
_start:
{
uint8_t v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; 
v___x_622_ = 1;
v___x_623_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__40));
v___x_624_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_623_, v___x_622_);
return v___x_624_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__42(void){
_start:
{
lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; 
v___x_625_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__41, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__41_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__41);
v___x_626_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4);
v___x_627_ = lean_string_append(v___x_626_, v___x_625_);
return v___x_627_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__43(void){
_start:
{
lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; 
v___x_628_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_629_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__42, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__42_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__42);
v___x_630_ = lean_string_append(v___x_629_, v___x_628_);
return v___x_630_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson(lean_object* v_json_631_){
_start:
{
lean_object* v___x_632_; lean_object* v___x_633_; 
v___x_632_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__0));
lean_inc(v_json_631_);
v___x_633_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__0(v_json_631_, v___x_632_);
if (lean_obj_tag(v___x_633_) == 0)
{
lean_object* v_a_634_; lean_object* v___x_636_; uint8_t v_isShared_637_; uint8_t v_isSharedCheck_643_; 
lean_dec(v_json_631_);
v_a_634_ = lean_ctor_get(v___x_633_, 0);
v_isSharedCheck_643_ = !lean_is_exclusive(v___x_633_);
if (v_isSharedCheck_643_ == 0)
{
v___x_636_ = v___x_633_;
v_isShared_637_ = v_isSharedCheck_643_;
goto v_resetjp_635_;
}
else
{
lean_inc(v_a_634_);
lean_dec(v___x_633_);
v___x_636_ = lean_box(0);
v_isShared_637_ = v_isSharedCheck_643_;
goto v_resetjp_635_;
}
v_resetjp_635_:
{
lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_641_; 
v___x_638_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__8, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__8_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__8);
v___x_639_ = lean_string_append(v___x_638_, v_a_634_);
lean_dec(v_a_634_);
if (v_isShared_637_ == 0)
{
lean_ctor_set(v___x_636_, 0, v___x_639_);
v___x_641_ = v___x_636_;
goto v_reusejp_640_;
}
else
{
lean_object* v_reuseFailAlloc_642_; 
v_reuseFailAlloc_642_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_642_, 0, v___x_639_);
v___x_641_ = v_reuseFailAlloc_642_;
goto v_reusejp_640_;
}
v_reusejp_640_:
{
return v___x_641_;
}
}
}
else
{
lean_object* v_a_644_; lean_object* v___x_645_; lean_object* v___x_646_; 
v_a_644_ = lean_ctor_get(v___x_633_, 0);
lean_inc(v_a_644_);
lean_dec_ref_known(v___x_633_, 1);
v___x_645_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__9));
lean_inc(v_json_631_);
v___x_646_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__0(v_json_631_, v___x_645_);
if (lean_obj_tag(v___x_646_) == 0)
{
lean_object* v_a_647_; lean_object* v___x_649_; uint8_t v_isShared_650_; uint8_t v_isSharedCheck_656_; 
lean_dec(v_a_644_);
lean_dec(v_json_631_);
v_a_647_ = lean_ctor_get(v___x_646_, 0);
v_isSharedCheck_656_ = !lean_is_exclusive(v___x_646_);
if (v_isSharedCheck_656_ == 0)
{
v___x_649_ = v___x_646_;
v_isShared_650_ = v_isSharedCheck_656_;
goto v_resetjp_648_;
}
else
{
lean_inc(v_a_647_);
lean_dec(v___x_646_);
v___x_649_ = lean_box(0);
v_isShared_650_ = v_isSharedCheck_656_;
goto v_resetjp_648_;
}
v_resetjp_648_:
{
lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_654_; 
v___x_651_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__13, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__13_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__13);
v___x_652_ = lean_string_append(v___x_651_, v_a_647_);
lean_dec(v_a_647_);
if (v_isShared_650_ == 0)
{
lean_ctor_set(v___x_649_, 0, v___x_652_);
v___x_654_ = v___x_649_;
goto v_reusejp_653_;
}
else
{
lean_object* v_reuseFailAlloc_655_; 
v_reuseFailAlloc_655_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_655_, 0, v___x_652_);
v___x_654_ = v_reuseFailAlloc_655_;
goto v_reusejp_653_;
}
v_reusejp_653_:
{
return v___x_654_;
}
}
}
else
{
lean_object* v_a_657_; lean_object* v___x_658_; lean_object* v___x_659_; 
v_a_657_ = lean_ctor_get(v___x_646_, 0);
lean_inc(v_a_657_);
lean_dec_ref_known(v___x_646_, 1);
v___x_658_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__14));
lean_inc(v_json_631_);
v___x_659_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1(v_json_631_, v___x_658_);
if (lean_obj_tag(v___x_659_) == 0)
{
lean_object* v_a_660_; lean_object* v___x_662_; uint8_t v_isShared_663_; uint8_t v_isSharedCheck_669_; 
lean_dec(v_a_657_);
lean_dec(v_a_644_);
lean_dec(v_json_631_);
v_a_660_ = lean_ctor_get(v___x_659_, 0);
v_isSharedCheck_669_ = !lean_is_exclusive(v___x_659_);
if (v_isSharedCheck_669_ == 0)
{
v___x_662_ = v___x_659_;
v_isShared_663_ = v_isSharedCheck_669_;
goto v_resetjp_661_;
}
else
{
lean_inc(v_a_660_);
lean_dec(v___x_659_);
v___x_662_ = lean_box(0);
v_isShared_663_ = v_isSharedCheck_669_;
goto v_resetjp_661_;
}
v_resetjp_661_:
{
lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_667_; 
v___x_664_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__18, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__18_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__18);
v___x_665_ = lean_string_append(v___x_664_, v_a_660_);
lean_dec(v_a_660_);
if (v_isShared_663_ == 0)
{
lean_ctor_set(v___x_662_, 0, v___x_665_);
v___x_667_ = v___x_662_;
goto v_reusejp_666_;
}
else
{
lean_object* v_reuseFailAlloc_668_; 
v_reuseFailAlloc_668_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_668_, 0, v___x_665_);
v___x_667_ = v_reuseFailAlloc_668_;
goto v_reusejp_666_;
}
v_reusejp_666_:
{
return v___x_667_;
}
}
}
else
{
lean_object* v_a_670_; lean_object* v___x_671_; lean_object* v___x_672_; 
v_a_670_ = lean_ctor_get(v___x_659_, 0);
lean_inc(v_a_670_);
lean_dec_ref_known(v___x_659_, 1);
v___x_671_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__19));
lean_inc(v_json_631_);
v___x_672_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(v_json_631_, v___x_671_);
if (lean_obj_tag(v___x_672_) == 0)
{
lean_object* v_a_673_; lean_object* v___x_675_; uint8_t v_isShared_676_; uint8_t v_isSharedCheck_682_; 
lean_dec(v_a_670_);
lean_dec(v_a_657_);
lean_dec(v_a_644_);
lean_dec(v_json_631_);
v_a_673_ = lean_ctor_get(v___x_672_, 0);
v_isSharedCheck_682_ = !lean_is_exclusive(v___x_672_);
if (v_isSharedCheck_682_ == 0)
{
v___x_675_ = v___x_672_;
v_isShared_676_ = v_isSharedCheck_682_;
goto v_resetjp_674_;
}
else
{
lean_inc(v_a_673_);
lean_dec(v___x_672_);
v___x_675_ = lean_box(0);
v_isShared_676_ = v_isSharedCheck_682_;
goto v_resetjp_674_;
}
v_resetjp_674_:
{
lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_680_; 
v___x_677_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__23, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__23_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__23);
v___x_678_ = lean_string_append(v___x_677_, v_a_673_);
lean_dec(v_a_673_);
if (v_isShared_676_ == 0)
{
lean_ctor_set(v___x_675_, 0, v___x_678_);
v___x_680_ = v___x_675_;
goto v_reusejp_679_;
}
else
{
lean_object* v_reuseFailAlloc_681_; 
v_reuseFailAlloc_681_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_681_, 0, v___x_678_);
v___x_680_ = v_reuseFailAlloc_681_;
goto v_reusejp_679_;
}
v_reusejp_679_:
{
return v___x_680_;
}
}
}
else
{
lean_object* v_a_683_; lean_object* v___x_684_; lean_object* v___x_685_; 
v_a_683_ = lean_ctor_get(v___x_672_, 0);
lean_inc(v_a_683_);
lean_dec_ref_known(v___x_672_, 1);
v___x_684_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__24));
lean_inc(v_json_631_);
v___x_685_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(v_json_631_, v___x_684_);
if (lean_obj_tag(v___x_685_) == 0)
{
lean_object* v_a_686_; lean_object* v___x_688_; uint8_t v_isShared_689_; uint8_t v_isSharedCheck_695_; 
lean_dec(v_a_683_);
lean_dec(v_a_670_);
lean_dec(v_a_657_);
lean_dec(v_a_644_);
lean_dec(v_json_631_);
v_a_686_ = lean_ctor_get(v___x_685_, 0);
v_isSharedCheck_695_ = !lean_is_exclusive(v___x_685_);
if (v_isSharedCheck_695_ == 0)
{
v___x_688_ = v___x_685_;
v_isShared_689_ = v_isSharedCheck_695_;
goto v_resetjp_687_;
}
else
{
lean_inc(v_a_686_);
lean_dec(v___x_685_);
v___x_688_ = lean_box(0);
v_isShared_689_ = v_isSharedCheck_695_;
goto v_resetjp_687_;
}
v_resetjp_687_:
{
lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_693_; 
v___x_690_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__28, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__28_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__28);
v___x_691_ = lean_string_append(v___x_690_, v_a_686_);
lean_dec(v_a_686_);
if (v_isShared_689_ == 0)
{
lean_ctor_set(v___x_688_, 0, v___x_691_);
v___x_693_ = v___x_688_;
goto v_reusejp_692_;
}
else
{
lean_object* v_reuseFailAlloc_694_; 
v_reuseFailAlloc_694_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_694_, 0, v___x_691_);
v___x_693_ = v_reuseFailAlloc_694_;
goto v_reusejp_692_;
}
v_reusejp_692_:
{
return v___x_693_;
}
}
}
else
{
lean_object* v_a_696_; lean_object* v___x_697_; lean_object* v___x_698_; 
v_a_696_ = lean_ctor_get(v___x_685_, 0);
lean_inc(v_a_696_);
lean_dec_ref_known(v___x_685_, 1);
v___x_697_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__29));
lean_inc(v_json_631_);
v___x_698_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(v_json_631_, v___x_697_);
if (lean_obj_tag(v___x_698_) == 0)
{
lean_object* v_a_699_; lean_object* v___x_701_; uint8_t v_isShared_702_; uint8_t v_isSharedCheck_708_; 
lean_dec(v_a_696_);
lean_dec(v_a_683_);
lean_dec(v_a_670_);
lean_dec(v_a_657_);
lean_dec(v_a_644_);
lean_dec(v_json_631_);
v_a_699_ = lean_ctor_get(v___x_698_, 0);
v_isSharedCheck_708_ = !lean_is_exclusive(v___x_698_);
if (v_isSharedCheck_708_ == 0)
{
v___x_701_ = v___x_698_;
v_isShared_702_ = v_isSharedCheck_708_;
goto v_resetjp_700_;
}
else
{
lean_inc(v_a_699_);
lean_dec(v___x_698_);
v___x_701_ = lean_box(0);
v_isShared_702_ = v_isSharedCheck_708_;
goto v_resetjp_700_;
}
v_resetjp_700_:
{
lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_706_; 
v___x_703_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__33, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__33_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__33);
v___x_704_ = lean_string_append(v___x_703_, v_a_699_);
lean_dec(v_a_699_);
if (v_isShared_702_ == 0)
{
lean_ctor_set(v___x_701_, 0, v___x_704_);
v___x_706_ = v___x_701_;
goto v_reusejp_705_;
}
else
{
lean_object* v_reuseFailAlloc_707_; 
v_reuseFailAlloc_707_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_707_, 0, v___x_704_);
v___x_706_ = v_reuseFailAlloc_707_;
goto v_reusejp_705_;
}
v_reusejp_705_:
{
return v___x_706_;
}
}
}
else
{
lean_object* v_a_709_; lean_object* v___x_710_; lean_object* v___x_711_; 
v_a_709_ = lean_ctor_get(v___x_698_, 0);
lean_inc(v_a_709_);
lean_dec_ref_known(v___x_698_, 1);
v___x_710_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__34));
lean_inc(v_json_631_);
v___x_711_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(v_json_631_, v___x_710_);
if (lean_obj_tag(v___x_711_) == 0)
{
lean_object* v_a_712_; lean_object* v___x_714_; uint8_t v_isShared_715_; uint8_t v_isSharedCheck_721_; 
lean_dec(v_a_709_);
lean_dec(v_a_696_);
lean_dec(v_a_683_);
lean_dec(v_a_670_);
lean_dec(v_a_657_);
lean_dec(v_a_644_);
lean_dec(v_json_631_);
v_a_712_ = lean_ctor_get(v___x_711_, 0);
v_isSharedCheck_721_ = !lean_is_exclusive(v___x_711_);
if (v_isSharedCheck_721_ == 0)
{
v___x_714_ = v___x_711_;
v_isShared_715_ = v_isSharedCheck_721_;
goto v_resetjp_713_;
}
else
{
lean_inc(v_a_712_);
lean_dec(v___x_711_);
v___x_714_ = lean_box(0);
v_isShared_715_ = v_isSharedCheck_721_;
goto v_resetjp_713_;
}
v_resetjp_713_:
{
lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_719_; 
v___x_716_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__38, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__38_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__38);
v___x_717_ = lean_string_append(v___x_716_, v_a_712_);
lean_dec(v_a_712_);
if (v_isShared_715_ == 0)
{
lean_ctor_set(v___x_714_, 0, v___x_717_);
v___x_719_ = v___x_714_;
goto v_reusejp_718_;
}
else
{
lean_object* v_reuseFailAlloc_720_; 
v_reuseFailAlloc_720_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_720_, 0, v___x_717_);
v___x_719_ = v_reuseFailAlloc_720_;
goto v_reusejp_718_;
}
v_reusejp_718_:
{
return v___x_719_;
}
}
}
else
{
lean_object* v_a_722_; lean_object* v___x_723_; lean_object* v___x_724_; 
v_a_722_ = lean_ctor_get(v___x_711_, 0);
lean_inc(v_a_722_);
lean_dec_ref_known(v___x_711_, 1);
v___x_723_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__39));
v___x_724_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__4(v_json_631_, v___x_723_);
if (lean_obj_tag(v___x_724_) == 0)
{
lean_object* v_a_725_; lean_object* v___x_727_; uint8_t v_isShared_728_; uint8_t v_isSharedCheck_734_; 
lean_dec(v_a_722_);
lean_dec(v_a_709_);
lean_dec(v_a_696_);
lean_dec(v_a_683_);
lean_dec(v_a_670_);
lean_dec(v_a_657_);
lean_dec(v_a_644_);
v_a_725_ = lean_ctor_get(v___x_724_, 0);
v_isSharedCheck_734_ = !lean_is_exclusive(v___x_724_);
if (v_isSharedCheck_734_ == 0)
{
v___x_727_ = v___x_724_;
v_isShared_728_ = v_isSharedCheck_734_;
goto v_resetjp_726_;
}
else
{
lean_inc(v_a_725_);
lean_dec(v___x_724_);
v___x_727_ = lean_box(0);
v_isShared_728_ = v_isSharedCheck_734_;
goto v_resetjp_726_;
}
v_resetjp_726_:
{
lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_732_; 
v___x_729_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__43, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__43_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__43);
v___x_730_ = lean_string_append(v___x_729_, v_a_725_);
lean_dec(v_a_725_);
if (v_isShared_728_ == 0)
{
lean_ctor_set(v___x_727_, 0, v___x_730_);
v___x_732_ = v___x_727_;
goto v_reusejp_731_;
}
else
{
lean_object* v_reuseFailAlloc_733_; 
v_reuseFailAlloc_733_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_733_, 0, v___x_730_);
v___x_732_ = v_reuseFailAlloc_733_;
goto v_reusejp_731_;
}
v_reusejp_731_:
{
return v___x_732_;
}
}
}
else
{
lean_object* v_a_735_; lean_object* v___x_737_; uint8_t v_isShared_738_; uint8_t v_isSharedCheck_745_; 
v_a_735_ = lean_ctor_get(v___x_724_, 0);
v_isSharedCheck_745_ = !lean_is_exclusive(v___x_724_);
if (v_isSharedCheck_745_ == 0)
{
v___x_737_ = v___x_724_;
v_isShared_738_ = v_isSharedCheck_745_;
goto v_resetjp_736_;
}
else
{
lean_inc(v_a_735_);
lean_dec(v___x_724_);
v___x_737_ = lean_box(0);
v_isShared_738_ = v_isSharedCheck_745_;
goto v_resetjp_736_;
}
v_resetjp_736_:
{
lean_object* v___x_739_; double v___x_740_; double v___x_741_; lean_object* v___x_743_; 
v___x_739_ = lean_alloc_ctor(0, 6, 16);
lean_ctor_set(v___x_739_, 0, v_a_670_);
lean_ctor_set(v___x_739_, 1, v_a_683_);
lean_ctor_set(v___x_739_, 2, v_a_696_);
lean_ctor_set(v___x_739_, 3, v_a_709_);
lean_ctor_set(v___x_739_, 4, v_a_722_);
lean_ctor_set(v___x_739_, 5, v_a_735_);
v___x_740_ = lean_unbox_float(v_a_644_);
lean_dec(v_a_644_);
lean_ctor_set_float(v___x_739_, sizeof(void*)*6, v___x_740_);
v___x_741_ = lean_unbox_float(v_a_657_);
lean_dec(v_a_657_);
lean_ctor_set_float(v___x_739_, sizeof(void*)*6 + 8, v___x_741_);
if (v_isShared_738_ == 0)
{
lean_ctor_set(v___x_737_, 0, v___x_739_);
v___x_743_ = v___x_737_;
goto v_reusejp_742_;
}
else
{
lean_object* v_reuseFailAlloc_744_; 
v_reuseFailAlloc_744_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_744_, 0, v___x_739_);
v___x_743_ = v_reuseFailAlloc_744_;
goto v_reusejp_742_;
}
v_reusejp_742_:
{
return v___x_743_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__0_spec__0(size_t v_sz_748_, size_t v_i_749_, lean_object* v_bs_750_){
_start:
{
uint8_t v___x_751_; 
v___x_751_ = lean_usize_dec_lt(v_i_749_, v_sz_748_);
if (v___x_751_ == 0)
{
return v_bs_750_;
}
else
{
lean_object* v_v_752_; lean_object* v___x_753_; lean_object* v_bs_x27_754_; lean_object* v___x_755_; size_t v___x_756_; size_t v___x_757_; lean_object* v___x_758_; 
v_v_752_ = lean_array_uget(v_bs_750_, v_i_749_);
v___x_753_ = lean_unsigned_to_nat(0u);
v_bs_x27_754_ = lean_array_uset(v_bs_750_, v_i_749_, v___x_753_);
v___x_755_ = l_Lean_Firefox_instToJsonCategory_toJson(v_v_752_);
v___x_756_ = ((size_t)1ULL);
v___x_757_ = lean_usize_add(v_i_749_, v___x_756_);
v___x_758_ = lean_array_uset(v_bs_x27_754_, v_i_749_, v___x_755_);
v_i_749_ = v___x_757_;
v_bs_750_ = v___x_758_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__0_spec__0___boxed(lean_object* v_sz_760_, lean_object* v_i_761_, lean_object* v_bs_762_){
_start:
{
size_t v_sz_boxed_763_; size_t v_i_boxed_764_; lean_object* v_res_765_; 
v_sz_boxed_763_ = lean_unbox_usize(v_sz_760_);
lean_dec(v_sz_760_);
v_i_boxed_764_ = lean_unbox_usize(v_i_761_);
lean_dec(v_i_761_);
v_res_765_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__0_spec__0(v_sz_boxed_763_, v_i_boxed_764_, v_bs_762_);
return v_res_765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__0(lean_object* v_a_766_){
_start:
{
size_t v_sz_767_; size_t v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; 
v_sz_767_ = lean_array_size(v_a_766_);
v___x_768_ = ((size_t)0ULL);
v___x_769_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__0_spec__0(v_sz_767_, v___x_768_, v_a_766_);
v___x_770_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_770_, 0, v___x_769_);
return v___x_770_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1_spec__2(size_t v_sz_771_, size_t v_i_772_, lean_object* v_bs_773_){
_start:
{
uint8_t v___x_774_; 
v___x_774_ = lean_usize_dec_lt(v_i_772_, v_sz_771_);
if (v___x_774_ == 0)
{
return v_bs_773_;
}
else
{
lean_object* v_v_775_; lean_object* v___x_776_; lean_object* v_bs_x27_777_; size_t v___x_778_; size_t v___x_779_; lean_object* v___x_780_; 
v_v_775_ = lean_array_uget(v_bs_773_, v_i_772_);
v___x_776_ = lean_unsigned_to_nat(0u);
v_bs_x27_777_ = lean_array_uset(v_bs_773_, v_i_772_, v___x_776_);
v___x_778_ = ((size_t)1ULL);
v___x_779_ = lean_usize_add(v_i_772_, v___x_778_);
v___x_780_ = lean_array_uset(v_bs_x27_777_, v_i_772_, v_v_775_);
v_i_772_ = v___x_779_;
v_bs_773_ = v___x_780_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1_spec__2___boxed(lean_object* v_sz_782_, lean_object* v_i_783_, lean_object* v_bs_784_){
_start:
{
size_t v_sz_boxed_785_; size_t v_i_boxed_786_; lean_object* v_res_787_; 
v_sz_boxed_785_ = lean_unbox_usize(v_sz_782_);
lean_dec(v_sz_782_);
v_i_boxed_786_ = lean_unbox_usize(v_i_783_);
lean_dec(v_i_783_);
v_res_787_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1_spec__2(v_sz_boxed_785_, v_i_boxed_786_, v_bs_784_);
return v_res_787_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1(lean_object* v_a_788_){
_start:
{
size_t v_sz_789_; size_t v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; 
v_sz_789_ = lean_array_size(v_a_788_);
v___x_790_ = ((size_t)0ULL);
v___x_791_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1_spec__2(v_sz_789_, v___x_790_, v_a_788_);
v___x_792_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_792_, 0, v___x_791_);
return v___x_792_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonProfileMeta_toJson(lean_object* v_x_793_){
_start:
{
double v_interval_794_; double v_startTime_795_; lean_object* v_categories_796_; lean_object* v_processType_797_; lean_object* v_product_798_; lean_object* v_preprocessedProfileVersion_799_; lean_object* v_markerSchema_800_; lean_object* v_sampleUnits_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; 
v_interval_794_ = lean_ctor_get_float(v_x_793_, sizeof(void*)*6);
v_startTime_795_ = lean_ctor_get_float(v_x_793_, sizeof(void*)*6 + 8);
v_categories_796_ = lean_ctor_get(v_x_793_, 0);
lean_inc_ref(v_categories_796_);
v_processType_797_ = lean_ctor_get(v_x_793_, 1);
lean_inc(v_processType_797_);
v_product_798_ = lean_ctor_get(v_x_793_, 2);
lean_inc_ref(v_product_798_);
v_preprocessedProfileVersion_799_ = lean_ctor_get(v_x_793_, 3);
lean_inc(v_preprocessedProfileVersion_799_);
v_markerSchema_800_ = lean_ctor_get(v_x_793_, 4);
lean_inc_ref(v_markerSchema_800_);
v_sampleUnits_801_ = lean_ctor_get(v_x_793_, 5);
lean_inc_ref(v_sampleUnits_801_);
lean_dec_ref(v_x_793_);
v___x_802_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__0));
v___x_803_ = l_Lean_Float_toJson(v_interval_794_);
v___x_804_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_804_, 0, v___x_802_);
lean_ctor_set(v___x_804_, 1, v___x_803_);
v___x_805_ = lean_box(0);
v___x_806_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_806_, 0, v___x_804_);
lean_ctor_set(v___x_806_, 1, v___x_805_);
v___x_807_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__9));
v___x_808_ = l_Lean_Float_toJson(v_startTime_795_);
v___x_809_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_809_, 0, v___x_807_);
lean_ctor_set(v___x_809_, 1, v___x_808_);
v___x_810_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_810_, 0, v___x_809_);
lean_ctor_set(v___x_810_, 1, v___x_805_);
v___x_811_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__14));
v___x_812_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__0(v_categories_796_);
v___x_813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_813_, 0, v___x_811_);
lean_ctor_set(v___x_813_, 1, v___x_812_);
v___x_814_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_814_, 0, v___x_813_);
lean_ctor_set(v___x_814_, 1, v___x_805_);
v___x_815_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__19));
v___x_816_ = l_Lean_JsonNumber_fromNat(v_processType_797_);
v___x_817_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_817_, 0, v___x_816_);
v___x_818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_818_, 0, v___x_815_);
lean_ctor_set(v___x_818_, 1, v___x_817_);
v___x_819_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_819_, 0, v___x_818_);
lean_ctor_set(v___x_819_, 1, v___x_805_);
v___x_820_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__24));
v___x_821_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_821_, 0, v_product_798_);
v___x_822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_822_, 0, v___x_820_);
lean_ctor_set(v___x_822_, 1, v___x_821_);
v___x_823_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_823_, 0, v___x_822_);
lean_ctor_set(v___x_823_, 1, v___x_805_);
v___x_824_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__29));
v___x_825_ = l_Lean_JsonNumber_fromNat(v_preprocessedProfileVersion_799_);
v___x_826_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_826_, 0, v___x_825_);
v___x_827_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_827_, 0, v___x_824_);
lean_ctor_set(v___x_827_, 1, v___x_826_);
v___x_828_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_828_, 0, v___x_827_);
lean_ctor_set(v___x_828_, 1, v___x_805_);
v___x_829_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__34));
v___x_830_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1(v_markerSchema_800_);
v___x_831_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_831_, 0, v___x_829_);
lean_ctor_set(v___x_831_, 1, v___x_830_);
v___x_832_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_832_, 0, v___x_831_);
lean_ctor_set(v___x_832_, 1, v___x_805_);
v___x_833_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__39));
v___x_834_ = l_Lean_Firefox_instToJsonSampleUnits_toJson(v_sampleUnits_801_);
lean_dec_ref(v_sampleUnits_801_);
v___x_835_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_835_, 0, v___x_833_);
lean_ctor_set(v___x_835_, 1, v___x_834_);
v___x_836_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_836_, 0, v___x_835_);
lean_ctor_set(v___x_836_, 1, v___x_805_);
v___x_837_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_837_, 0, v___x_836_);
lean_ctor_set(v___x_837_, 1, v___x_805_);
v___x_838_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_838_, 0, v___x_832_);
lean_ctor_set(v___x_838_, 1, v___x_837_);
v___x_839_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_839_, 0, v___x_828_);
lean_ctor_set(v___x_839_, 1, v___x_838_);
v___x_840_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_840_, 0, v___x_823_);
lean_ctor_set(v___x_840_, 1, v___x_839_);
v___x_841_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_841_, 0, v___x_819_);
lean_ctor_set(v___x_841_, 1, v___x_840_);
v___x_842_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_842_, 0, v___x_814_);
lean_ctor_set(v___x_842_, 1, v___x_841_);
v___x_843_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_843_, 0, v___x_810_);
lean_ctor_set(v___x_843_, 1, v___x_842_);
v___x_844_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_844_, 0, v___x_806_);
lean_ctor_set(v___x_844_, 1, v___x_843_);
v___x_845_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_846_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_844_, v___x_845_);
v___x_847_ = l_Lean_Json_mkObj(v___x_846_);
lean_dec(v___x_846_);
return v___x_847_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0_spec__0_spec__1(size_t v_sz_850_, size_t v_i_851_, lean_object* v_bs_852_){
_start:
{
uint8_t v___x_853_; 
v___x_853_ = lean_usize_dec_lt(v_i_851_, v_sz_850_);
if (v___x_853_ == 0)
{
lean_object* v___x_854_; 
v___x_854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_854_, 0, v_bs_852_);
return v___x_854_;
}
else
{
lean_object* v_v_855_; lean_object* v___x_856_; 
v_v_855_ = lean_array_uget_borrowed(v_bs_852_, v_i_851_);
lean_inc(v_v_855_);
v___x_856_ = l_Lean_Json_getNat_x3f(v_v_855_);
if (lean_obj_tag(v___x_856_) == 0)
{
lean_object* v_a_857_; lean_object* v___x_859_; uint8_t v_isShared_860_; uint8_t v_isSharedCheck_864_; 
lean_dec_ref(v_bs_852_);
v_a_857_ = lean_ctor_get(v___x_856_, 0);
v_isSharedCheck_864_ = !lean_is_exclusive(v___x_856_);
if (v_isSharedCheck_864_ == 0)
{
v___x_859_ = v___x_856_;
v_isShared_860_ = v_isSharedCheck_864_;
goto v_resetjp_858_;
}
else
{
lean_inc(v_a_857_);
lean_dec(v___x_856_);
v___x_859_ = lean_box(0);
v_isShared_860_ = v_isSharedCheck_864_;
goto v_resetjp_858_;
}
v_resetjp_858_:
{
lean_object* v___x_862_; 
if (v_isShared_860_ == 0)
{
v___x_862_ = v___x_859_;
goto v_reusejp_861_;
}
else
{
lean_object* v_reuseFailAlloc_863_; 
v_reuseFailAlloc_863_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_863_, 0, v_a_857_);
v___x_862_ = v_reuseFailAlloc_863_;
goto v_reusejp_861_;
}
v_reusejp_861_:
{
return v___x_862_;
}
}
}
else
{
lean_object* v_a_865_; lean_object* v___x_866_; lean_object* v_bs_x27_867_; size_t v___x_868_; size_t v___x_869_; lean_object* v___x_870_; 
v_a_865_ = lean_ctor_get(v___x_856_, 0);
lean_inc(v_a_865_);
lean_dec_ref_known(v___x_856_, 1);
v___x_866_ = lean_unsigned_to_nat(0u);
v_bs_x27_867_ = lean_array_uset(v_bs_852_, v_i_851_, v___x_866_);
v___x_868_ = ((size_t)1ULL);
v___x_869_ = lean_usize_add(v_i_851_, v___x_868_);
v___x_870_ = lean_array_uset(v_bs_x27_867_, v_i_851_, v_a_865_);
v_i_851_ = v___x_869_;
v_bs_852_ = v___x_870_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0_spec__0_spec__1___boxed(lean_object* v_sz_872_, lean_object* v_i_873_, lean_object* v_bs_874_){
_start:
{
size_t v_sz_boxed_875_; size_t v_i_boxed_876_; lean_object* v_res_877_; 
v_sz_boxed_875_ = lean_unbox_usize(v_sz_872_);
lean_dec(v_sz_872_);
v_i_boxed_876_ = lean_unbox_usize(v_i_873_);
lean_dec(v_i_873_);
v_res_877_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0_spec__0_spec__1(v_sz_boxed_875_, v_i_boxed_876_, v_bs_874_);
return v_res_877_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0_spec__0(lean_object* v_x_878_){
_start:
{
if (lean_obj_tag(v_x_878_) == 4)
{
lean_object* v_elems_879_; size_t v_sz_880_; size_t v___x_881_; lean_object* v___x_882_; 
v_elems_879_ = lean_ctor_get(v_x_878_, 0);
lean_inc_ref(v_elems_879_);
lean_dec_ref_known(v_x_878_, 1);
v_sz_880_ = lean_array_size(v_elems_879_);
v___x_881_ = ((size_t)0ULL);
v___x_882_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0_spec__0_spec__1(v_sz_880_, v___x_881_, v_elems_879_);
return v___x_882_;
}
else
{
lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; 
v___x_883_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_884_ = lean_unsigned_to_nat(80u);
v___x_885_ = l_Lean_Json_pretty(v_x_878_, v___x_884_);
v___x_886_ = lean_string_append(v___x_883_, v___x_885_);
lean_dec_ref(v___x_885_);
v___x_887_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_888_ = lean_string_append(v___x_886_, v___x_887_);
v___x_889_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_889_, 0, v___x_888_);
return v___x_889_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(lean_object* v_j_890_, lean_object* v_k_891_){
_start:
{
lean_object* v___x_892_; lean_object* v___x_893_; 
v___x_892_ = l_Lean_Json_getObjValD(v_j_890_, v_k_891_);
v___x_893_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0_spec__0(v___x_892_);
return v___x_893_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0___boxed(lean_object* v_j_894_, lean_object* v_k_895_){
_start:
{
lean_object* v_res_896_; 
v_res_896_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(v_j_894_, v_k_895_);
lean_dec_ref(v_k_895_);
return v_res_896_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__4(lean_object* v_x_899_){
_start:
{
lean_object* v_j_901_; 
if (lean_obj_tag(v_x_899_) == 0)
{
lean_object* v___x_920_; 
v___x_920_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__4___closed__0));
return v___x_920_;
}
else
{
v_j_901_ = v_x_899_;
goto v___jp_900_;
}
v___jp_900_:
{
lean_object* v___x_902_; 
v___x_902_ = l_Lean_Json_getNat_x3f(v_j_901_);
if (lean_obj_tag(v___x_902_) == 0)
{
lean_object* v_a_903_; lean_object* v___x_905_; uint8_t v_isShared_906_; uint8_t v_isSharedCheck_910_; 
v_a_903_ = lean_ctor_get(v___x_902_, 0);
v_isSharedCheck_910_ = !lean_is_exclusive(v___x_902_);
if (v_isSharedCheck_910_ == 0)
{
v___x_905_ = v___x_902_;
v_isShared_906_ = v_isSharedCheck_910_;
goto v_resetjp_904_;
}
else
{
lean_inc(v_a_903_);
lean_dec(v___x_902_);
v___x_905_ = lean_box(0);
v_isShared_906_ = v_isSharedCheck_910_;
goto v_resetjp_904_;
}
v_resetjp_904_:
{
lean_object* v___x_908_; 
if (v_isShared_906_ == 0)
{
v___x_908_ = v___x_905_;
goto v_reusejp_907_;
}
else
{
lean_object* v_reuseFailAlloc_909_; 
v_reuseFailAlloc_909_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_909_, 0, v_a_903_);
v___x_908_ = v_reuseFailAlloc_909_;
goto v_reusejp_907_;
}
v_reusejp_907_:
{
return v___x_908_;
}
}
}
else
{
lean_object* v_a_911_; lean_object* v___x_913_; uint8_t v_isShared_914_; uint8_t v_isSharedCheck_919_; 
v_a_911_ = lean_ctor_get(v___x_902_, 0);
v_isSharedCheck_919_ = !lean_is_exclusive(v___x_902_);
if (v_isSharedCheck_919_ == 0)
{
v___x_913_ = v___x_902_;
v_isShared_914_ = v_isSharedCheck_919_;
goto v_resetjp_912_;
}
else
{
lean_inc(v_a_911_);
lean_dec(v___x_902_);
v___x_913_ = lean_box(0);
v_isShared_914_ = v_isSharedCheck_919_;
goto v_resetjp_912_;
}
v_resetjp_912_:
{
lean_object* v___x_915_; lean_object* v___x_917_; 
v___x_915_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_915_, 0, v_a_911_);
if (v_isShared_914_ == 0)
{
lean_ctor_set(v___x_913_, 0, v___x_915_);
v___x_917_ = v___x_913_;
goto v_reusejp_916_;
}
else
{
lean_object* v_reuseFailAlloc_918_; 
v_reuseFailAlloc_918_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_918_, 0, v___x_915_);
v___x_917_ = v_reuseFailAlloc_918_;
goto v_reusejp_916_;
}
v_reusejp_916_:
{
return v___x_917_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__5(size_t v_sz_921_, size_t v_i_922_, lean_object* v_bs_923_){
_start:
{
uint8_t v___x_924_; 
v___x_924_ = lean_usize_dec_lt(v_i_922_, v_sz_921_);
if (v___x_924_ == 0)
{
lean_object* v___x_925_; 
v___x_925_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_925_, 0, v_bs_923_);
return v___x_925_;
}
else
{
lean_object* v_v_926_; lean_object* v___x_927_; 
v_v_926_ = lean_array_uget_borrowed(v_bs_923_, v_i_922_);
lean_inc(v_v_926_);
v___x_927_ = l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__4(v_v_926_);
if (lean_obj_tag(v___x_927_) == 0)
{
lean_object* v_a_928_; lean_object* v___x_930_; uint8_t v_isShared_931_; uint8_t v_isSharedCheck_935_; 
lean_dec_ref(v_bs_923_);
v_a_928_ = lean_ctor_get(v___x_927_, 0);
v_isSharedCheck_935_ = !lean_is_exclusive(v___x_927_);
if (v_isSharedCheck_935_ == 0)
{
v___x_930_ = v___x_927_;
v_isShared_931_ = v_isSharedCheck_935_;
goto v_resetjp_929_;
}
else
{
lean_inc(v_a_928_);
lean_dec(v___x_927_);
v___x_930_ = lean_box(0);
v_isShared_931_ = v_isSharedCheck_935_;
goto v_resetjp_929_;
}
v_resetjp_929_:
{
lean_object* v___x_933_; 
if (v_isShared_931_ == 0)
{
v___x_933_ = v___x_930_;
goto v_reusejp_932_;
}
else
{
lean_object* v_reuseFailAlloc_934_; 
v_reuseFailAlloc_934_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_934_, 0, v_a_928_);
v___x_933_ = v_reuseFailAlloc_934_;
goto v_reusejp_932_;
}
v_reusejp_932_:
{
return v___x_933_;
}
}
}
else
{
lean_object* v_a_936_; lean_object* v___x_937_; lean_object* v_bs_x27_938_; size_t v___x_939_; size_t v___x_940_; lean_object* v___x_941_; 
v_a_936_ = lean_ctor_get(v___x_927_, 0);
lean_inc(v_a_936_);
lean_dec_ref_known(v___x_927_, 1);
v___x_937_ = lean_unsigned_to_nat(0u);
v_bs_x27_938_ = lean_array_uset(v_bs_923_, v_i_922_, v___x_937_);
v___x_939_ = ((size_t)1ULL);
v___x_940_ = lean_usize_add(v_i_922_, v___x_939_);
v___x_941_ = lean_array_uset(v_bs_x27_938_, v_i_922_, v_a_936_);
v_i_922_ = v___x_940_;
v_bs_923_ = v___x_941_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__5___boxed(lean_object* v_sz_943_, lean_object* v_i_944_, lean_object* v_bs_945_){
_start:
{
size_t v_sz_boxed_946_; size_t v_i_boxed_947_; lean_object* v_res_948_; 
v_sz_boxed_946_ = lean_unbox_usize(v_sz_943_);
lean_dec(v_sz_943_);
v_i_boxed_947_ = lean_unbox_usize(v_i_944_);
lean_dec(v_i_944_);
v_res_948_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__5(v_sz_boxed_946_, v_i_boxed_947_, v_bs_945_);
return v_res_948_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2(lean_object* v_x_949_){
_start:
{
if (lean_obj_tag(v_x_949_) == 4)
{
lean_object* v_elems_950_; size_t v_sz_951_; size_t v___x_952_; lean_object* v___x_953_; 
v_elems_950_ = lean_ctor_get(v_x_949_, 0);
lean_inc_ref(v_elems_950_);
lean_dec_ref_known(v_x_949_, 1);
v_sz_951_ = lean_array_size(v_elems_950_);
v___x_952_ = ((size_t)0ULL);
v___x_953_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__5(v_sz_951_, v___x_952_, v_elems_950_);
return v___x_953_;
}
else
{
lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___x_960_; 
v___x_954_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_955_ = lean_unsigned_to_nat(80u);
v___x_956_ = l_Lean_Json_pretty(v_x_949_, v___x_955_);
v___x_957_ = lean_string_append(v___x_954_, v___x_956_);
lean_dec_ref(v___x_956_);
v___x_958_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_959_ = lean_string_append(v___x_957_, v___x_958_);
v___x_960_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_960_, 0, v___x_959_);
return v___x_960_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(lean_object* v_j_961_, lean_object* v_k_962_){
_start:
{
lean_object* v___x_963_; lean_object* v___x_964_; 
v___x_963_ = l_Lean_Json_getObjValD(v_j_961_, v_k_962_);
v___x_964_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2(v___x_963_);
return v___x_964_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1___boxed(lean_object* v_j_965_, lean_object* v_k_966_){
_start:
{
lean_object* v_res_967_; 
v_res_967_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(v_j_965_, v_k_966_);
lean_dec_ref(v_k_966_);
return v_res_967_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__3(void){
_start:
{
uint8_t v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; 
v___x_974_ = 1;
v___x_975_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__2));
v___x_976_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_975_, v___x_974_);
return v___x_976_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4(void){
_start:
{
lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; 
v___x_977_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_978_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__3);
v___x_979_ = lean_string_append(v___x_978_, v___x_977_);
return v___x_979_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__6(void){
_start:
{
uint8_t v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; 
v___x_982_ = 1;
v___x_983_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__5));
v___x_984_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_983_, v___x_982_);
return v___x_984_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__7(void){
_start:
{
lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; 
v___x_985_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__6, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__6);
v___x_986_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4);
v___x_987_ = lean_string_append(v___x_986_, v___x_985_);
return v___x_987_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__8(void){
_start:
{
lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; 
v___x_988_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_989_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__7, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__7);
v___x_990_ = lean_string_append(v___x_989_, v___x_988_);
return v___x_990_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__11(void){
_start:
{
uint8_t v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; 
v___x_994_ = 1;
v___x_995_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__10));
v___x_996_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_995_, v___x_994_);
return v___x_996_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__12(void){
_start:
{
lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; 
v___x_997_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__11, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__11_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__11);
v___x_998_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4);
v___x_999_ = lean_string_append(v___x_998_, v___x_997_);
return v___x_999_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__13(void){
_start:
{
lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; 
v___x_1000_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1001_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__12, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__12_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__12);
v___x_1002_ = lean_string_append(v___x_1001_, v___x_1000_);
return v___x_1002_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__16(void){
_start:
{
uint8_t v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; 
v___x_1006_ = 1;
v___x_1007_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__15));
v___x_1008_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1007_, v___x_1006_);
return v___x_1008_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__17(void){
_start:
{
lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; 
v___x_1009_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__16, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__16_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__16);
v___x_1010_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4);
v___x_1011_ = lean_string_append(v___x_1010_, v___x_1009_);
return v___x_1011_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__18(void){
_start:
{
lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; 
v___x_1012_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1013_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__17, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__17_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__17);
v___x_1014_ = lean_string_append(v___x_1013_, v___x_1012_);
return v___x_1014_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__21(void){
_start:
{
uint8_t v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; 
v___x_1018_ = 1;
v___x_1019_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__20));
v___x_1020_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1019_, v___x_1018_);
return v___x_1020_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__22(void){
_start:
{
lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; 
v___x_1021_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__21, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__21_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__21);
v___x_1022_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4);
v___x_1023_ = lean_string_append(v___x_1022_, v___x_1021_);
return v___x_1023_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__23(void){
_start:
{
lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; 
v___x_1024_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1025_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__22, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__22_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__22);
v___x_1026_ = lean_string_append(v___x_1025_, v___x_1024_);
return v___x_1026_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26(void){
_start:
{
uint8_t v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; 
v___x_1030_ = 1;
v___x_1031_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__25));
v___x_1032_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1031_, v___x_1030_);
return v___x_1032_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__27(void){
_start:
{
lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; 
v___x_1033_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26);
v___x_1034_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4);
v___x_1035_ = lean_string_append(v___x_1034_, v___x_1033_);
return v___x_1035_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__28(void){
_start:
{
lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; 
v___x_1036_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1037_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__27, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__27_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__27);
v___x_1038_ = lean_string_append(v___x_1037_, v___x_1036_);
return v___x_1038_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson(lean_object* v_json_1039_){
_start:
{
lean_object* v___x_1040_; lean_object* v___x_1041_; 
v___x_1040_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__0));
lean_inc(v_json_1039_);
v___x_1041_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(v_json_1039_, v___x_1040_);
if (lean_obj_tag(v___x_1041_) == 0)
{
lean_object* v_a_1042_; lean_object* v___x_1044_; uint8_t v_isShared_1045_; uint8_t v_isSharedCheck_1051_; 
lean_dec(v_json_1039_);
v_a_1042_ = lean_ctor_get(v___x_1041_, 0);
v_isSharedCheck_1051_ = !lean_is_exclusive(v___x_1041_);
if (v_isSharedCheck_1051_ == 0)
{
v___x_1044_ = v___x_1041_;
v_isShared_1045_ = v_isSharedCheck_1051_;
goto v_resetjp_1043_;
}
else
{
lean_inc(v_a_1042_);
lean_dec(v___x_1041_);
v___x_1044_ = lean_box(0);
v_isShared_1045_ = v_isSharedCheck_1051_;
goto v_resetjp_1043_;
}
v_resetjp_1043_:
{
lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1049_; 
v___x_1046_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__8, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__8_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__8);
v___x_1047_ = lean_string_append(v___x_1046_, v_a_1042_);
lean_dec(v_a_1042_);
if (v_isShared_1045_ == 0)
{
lean_ctor_set(v___x_1044_, 0, v___x_1047_);
v___x_1049_ = v___x_1044_;
goto v_reusejp_1048_;
}
else
{
lean_object* v_reuseFailAlloc_1050_; 
v_reuseFailAlloc_1050_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1050_, 0, v___x_1047_);
v___x_1049_ = v_reuseFailAlloc_1050_;
goto v_reusejp_1048_;
}
v_reusejp_1048_:
{
return v___x_1049_;
}
}
}
else
{
lean_object* v_a_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; 
v_a_1052_ = lean_ctor_get(v___x_1041_, 0);
lean_inc(v_a_1052_);
lean_dec_ref_known(v___x_1041_, 1);
v___x_1053_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__9));
lean_inc(v_json_1039_);
v___x_1054_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(v_json_1039_, v___x_1053_);
if (lean_obj_tag(v___x_1054_) == 0)
{
lean_object* v_a_1055_; lean_object* v___x_1057_; uint8_t v_isShared_1058_; uint8_t v_isSharedCheck_1064_; 
lean_dec(v_a_1052_);
lean_dec(v_json_1039_);
v_a_1055_ = lean_ctor_get(v___x_1054_, 0);
v_isSharedCheck_1064_ = !lean_is_exclusive(v___x_1054_);
if (v_isSharedCheck_1064_ == 0)
{
v___x_1057_ = v___x_1054_;
v_isShared_1058_ = v_isSharedCheck_1064_;
goto v_resetjp_1056_;
}
else
{
lean_inc(v_a_1055_);
lean_dec(v___x_1054_);
v___x_1057_ = lean_box(0);
v_isShared_1058_ = v_isSharedCheck_1064_;
goto v_resetjp_1056_;
}
v_resetjp_1056_:
{
lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1062_; 
v___x_1059_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__13, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__13_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__13);
v___x_1060_ = lean_string_append(v___x_1059_, v_a_1055_);
lean_dec(v_a_1055_);
if (v_isShared_1058_ == 0)
{
lean_ctor_set(v___x_1057_, 0, v___x_1060_);
v___x_1062_ = v___x_1057_;
goto v_reusejp_1061_;
}
else
{
lean_object* v_reuseFailAlloc_1063_; 
v_reuseFailAlloc_1063_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1063_, 0, v___x_1060_);
v___x_1062_ = v_reuseFailAlloc_1063_;
goto v_reusejp_1061_;
}
v_reusejp_1061_:
{
return v___x_1062_;
}
}
}
else
{
lean_object* v_a_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; 
v_a_1065_ = lean_ctor_get(v___x_1054_, 0);
lean_inc(v_a_1065_);
lean_dec_ref_known(v___x_1054_, 1);
v___x_1066_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__14));
lean_inc(v_json_1039_);
v___x_1067_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(v_json_1039_, v___x_1066_);
if (lean_obj_tag(v___x_1067_) == 0)
{
lean_object* v_a_1068_; lean_object* v___x_1070_; uint8_t v_isShared_1071_; uint8_t v_isSharedCheck_1077_; 
lean_dec(v_a_1065_);
lean_dec(v_a_1052_);
lean_dec(v_json_1039_);
v_a_1068_ = lean_ctor_get(v___x_1067_, 0);
v_isSharedCheck_1077_ = !lean_is_exclusive(v___x_1067_);
if (v_isSharedCheck_1077_ == 0)
{
v___x_1070_ = v___x_1067_;
v_isShared_1071_ = v_isSharedCheck_1077_;
goto v_resetjp_1069_;
}
else
{
lean_inc(v_a_1068_);
lean_dec(v___x_1067_);
v___x_1070_ = lean_box(0);
v_isShared_1071_ = v_isSharedCheck_1077_;
goto v_resetjp_1069_;
}
v_resetjp_1069_:
{
lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1075_; 
v___x_1072_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__18, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__18_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__18);
v___x_1073_ = lean_string_append(v___x_1072_, v_a_1068_);
lean_dec(v_a_1068_);
if (v_isShared_1071_ == 0)
{
lean_ctor_set(v___x_1070_, 0, v___x_1073_);
v___x_1075_ = v___x_1070_;
goto v_reusejp_1074_;
}
else
{
lean_object* v_reuseFailAlloc_1076_; 
v_reuseFailAlloc_1076_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1076_, 0, v___x_1073_);
v___x_1075_ = v_reuseFailAlloc_1076_;
goto v_reusejp_1074_;
}
v_reusejp_1074_:
{
return v___x_1075_;
}
}
}
else
{
lean_object* v_a_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; 
v_a_1078_ = lean_ctor_get(v___x_1067_, 0);
lean_inc(v_a_1078_);
lean_dec_ref_known(v___x_1067_, 1);
v___x_1079_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__19));
lean_inc(v_json_1039_);
v___x_1080_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(v_json_1039_, v___x_1079_);
if (lean_obj_tag(v___x_1080_) == 0)
{
lean_object* v_a_1081_; lean_object* v___x_1083_; uint8_t v_isShared_1084_; uint8_t v_isSharedCheck_1090_; 
lean_dec(v_a_1078_);
lean_dec(v_a_1065_);
lean_dec(v_a_1052_);
lean_dec(v_json_1039_);
v_a_1081_ = lean_ctor_get(v___x_1080_, 0);
v_isSharedCheck_1090_ = !lean_is_exclusive(v___x_1080_);
if (v_isSharedCheck_1090_ == 0)
{
v___x_1083_ = v___x_1080_;
v_isShared_1084_ = v_isSharedCheck_1090_;
goto v_resetjp_1082_;
}
else
{
lean_inc(v_a_1081_);
lean_dec(v___x_1080_);
v___x_1083_ = lean_box(0);
v_isShared_1084_ = v_isSharedCheck_1090_;
goto v_resetjp_1082_;
}
v_resetjp_1082_:
{
lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1088_; 
v___x_1085_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__23, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__23_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__23);
v___x_1086_ = lean_string_append(v___x_1085_, v_a_1081_);
lean_dec(v_a_1081_);
if (v_isShared_1084_ == 0)
{
lean_ctor_set(v___x_1083_, 0, v___x_1086_);
v___x_1088_ = v___x_1083_;
goto v_reusejp_1087_;
}
else
{
lean_object* v_reuseFailAlloc_1089_; 
v_reuseFailAlloc_1089_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1089_, 0, v___x_1086_);
v___x_1088_ = v_reuseFailAlloc_1089_;
goto v_reusejp_1087_;
}
v_reusejp_1087_:
{
return v___x_1088_;
}
}
}
else
{
lean_object* v_a_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; 
v_a_1091_ = lean_ctor_get(v___x_1080_, 0);
lean_inc(v_a_1091_);
lean_dec_ref_known(v___x_1080_, 1);
v___x_1092_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_1093_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(v_json_1039_, v___x_1092_);
if (lean_obj_tag(v___x_1093_) == 0)
{
lean_object* v_a_1094_; lean_object* v___x_1096_; uint8_t v_isShared_1097_; uint8_t v_isSharedCheck_1103_; 
lean_dec(v_a_1091_);
lean_dec(v_a_1078_);
lean_dec(v_a_1065_);
lean_dec(v_a_1052_);
v_a_1094_ = lean_ctor_get(v___x_1093_, 0);
v_isSharedCheck_1103_ = !lean_is_exclusive(v___x_1093_);
if (v_isSharedCheck_1103_ == 0)
{
v___x_1096_ = v___x_1093_;
v_isShared_1097_ = v_isSharedCheck_1103_;
goto v_resetjp_1095_;
}
else
{
lean_inc(v_a_1094_);
lean_dec(v___x_1093_);
v___x_1096_ = lean_box(0);
v_isShared_1097_ = v_isSharedCheck_1103_;
goto v_resetjp_1095_;
}
v_resetjp_1095_:
{
lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1101_; 
v___x_1098_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__28, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__28_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__28);
v___x_1099_ = lean_string_append(v___x_1098_, v_a_1094_);
lean_dec(v_a_1094_);
if (v_isShared_1097_ == 0)
{
lean_ctor_set(v___x_1096_, 0, v___x_1099_);
v___x_1101_ = v___x_1096_;
goto v_reusejp_1100_;
}
else
{
lean_object* v_reuseFailAlloc_1102_; 
v_reuseFailAlloc_1102_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1102_, 0, v___x_1099_);
v___x_1101_ = v_reuseFailAlloc_1102_;
goto v_reusejp_1100_;
}
v_reusejp_1100_:
{
return v___x_1101_;
}
}
}
else
{
lean_object* v_a_1104_; lean_object* v___x_1106_; uint8_t v_isShared_1107_; uint8_t v_isSharedCheck_1112_; 
v_a_1104_ = lean_ctor_get(v___x_1093_, 0);
v_isSharedCheck_1112_ = !lean_is_exclusive(v___x_1093_);
if (v_isSharedCheck_1112_ == 0)
{
v___x_1106_ = v___x_1093_;
v_isShared_1107_ = v_isSharedCheck_1112_;
goto v_resetjp_1105_;
}
else
{
lean_inc(v_a_1104_);
lean_dec(v___x_1093_);
v___x_1106_ = lean_box(0);
v_isShared_1107_ = v_isSharedCheck_1112_;
goto v_resetjp_1105_;
}
v_resetjp_1105_:
{
lean_object* v___x_1108_; lean_object* v___x_1110_; 
v___x_1108_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1108_, 0, v_a_1052_);
lean_ctor_set(v___x_1108_, 1, v_a_1065_);
lean_ctor_set(v___x_1108_, 2, v_a_1078_);
lean_ctor_set(v___x_1108_, 3, v_a_1091_);
lean_ctor_set(v___x_1108_, 4, v_a_1104_);
if (v_isShared_1107_ == 0)
{
lean_ctor_set(v___x_1106_, 0, v___x_1108_);
v___x_1110_ = v___x_1106_;
goto v_reusejp_1109_;
}
else
{
lean_object* v_reuseFailAlloc_1111_; 
v_reuseFailAlloc_1111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1111_, 0, v___x_1108_);
v___x_1110_ = v_reuseFailAlloc_1111_;
goto v_reusejp_1109_;
}
v_reusejp_1109_:
{
return v___x_1110_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1_spec__2(lean_object* v_x_1115_){
_start:
{
if (lean_obj_tag(v_x_1115_) == 0)
{
lean_object* v___x_1116_; 
v___x_1116_ = lean_box(0);
return v___x_1116_;
}
else
{
lean_object* v_val_1117_; lean_object* v___x_1119_; uint8_t v_isShared_1120_; uint8_t v_isSharedCheck_1125_; 
v_val_1117_ = lean_ctor_get(v_x_1115_, 0);
v_isSharedCheck_1125_ = !lean_is_exclusive(v_x_1115_);
if (v_isSharedCheck_1125_ == 0)
{
v___x_1119_ = v_x_1115_;
v_isShared_1120_ = v_isSharedCheck_1125_;
goto v_resetjp_1118_;
}
else
{
lean_inc(v_val_1117_);
lean_dec(v_x_1115_);
v___x_1119_ = lean_box(0);
v_isShared_1120_ = v_isSharedCheck_1125_;
goto v_resetjp_1118_;
}
v_resetjp_1118_:
{
lean_object* v___x_1121_; lean_object* v___x_1123_; 
v___x_1121_ = l_Lean_JsonNumber_fromNat(v_val_1117_);
if (v_isShared_1120_ == 0)
{
lean_ctor_set_tag(v___x_1119_, 2);
lean_ctor_set(v___x_1119_, 0, v___x_1121_);
v___x_1123_ = v___x_1119_;
goto v_reusejp_1122_;
}
else
{
lean_object* v_reuseFailAlloc_1124_; 
v_reuseFailAlloc_1124_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1124_, 0, v___x_1121_);
v___x_1123_ = v_reuseFailAlloc_1124_;
goto v_reusejp_1122_;
}
v_reusejp_1122_:
{
return v___x_1123_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1_spec__3(size_t v_sz_1126_, size_t v_i_1127_, lean_object* v_bs_1128_){
_start:
{
uint8_t v___x_1129_; 
v___x_1129_ = lean_usize_dec_lt(v_i_1127_, v_sz_1126_);
if (v___x_1129_ == 0)
{
return v_bs_1128_;
}
else
{
lean_object* v_v_1130_; lean_object* v___x_1131_; lean_object* v_bs_x27_1132_; lean_object* v___x_1133_; size_t v___x_1134_; size_t v___x_1135_; lean_object* v___x_1136_; 
v_v_1130_ = lean_array_uget(v_bs_1128_, v_i_1127_);
v___x_1131_ = lean_unsigned_to_nat(0u);
v_bs_x27_1132_ = lean_array_uset(v_bs_1128_, v_i_1127_, v___x_1131_);
v___x_1133_ = l_Lean_Option_toJson___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1_spec__2(v_v_1130_);
v___x_1134_ = ((size_t)1ULL);
v___x_1135_ = lean_usize_add(v_i_1127_, v___x_1134_);
v___x_1136_ = lean_array_uset(v_bs_x27_1132_, v_i_1127_, v___x_1133_);
v_i_1127_ = v___x_1135_;
v_bs_1128_ = v___x_1136_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1_spec__3___boxed(lean_object* v_sz_1138_, lean_object* v_i_1139_, lean_object* v_bs_1140_){
_start:
{
size_t v_sz_boxed_1141_; size_t v_i_boxed_1142_; lean_object* v_res_1143_; 
v_sz_boxed_1141_ = lean_unbox_usize(v_sz_1138_);
lean_dec(v_sz_1138_);
v_i_boxed_1142_ = lean_unbox_usize(v_i_1139_);
lean_dec(v_i_1139_);
v_res_1143_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1_spec__3(v_sz_boxed_1141_, v_i_boxed_1142_, v_bs_1140_);
return v_res_1143_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(lean_object* v_a_1144_){
_start:
{
size_t v_sz_1145_; size_t v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; 
v_sz_1145_ = lean_array_size(v_a_1144_);
v___x_1146_ = ((size_t)0ULL);
v___x_1147_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1_spec__3(v_sz_1145_, v___x_1146_, v_a_1144_);
v___x_1148_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1148_, 0, v___x_1147_);
return v___x_1148_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0_spec__0(size_t v_sz_1149_, size_t v_i_1150_, lean_object* v_bs_1151_){
_start:
{
uint8_t v___x_1152_; 
v___x_1152_ = lean_usize_dec_lt(v_i_1150_, v_sz_1149_);
if (v___x_1152_ == 0)
{
return v_bs_1151_;
}
else
{
lean_object* v_v_1153_; lean_object* v___x_1154_; lean_object* v_bs_x27_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; size_t v___x_1158_; size_t v___x_1159_; lean_object* v___x_1160_; 
v_v_1153_ = lean_array_uget(v_bs_1151_, v_i_1150_);
v___x_1154_ = lean_unsigned_to_nat(0u);
v_bs_x27_1155_ = lean_array_uset(v_bs_1151_, v_i_1150_, v___x_1154_);
v___x_1156_ = l_Lean_JsonNumber_fromNat(v_v_1153_);
v___x_1157_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1157_, 0, v___x_1156_);
v___x_1158_ = ((size_t)1ULL);
v___x_1159_ = lean_usize_add(v_i_1150_, v___x_1158_);
v___x_1160_ = lean_array_uset(v_bs_x27_1155_, v_i_1150_, v___x_1157_);
v_i_1150_ = v___x_1159_;
v_bs_1151_ = v___x_1160_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0_spec__0___boxed(lean_object* v_sz_1162_, lean_object* v_i_1163_, lean_object* v_bs_1164_){
_start:
{
size_t v_sz_boxed_1165_; size_t v_i_boxed_1166_; lean_object* v_res_1167_; 
v_sz_boxed_1165_ = lean_unbox_usize(v_sz_1162_);
lean_dec(v_sz_1162_);
v_i_boxed_1166_ = lean_unbox_usize(v_i_1163_);
lean_dec(v_i_1163_);
v_res_1167_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0_spec__0(v_sz_boxed_1165_, v_i_boxed_1166_, v_bs_1164_);
return v_res_1167_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(lean_object* v_a_1168_){
_start:
{
size_t v_sz_1169_; size_t v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; 
v_sz_1169_ = lean_array_size(v_a_1168_);
v___x_1170_ = ((size_t)0ULL);
v___x_1171_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0_spec__0(v_sz_1169_, v___x_1170_, v_a_1168_);
v___x_1172_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1172_, 0, v___x_1171_);
return v___x_1172_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonStackTable_toJson(lean_object* v_x_1173_){
_start:
{
lean_object* v_frame_1174_; lean_object* v_category_1175_; lean_object* v_subcategory_1176_; lean_object* v_prefix_1177_; lean_object* v_length_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; lean_object* v___x_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; 
v_frame_1174_ = lean_ctor_get(v_x_1173_, 0);
lean_inc_ref(v_frame_1174_);
v_category_1175_ = lean_ctor_get(v_x_1173_, 1);
lean_inc_ref(v_category_1175_);
v_subcategory_1176_ = lean_ctor_get(v_x_1173_, 2);
lean_inc_ref(v_subcategory_1176_);
v_prefix_1177_ = lean_ctor_get(v_x_1173_, 3);
lean_inc_ref(v_prefix_1177_);
v_length_1178_ = lean_ctor_get(v_x_1173_, 4);
lean_inc(v_length_1178_);
lean_dec_ref(v_x_1173_);
v___x_1179_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__0));
v___x_1180_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(v_frame_1174_);
v___x_1181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1181_, 0, v___x_1179_);
lean_ctor_set(v___x_1181_, 1, v___x_1180_);
v___x_1182_ = lean_box(0);
v___x_1183_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1183_, 0, v___x_1181_);
lean_ctor_set(v___x_1183_, 1, v___x_1182_);
v___x_1184_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__9));
v___x_1185_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(v_category_1175_);
v___x_1186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1186_, 0, v___x_1184_);
lean_ctor_set(v___x_1186_, 1, v___x_1185_);
v___x_1187_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1187_, 0, v___x_1186_);
lean_ctor_set(v___x_1187_, 1, v___x_1182_);
v___x_1188_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__14));
v___x_1189_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(v_subcategory_1176_);
v___x_1190_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1190_, 0, v___x_1188_);
lean_ctor_set(v___x_1190_, 1, v___x_1189_);
v___x_1191_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1191_, 0, v___x_1190_);
lean_ctor_set(v___x_1191_, 1, v___x_1182_);
v___x_1192_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__19));
v___x_1193_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(v_prefix_1177_);
v___x_1194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1194_, 0, v___x_1192_);
lean_ctor_set(v___x_1194_, 1, v___x_1193_);
v___x_1195_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1195_, 0, v___x_1194_);
lean_ctor_set(v___x_1195_, 1, v___x_1182_);
v___x_1196_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_1197_ = l_Lean_JsonNumber_fromNat(v_length_1178_);
v___x_1198_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1198_, 0, v___x_1197_);
v___x_1199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1199_, 0, v___x_1196_);
lean_ctor_set(v___x_1199_, 1, v___x_1198_);
v___x_1200_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1200_, 0, v___x_1199_);
lean_ctor_set(v___x_1200_, 1, v___x_1182_);
v___x_1201_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1201_, 0, v___x_1200_);
lean_ctor_set(v___x_1201_, 1, v___x_1182_);
v___x_1202_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1202_, 0, v___x_1195_);
lean_ctor_set(v___x_1202_, 1, v___x_1201_);
v___x_1203_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1203_, 0, v___x_1191_);
lean_ctor_set(v___x_1203_, 1, v___x_1202_);
v___x_1204_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1204_, 0, v___x_1187_);
lean_ctor_set(v___x_1204_, 1, v___x_1203_);
v___x_1205_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1205_, 0, v___x_1183_);
lean_ctor_set(v___x_1205_, 1, v___x_1204_);
v___x_1206_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_1207_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_1205_, v___x_1206_);
v___x_1208_ = l_Lean_Json_mkObj(v___x_1207_);
lean_dec(v___x_1207_);
return v___x_1208_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0_spec__0_spec__1(size_t v_sz_1211_, size_t v_i_1212_, lean_object* v_bs_1213_){
_start:
{
uint8_t v___x_1214_; 
v___x_1214_ = lean_usize_dec_lt(v_i_1212_, v_sz_1211_);
if (v___x_1214_ == 0)
{
lean_object* v___x_1215_; 
v___x_1215_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1215_, 0, v_bs_1213_);
return v___x_1215_;
}
else
{
lean_object* v_v_1216_; lean_object* v___x_1217_; 
v_v_1216_ = lean_array_uget_borrowed(v_bs_1213_, v_i_1212_);
lean_inc(v_v_1216_);
v___x_1217_ = l_Lean_Float_fromJson_x3f(v_v_1216_);
if (lean_obj_tag(v___x_1217_) == 0)
{
lean_object* v_a_1218_; lean_object* v___x_1220_; uint8_t v_isShared_1221_; uint8_t v_isSharedCheck_1225_; 
lean_dec_ref(v_bs_1213_);
v_a_1218_ = lean_ctor_get(v___x_1217_, 0);
v_isSharedCheck_1225_ = !lean_is_exclusive(v___x_1217_);
if (v_isSharedCheck_1225_ == 0)
{
v___x_1220_ = v___x_1217_;
v_isShared_1221_ = v_isSharedCheck_1225_;
goto v_resetjp_1219_;
}
else
{
lean_inc(v_a_1218_);
lean_dec(v___x_1217_);
v___x_1220_ = lean_box(0);
v_isShared_1221_ = v_isSharedCheck_1225_;
goto v_resetjp_1219_;
}
v_resetjp_1219_:
{
lean_object* v___x_1223_; 
if (v_isShared_1221_ == 0)
{
v___x_1223_ = v___x_1220_;
goto v_reusejp_1222_;
}
else
{
lean_object* v_reuseFailAlloc_1224_; 
v_reuseFailAlloc_1224_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1224_, 0, v_a_1218_);
v___x_1223_ = v_reuseFailAlloc_1224_;
goto v_reusejp_1222_;
}
v_reusejp_1222_:
{
return v___x_1223_;
}
}
}
else
{
lean_object* v_a_1226_; lean_object* v___x_1227_; lean_object* v_bs_x27_1228_; size_t v___x_1229_; size_t v___x_1230_; lean_object* v___x_1231_; 
v_a_1226_ = lean_ctor_get(v___x_1217_, 0);
lean_inc(v_a_1226_);
lean_dec_ref_known(v___x_1217_, 1);
v___x_1227_ = lean_unsigned_to_nat(0u);
v_bs_x27_1228_ = lean_array_uset(v_bs_1213_, v_i_1212_, v___x_1227_);
v___x_1229_ = ((size_t)1ULL);
v___x_1230_ = lean_usize_add(v_i_1212_, v___x_1229_);
v___x_1231_ = lean_array_uset(v_bs_x27_1228_, v_i_1212_, v_a_1226_);
v_i_1212_ = v___x_1230_;
v_bs_1213_ = v___x_1231_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0_spec__0_spec__1___boxed(lean_object* v_sz_1233_, lean_object* v_i_1234_, lean_object* v_bs_1235_){
_start:
{
size_t v_sz_boxed_1236_; size_t v_i_boxed_1237_; lean_object* v_res_1238_; 
v_sz_boxed_1236_ = lean_unbox_usize(v_sz_1233_);
lean_dec(v_sz_1233_);
v_i_boxed_1237_ = lean_unbox_usize(v_i_1234_);
lean_dec(v_i_1234_);
v_res_1238_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0_spec__0_spec__1(v_sz_boxed_1236_, v_i_boxed_1237_, v_bs_1235_);
return v_res_1238_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0_spec__0(lean_object* v_x_1239_){
_start:
{
if (lean_obj_tag(v_x_1239_) == 4)
{
lean_object* v_elems_1240_; size_t v_sz_1241_; size_t v___x_1242_; lean_object* v___x_1243_; 
v_elems_1240_ = lean_ctor_get(v_x_1239_, 0);
lean_inc_ref(v_elems_1240_);
lean_dec_ref_known(v_x_1239_, 1);
v_sz_1241_ = lean_array_size(v_elems_1240_);
v___x_1242_ = ((size_t)0ULL);
v___x_1243_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0_spec__0_spec__1(v_sz_1241_, v___x_1242_, v_elems_1240_);
return v___x_1243_;
}
else
{
lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; 
v___x_1244_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_1245_ = lean_unsigned_to_nat(80u);
v___x_1246_ = l_Lean_Json_pretty(v_x_1239_, v___x_1245_);
v___x_1247_ = lean_string_append(v___x_1244_, v___x_1246_);
lean_dec_ref(v___x_1246_);
v___x_1248_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_1249_ = lean_string_append(v___x_1247_, v___x_1248_);
v___x_1250_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1250_, 0, v___x_1249_);
return v___x_1250_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0(lean_object* v_j_1251_, lean_object* v_k_1252_){
_start:
{
lean_object* v___x_1253_; lean_object* v___x_1254_; 
v___x_1253_ = l_Lean_Json_getObjValD(v_j_1251_, v_k_1252_);
v___x_1254_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0_spec__0(v___x_1253_);
return v___x_1254_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0___boxed(lean_object* v_j_1255_, lean_object* v_k_1256_){
_start:
{
lean_object* v_res_1257_; 
v_res_1257_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0(v_j_1255_, v_k_1256_);
lean_dec_ref(v_k_1256_);
return v_res_1257_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1_spec__2_spec__4(size_t v_sz_1258_, size_t v_i_1259_, lean_object* v_bs_1260_){
_start:
{
uint8_t v___x_1261_; 
v___x_1261_ = lean_usize_dec_lt(v_i_1259_, v_sz_1258_);
if (v___x_1261_ == 0)
{
lean_object* v___x_1262_; 
v___x_1262_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1262_, 0, v_bs_1260_);
return v___x_1262_;
}
else
{
lean_object* v_v_1263_; lean_object* v___x_1264_; 
v_v_1263_ = lean_array_uget_borrowed(v_bs_1260_, v_i_1259_);
lean_inc(v_v_1263_);
v___x_1264_ = l_Lean_Float_fromJson_x3f(v_v_1263_);
if (lean_obj_tag(v___x_1264_) == 0)
{
lean_object* v_a_1265_; lean_object* v___x_1267_; uint8_t v_isShared_1268_; uint8_t v_isSharedCheck_1272_; 
lean_dec_ref(v_bs_1260_);
v_a_1265_ = lean_ctor_get(v___x_1264_, 0);
v_isSharedCheck_1272_ = !lean_is_exclusive(v___x_1264_);
if (v_isSharedCheck_1272_ == 0)
{
v___x_1267_ = v___x_1264_;
v_isShared_1268_ = v_isSharedCheck_1272_;
goto v_resetjp_1266_;
}
else
{
lean_inc(v_a_1265_);
lean_dec(v___x_1264_);
v___x_1267_ = lean_box(0);
v_isShared_1268_ = v_isSharedCheck_1272_;
goto v_resetjp_1266_;
}
v_resetjp_1266_:
{
lean_object* v___x_1270_; 
if (v_isShared_1268_ == 0)
{
v___x_1270_ = v___x_1267_;
goto v_reusejp_1269_;
}
else
{
lean_object* v_reuseFailAlloc_1271_; 
v_reuseFailAlloc_1271_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1271_, 0, v_a_1265_);
v___x_1270_ = v_reuseFailAlloc_1271_;
goto v_reusejp_1269_;
}
v_reusejp_1269_:
{
return v___x_1270_;
}
}
}
else
{
lean_object* v_a_1273_; lean_object* v___x_1274_; lean_object* v_bs_x27_1275_; size_t v___x_1276_; size_t v___x_1277_; lean_object* v___x_1278_; 
v_a_1273_ = lean_ctor_get(v___x_1264_, 0);
lean_inc(v_a_1273_);
lean_dec_ref_known(v___x_1264_, 1);
v___x_1274_ = lean_unsigned_to_nat(0u);
v_bs_x27_1275_ = lean_array_uset(v_bs_1260_, v_i_1259_, v___x_1274_);
v___x_1276_ = ((size_t)1ULL);
v___x_1277_ = lean_usize_add(v_i_1259_, v___x_1276_);
v___x_1278_ = lean_array_uset(v_bs_x27_1275_, v_i_1259_, v_a_1273_);
v_i_1259_ = v___x_1277_;
v_bs_1260_ = v___x_1278_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1_spec__2_spec__4___boxed(lean_object* v_sz_1280_, lean_object* v_i_1281_, lean_object* v_bs_1282_){
_start:
{
size_t v_sz_boxed_1283_; size_t v_i_boxed_1284_; lean_object* v_res_1285_; 
v_sz_boxed_1283_ = lean_unbox_usize(v_sz_1280_);
lean_dec(v_sz_1280_);
v_i_boxed_1284_ = lean_unbox_usize(v_i_1281_);
lean_dec(v_i_1281_);
v_res_1285_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1_spec__2_spec__4(v_sz_boxed_1283_, v_i_boxed_1284_, v_bs_1282_);
return v_res_1285_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1_spec__2(lean_object* v_x_1286_){
_start:
{
if (lean_obj_tag(v_x_1286_) == 4)
{
lean_object* v_elems_1287_; size_t v_sz_1288_; size_t v___x_1289_; lean_object* v___x_1290_; 
v_elems_1287_ = lean_ctor_get(v_x_1286_, 0);
lean_inc_ref(v_elems_1287_);
lean_dec_ref_known(v_x_1286_, 1);
v_sz_1288_ = lean_array_size(v_elems_1287_);
v___x_1289_ = ((size_t)0ULL);
v___x_1290_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1_spec__2_spec__4(v_sz_1288_, v___x_1289_, v_elems_1287_);
return v___x_1290_;
}
else
{
lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; 
v___x_1291_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_1292_ = lean_unsigned_to_nat(80u);
v___x_1293_ = l_Lean_Json_pretty(v_x_1286_, v___x_1292_);
v___x_1294_ = lean_string_append(v___x_1291_, v___x_1293_);
lean_dec_ref(v___x_1293_);
v___x_1295_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_1296_ = lean_string_append(v___x_1294_, v___x_1295_);
v___x_1297_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1297_, 0, v___x_1296_);
return v___x_1297_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1(lean_object* v_j_1298_, lean_object* v_k_1299_){
_start:
{
lean_object* v___x_1300_; lean_object* v___x_1301_; 
v___x_1300_ = l_Lean_Json_getObjValD(v_j_1298_, v_k_1299_);
v___x_1301_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1_spec__2(v___x_1300_);
return v___x_1301_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1___boxed(lean_object* v_j_1302_, lean_object* v_k_1303_){
_start:
{
lean_object* v_res_1304_; 
v_res_1304_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1(v_j_1302_, v_k_1303_);
lean_dec_ref(v_k_1303_);
return v_res_1304_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__3(void){
_start:
{
uint8_t v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; 
v___x_1311_ = 1;
v___x_1312_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__2));
v___x_1313_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1312_, v___x_1311_);
return v___x_1313_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4(void){
_start:
{
lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; 
v___x_1314_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_1315_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__3);
v___x_1316_ = lean_string_append(v___x_1315_, v___x_1314_);
return v___x_1316_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__6(void){
_start:
{
uint8_t v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; 
v___x_1319_ = 1;
v___x_1320_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__5));
v___x_1321_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1320_, v___x_1319_);
return v___x_1321_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__7(void){
_start:
{
lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; 
v___x_1322_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__6, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__6);
v___x_1323_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4);
v___x_1324_ = lean_string_append(v___x_1323_, v___x_1322_);
return v___x_1324_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__8(void){
_start:
{
lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; 
v___x_1325_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1326_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__7, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__7);
v___x_1327_ = lean_string_append(v___x_1326_, v___x_1325_);
return v___x_1327_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__9(void){
_start:
{
lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; 
v___x_1328_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__6, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__6);
v___x_1329_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4);
v___x_1330_ = lean_string_append(v___x_1329_, v___x_1328_);
return v___x_1330_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__10(void){
_start:
{
lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; 
v___x_1331_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1332_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__9, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__9_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__9);
v___x_1333_ = lean_string_append(v___x_1332_, v___x_1331_);
return v___x_1333_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__13(void){
_start:
{
uint8_t v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; 
v___x_1337_ = 1;
v___x_1338_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__12));
v___x_1339_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1338_, v___x_1337_);
return v___x_1339_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__14(void){
_start:
{
lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; 
v___x_1340_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__13, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__13_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__13);
v___x_1341_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4);
v___x_1342_ = lean_string_append(v___x_1341_, v___x_1340_);
return v___x_1342_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__15(void){
_start:
{
lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; 
v___x_1343_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1344_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__14, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__14_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__14);
v___x_1345_ = lean_string_append(v___x_1344_, v___x_1343_);
return v___x_1345_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__18(void){
_start:
{
uint8_t v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; 
v___x_1349_ = 1;
v___x_1350_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__17));
v___x_1351_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1350_, v___x_1349_);
return v___x_1351_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__19(void){
_start:
{
lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; 
v___x_1352_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__18, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__18_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__18);
v___x_1353_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4);
v___x_1354_ = lean_string_append(v___x_1353_, v___x_1352_);
return v___x_1354_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__20(void){
_start:
{
lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; 
v___x_1355_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1356_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__19, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__19_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__19);
v___x_1357_ = lean_string_append(v___x_1356_, v___x_1355_);
return v___x_1357_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__21(void){
_start:
{
lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; 
v___x_1358_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__16, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__16_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__16);
v___x_1359_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4);
v___x_1360_ = lean_string_append(v___x_1359_, v___x_1358_);
return v___x_1360_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__22(void){
_start:
{
lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; 
v___x_1361_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1362_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__21, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__21_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__21);
v___x_1363_ = lean_string_append(v___x_1362_, v___x_1361_);
return v___x_1363_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__23(void){
_start:
{
lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; 
v___x_1364_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26);
v___x_1365_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4);
v___x_1366_ = lean_string_append(v___x_1365_, v___x_1364_);
return v___x_1366_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__24(void){
_start:
{
lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; 
v___x_1367_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1368_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__23, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__23_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__23);
v___x_1369_ = lean_string_append(v___x_1368_, v___x_1367_);
return v___x_1369_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson(lean_object* v_json_1370_){
_start:
{
lean_object* v___x_1371_; lean_object* v___x_1372_; 
v___x_1371_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__0));
lean_inc(v_json_1370_);
v___x_1372_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(v_json_1370_, v___x_1371_);
if (lean_obj_tag(v___x_1372_) == 0)
{
lean_object* v_a_1373_; lean_object* v___x_1375_; uint8_t v_isShared_1376_; uint8_t v_isSharedCheck_1382_; 
lean_dec(v_json_1370_);
v_a_1373_ = lean_ctor_get(v___x_1372_, 0);
v_isSharedCheck_1382_ = !lean_is_exclusive(v___x_1372_);
if (v_isSharedCheck_1382_ == 0)
{
v___x_1375_ = v___x_1372_;
v_isShared_1376_ = v_isSharedCheck_1382_;
goto v_resetjp_1374_;
}
else
{
lean_inc(v_a_1373_);
lean_dec(v___x_1372_);
v___x_1375_ = lean_box(0);
v_isShared_1376_ = v_isSharedCheck_1382_;
goto v_resetjp_1374_;
}
v_resetjp_1374_:
{
lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1380_; 
v___x_1377_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__8, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__8_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__8);
v___x_1378_ = lean_string_append(v___x_1377_, v_a_1373_);
lean_dec(v_a_1373_);
if (v_isShared_1376_ == 0)
{
lean_ctor_set(v___x_1375_, 0, v___x_1378_);
v___x_1380_ = v___x_1375_;
goto v_reusejp_1379_;
}
else
{
lean_object* v_reuseFailAlloc_1381_; 
v_reuseFailAlloc_1381_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1381_, 0, v___x_1378_);
v___x_1380_ = v_reuseFailAlloc_1381_;
goto v_reusejp_1379_;
}
v_reusejp_1379_:
{
return v___x_1380_;
}
}
}
else
{
lean_object* v_a_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; 
v_a_1383_ = lean_ctor_get(v___x_1372_, 0);
lean_inc(v_a_1383_);
lean_dec_ref_known(v___x_1372_, 1);
v___x_1384_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__0));
lean_inc(v_json_1370_);
v___x_1385_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0(v_json_1370_, v___x_1384_);
if (lean_obj_tag(v___x_1385_) == 0)
{
lean_object* v_a_1386_; lean_object* v___x_1388_; uint8_t v_isShared_1389_; uint8_t v_isSharedCheck_1395_; 
lean_dec(v_a_1383_);
lean_dec(v_json_1370_);
v_a_1386_ = lean_ctor_get(v___x_1385_, 0);
v_isSharedCheck_1395_ = !lean_is_exclusive(v___x_1385_);
if (v_isSharedCheck_1395_ == 0)
{
v___x_1388_ = v___x_1385_;
v_isShared_1389_ = v_isSharedCheck_1395_;
goto v_resetjp_1387_;
}
else
{
lean_inc(v_a_1386_);
lean_dec(v___x_1385_);
v___x_1388_ = lean_box(0);
v_isShared_1389_ = v_isSharedCheck_1395_;
goto v_resetjp_1387_;
}
v_resetjp_1387_:
{
lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1393_; 
v___x_1390_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__10, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__10_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__10);
v___x_1391_ = lean_string_append(v___x_1390_, v_a_1386_);
lean_dec(v_a_1386_);
if (v_isShared_1389_ == 0)
{
lean_ctor_set(v___x_1388_, 0, v___x_1391_);
v___x_1393_ = v___x_1388_;
goto v_reusejp_1392_;
}
else
{
lean_object* v_reuseFailAlloc_1394_; 
v_reuseFailAlloc_1394_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1394_, 0, v___x_1391_);
v___x_1393_ = v_reuseFailAlloc_1394_;
goto v_reusejp_1392_;
}
v_reusejp_1392_:
{
return v___x_1393_;
}
}
}
else
{
lean_object* v_a_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; 
v_a_1396_ = lean_ctor_get(v___x_1385_, 0);
lean_inc(v_a_1396_);
lean_dec_ref_known(v___x_1385_, 1);
v___x_1397_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__11));
lean_inc(v_json_1370_);
v___x_1398_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0(v_json_1370_, v___x_1397_);
if (lean_obj_tag(v___x_1398_) == 0)
{
lean_object* v_a_1399_; lean_object* v___x_1401_; uint8_t v_isShared_1402_; uint8_t v_isSharedCheck_1408_; 
lean_dec(v_a_1396_);
lean_dec(v_a_1383_);
lean_dec(v_json_1370_);
v_a_1399_ = lean_ctor_get(v___x_1398_, 0);
v_isSharedCheck_1408_ = !lean_is_exclusive(v___x_1398_);
if (v_isSharedCheck_1408_ == 0)
{
v___x_1401_ = v___x_1398_;
v_isShared_1402_ = v_isSharedCheck_1408_;
goto v_resetjp_1400_;
}
else
{
lean_inc(v_a_1399_);
lean_dec(v___x_1398_);
v___x_1401_ = lean_box(0);
v_isShared_1402_ = v_isSharedCheck_1408_;
goto v_resetjp_1400_;
}
v_resetjp_1400_:
{
lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1406_; 
v___x_1403_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__15, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__15_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__15);
v___x_1404_ = lean_string_append(v___x_1403_, v_a_1399_);
lean_dec(v_a_1399_);
if (v_isShared_1402_ == 0)
{
lean_ctor_set(v___x_1401_, 0, v___x_1404_);
v___x_1406_ = v___x_1401_;
goto v_reusejp_1405_;
}
else
{
lean_object* v_reuseFailAlloc_1407_; 
v_reuseFailAlloc_1407_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1407_, 0, v___x_1404_);
v___x_1406_ = v_reuseFailAlloc_1407_;
goto v_reusejp_1405_;
}
v_reusejp_1405_:
{
return v___x_1406_;
}
}
}
else
{
lean_object* v_a_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; 
v_a_1409_ = lean_ctor_get(v___x_1398_, 0);
lean_inc(v_a_1409_);
lean_dec_ref_known(v___x_1398_, 1);
v___x_1410_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__16));
lean_inc(v_json_1370_);
v___x_1411_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(v_json_1370_, v___x_1410_);
if (lean_obj_tag(v___x_1411_) == 0)
{
lean_object* v_a_1412_; lean_object* v___x_1414_; uint8_t v_isShared_1415_; uint8_t v_isSharedCheck_1421_; 
lean_dec(v_a_1409_);
lean_dec(v_a_1396_);
lean_dec(v_a_1383_);
lean_dec(v_json_1370_);
v_a_1412_ = lean_ctor_get(v___x_1411_, 0);
v_isSharedCheck_1421_ = !lean_is_exclusive(v___x_1411_);
if (v_isSharedCheck_1421_ == 0)
{
v___x_1414_ = v___x_1411_;
v_isShared_1415_ = v_isSharedCheck_1421_;
goto v_resetjp_1413_;
}
else
{
lean_inc(v_a_1412_);
lean_dec(v___x_1411_);
v___x_1414_ = lean_box(0);
v_isShared_1415_ = v_isSharedCheck_1421_;
goto v_resetjp_1413_;
}
v_resetjp_1413_:
{
lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1419_; 
v___x_1416_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__20, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__20_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__20);
v___x_1417_ = lean_string_append(v___x_1416_, v_a_1412_);
lean_dec(v_a_1412_);
if (v_isShared_1415_ == 0)
{
lean_ctor_set(v___x_1414_, 0, v___x_1417_);
v___x_1419_ = v___x_1414_;
goto v_reusejp_1418_;
}
else
{
lean_object* v_reuseFailAlloc_1420_; 
v_reuseFailAlloc_1420_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1420_, 0, v___x_1417_);
v___x_1419_ = v_reuseFailAlloc_1420_;
goto v_reusejp_1418_;
}
v_reusejp_1418_:
{
return v___x_1419_;
}
}
}
else
{
lean_object* v_a_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; 
v_a_1422_ = lean_ctor_get(v___x_1411_, 0);
lean_inc(v_a_1422_);
lean_dec_ref_known(v___x_1411_, 1);
v___x_1423_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__14));
lean_inc(v_json_1370_);
v___x_1424_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1(v_json_1370_, v___x_1423_);
if (lean_obj_tag(v___x_1424_) == 0)
{
lean_object* v_a_1425_; lean_object* v___x_1427_; uint8_t v_isShared_1428_; uint8_t v_isSharedCheck_1434_; 
lean_dec(v_a_1422_);
lean_dec(v_a_1409_);
lean_dec(v_a_1396_);
lean_dec(v_a_1383_);
lean_dec(v_json_1370_);
v_a_1425_ = lean_ctor_get(v___x_1424_, 0);
v_isSharedCheck_1434_ = !lean_is_exclusive(v___x_1424_);
if (v_isSharedCheck_1434_ == 0)
{
v___x_1427_ = v___x_1424_;
v_isShared_1428_ = v_isSharedCheck_1434_;
goto v_resetjp_1426_;
}
else
{
lean_inc(v_a_1425_);
lean_dec(v___x_1424_);
v___x_1427_ = lean_box(0);
v_isShared_1428_ = v_isSharedCheck_1434_;
goto v_resetjp_1426_;
}
v_resetjp_1426_:
{
lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1432_; 
v___x_1429_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__22, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__22_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__22);
v___x_1430_ = lean_string_append(v___x_1429_, v_a_1425_);
lean_dec(v_a_1425_);
if (v_isShared_1428_ == 0)
{
lean_ctor_set(v___x_1427_, 0, v___x_1430_);
v___x_1432_ = v___x_1427_;
goto v_reusejp_1431_;
}
else
{
lean_object* v_reuseFailAlloc_1433_; 
v_reuseFailAlloc_1433_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1433_, 0, v___x_1430_);
v___x_1432_ = v_reuseFailAlloc_1433_;
goto v_reusejp_1431_;
}
v_reusejp_1431_:
{
return v___x_1432_;
}
}
}
else
{
lean_object* v_a_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; 
v_a_1435_ = lean_ctor_get(v___x_1424_, 0);
lean_inc(v_a_1435_);
lean_dec_ref_known(v___x_1424_, 1);
v___x_1436_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_1437_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(v_json_1370_, v___x_1436_);
if (lean_obj_tag(v___x_1437_) == 0)
{
lean_object* v_a_1438_; lean_object* v___x_1440_; uint8_t v_isShared_1441_; uint8_t v_isSharedCheck_1447_; 
lean_dec(v_a_1435_);
lean_dec(v_a_1422_);
lean_dec(v_a_1409_);
lean_dec(v_a_1396_);
lean_dec(v_a_1383_);
v_a_1438_ = lean_ctor_get(v___x_1437_, 0);
v_isSharedCheck_1447_ = !lean_is_exclusive(v___x_1437_);
if (v_isSharedCheck_1447_ == 0)
{
v___x_1440_ = v___x_1437_;
v_isShared_1441_ = v_isSharedCheck_1447_;
goto v_resetjp_1439_;
}
else
{
lean_inc(v_a_1438_);
lean_dec(v___x_1437_);
v___x_1440_ = lean_box(0);
v_isShared_1441_ = v_isSharedCheck_1447_;
goto v_resetjp_1439_;
}
v_resetjp_1439_:
{
lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1445_; 
v___x_1442_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__24, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__24_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__24);
v___x_1443_ = lean_string_append(v___x_1442_, v_a_1438_);
lean_dec(v_a_1438_);
if (v_isShared_1441_ == 0)
{
lean_ctor_set(v___x_1440_, 0, v___x_1443_);
v___x_1445_ = v___x_1440_;
goto v_reusejp_1444_;
}
else
{
lean_object* v_reuseFailAlloc_1446_; 
v_reuseFailAlloc_1446_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1446_, 0, v___x_1443_);
v___x_1445_ = v_reuseFailAlloc_1446_;
goto v_reusejp_1444_;
}
v_reusejp_1444_:
{
return v___x_1445_;
}
}
}
else
{
lean_object* v_a_1448_; lean_object* v___x_1450_; uint8_t v_isShared_1451_; uint8_t v_isSharedCheck_1456_; 
v_a_1448_ = lean_ctor_get(v___x_1437_, 0);
v_isSharedCheck_1456_ = !lean_is_exclusive(v___x_1437_);
if (v_isSharedCheck_1456_ == 0)
{
v___x_1450_ = v___x_1437_;
v_isShared_1451_ = v_isSharedCheck_1456_;
goto v_resetjp_1449_;
}
else
{
lean_inc(v_a_1448_);
lean_dec(v___x_1437_);
v___x_1450_ = lean_box(0);
v_isShared_1451_ = v_isSharedCheck_1456_;
goto v_resetjp_1449_;
}
v_resetjp_1449_:
{
lean_object* v___x_1452_; lean_object* v___x_1454_; 
v___x_1452_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1452_, 0, v_a_1383_);
lean_ctor_set(v___x_1452_, 1, v_a_1396_);
lean_ctor_set(v___x_1452_, 2, v_a_1409_);
lean_ctor_set(v___x_1452_, 3, v_a_1422_);
lean_ctor_set(v___x_1452_, 4, v_a_1435_);
lean_ctor_set(v___x_1452_, 5, v_a_1448_);
if (v_isShared_1451_ == 0)
{
lean_ctor_set(v___x_1450_, 0, v___x_1452_);
v___x_1454_ = v___x_1450_;
goto v_reusejp_1453_;
}
else
{
lean_object* v_reuseFailAlloc_1455_; 
v_reuseFailAlloc_1455_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1455_, 0, v___x_1452_);
v___x_1454_ = v_reuseFailAlloc_1455_;
goto v_reusejp_1453_;
}
v_reusejp_1453_:
{
return v___x_1454_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__1_spec__2(size_t v_sz_1459_, size_t v_i_1460_, lean_object* v_bs_1461_){
_start:
{
uint8_t v___x_1462_; 
v___x_1462_ = lean_usize_dec_lt(v_i_1460_, v_sz_1459_);
if (v___x_1462_ == 0)
{
return v_bs_1461_;
}
else
{
lean_object* v_v_1463_; lean_object* v___x_1464_; lean_object* v_bs_x27_1465_; double v___x_1466_; lean_object* v___x_1467_; size_t v___x_1468_; size_t v___x_1469_; lean_object* v___x_1470_; 
v_v_1463_ = lean_array_uget(v_bs_1461_, v_i_1460_);
v___x_1464_ = lean_unsigned_to_nat(0u);
v_bs_x27_1465_ = lean_array_uset(v_bs_1461_, v_i_1460_, v___x_1464_);
v___x_1466_ = lean_unbox_float(v_v_1463_);
lean_dec(v_v_1463_);
v___x_1467_ = l_Lean_Float_toJson(v___x_1466_);
v___x_1468_ = ((size_t)1ULL);
v___x_1469_ = lean_usize_add(v_i_1460_, v___x_1468_);
v___x_1470_ = lean_array_uset(v_bs_x27_1465_, v_i_1460_, v___x_1467_);
v_i_1460_ = v___x_1469_;
v_bs_1461_ = v___x_1470_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__1_spec__2___boxed(lean_object* v_sz_1472_, lean_object* v_i_1473_, lean_object* v_bs_1474_){
_start:
{
size_t v_sz_boxed_1475_; size_t v_i_boxed_1476_; lean_object* v_res_1477_; 
v_sz_boxed_1475_ = lean_unbox_usize(v_sz_1472_);
lean_dec(v_sz_1472_);
v_i_boxed_1476_ = lean_unbox_usize(v_i_1473_);
lean_dec(v_i_1473_);
v_res_1477_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__1_spec__2(v_sz_boxed_1475_, v_i_boxed_1476_, v_bs_1474_);
return v_res_1477_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__1(lean_object* v_a_1478_){
_start:
{
size_t v_sz_1479_; size_t v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; 
v_sz_1479_ = lean_array_size(v_a_1478_);
v___x_1480_ = ((size_t)0ULL);
v___x_1481_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__1_spec__2(v_sz_1479_, v___x_1480_, v_a_1478_);
v___x_1482_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1482_, 0, v___x_1481_);
return v___x_1482_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__0_spec__0(size_t v_sz_1483_, size_t v_i_1484_, lean_object* v_bs_1485_){
_start:
{
uint8_t v___x_1486_; 
v___x_1486_ = lean_usize_dec_lt(v_i_1484_, v_sz_1483_);
if (v___x_1486_ == 0)
{
return v_bs_1485_;
}
else
{
lean_object* v_v_1487_; lean_object* v___x_1488_; lean_object* v_bs_x27_1489_; double v___x_1490_; lean_object* v___x_1491_; size_t v___x_1492_; size_t v___x_1493_; lean_object* v___x_1494_; 
v_v_1487_ = lean_array_uget(v_bs_1485_, v_i_1484_);
v___x_1488_ = lean_unsigned_to_nat(0u);
v_bs_x27_1489_ = lean_array_uset(v_bs_1485_, v_i_1484_, v___x_1488_);
v___x_1490_ = lean_unbox_float(v_v_1487_);
lean_dec(v_v_1487_);
v___x_1491_ = l_Lean_Float_toJson(v___x_1490_);
v___x_1492_ = ((size_t)1ULL);
v___x_1493_ = lean_usize_add(v_i_1484_, v___x_1492_);
v___x_1494_ = lean_array_uset(v_bs_x27_1489_, v_i_1484_, v___x_1491_);
v_i_1484_ = v___x_1493_;
v_bs_1485_ = v___x_1494_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__0_spec__0___boxed(lean_object* v_sz_1496_, lean_object* v_i_1497_, lean_object* v_bs_1498_){
_start:
{
size_t v_sz_boxed_1499_; size_t v_i_boxed_1500_; lean_object* v_res_1501_; 
v_sz_boxed_1499_ = lean_unbox_usize(v_sz_1496_);
lean_dec(v_sz_1496_);
v_i_boxed_1500_ = lean_unbox_usize(v_i_1497_);
lean_dec(v_i_1497_);
v_res_1501_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__0_spec__0(v_sz_boxed_1499_, v_i_boxed_1500_, v_bs_1498_);
return v_res_1501_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__0(lean_object* v_a_1502_){
_start:
{
size_t v_sz_1503_; size_t v___x_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; 
v_sz_1503_ = lean_array_size(v_a_1502_);
v___x_1504_ = ((size_t)0ULL);
v___x_1505_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__0_spec__0(v_sz_1503_, v___x_1504_, v_a_1502_);
v___x_1506_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1506_, 0, v___x_1505_);
return v___x_1506_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonSamplesTable_toJson(lean_object* v_x_1507_){
_start:
{
lean_object* v_stack_1508_; lean_object* v_time_1509_; lean_object* v_weight_1510_; lean_object* v_weightType_1511_; lean_object* v_threadCPUDelta_1512_; lean_object* v_length_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; 
v_stack_1508_ = lean_ctor_get(v_x_1507_, 0);
lean_inc_ref(v_stack_1508_);
v_time_1509_ = lean_ctor_get(v_x_1507_, 1);
lean_inc_ref(v_time_1509_);
v_weight_1510_ = lean_ctor_get(v_x_1507_, 2);
lean_inc_ref(v_weight_1510_);
v_weightType_1511_ = lean_ctor_get(v_x_1507_, 3);
lean_inc_ref(v_weightType_1511_);
v_threadCPUDelta_1512_ = lean_ctor_get(v_x_1507_, 4);
lean_inc_ref(v_threadCPUDelta_1512_);
v_length_1513_ = lean_ctor_get(v_x_1507_, 5);
lean_inc(v_length_1513_);
lean_dec_ref(v_x_1507_);
v___x_1514_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__0));
v___x_1515_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(v_stack_1508_);
v___x_1516_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1516_, 0, v___x_1514_);
lean_ctor_set(v___x_1516_, 1, v___x_1515_);
v___x_1517_ = lean_box(0);
v___x_1518_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1518_, 0, v___x_1516_);
lean_ctor_set(v___x_1518_, 1, v___x_1517_);
v___x_1519_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__0));
v___x_1520_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__0(v_time_1509_);
v___x_1521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1521_, 0, v___x_1519_);
lean_ctor_set(v___x_1521_, 1, v___x_1520_);
v___x_1522_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1522_, 0, v___x_1521_);
lean_ctor_set(v___x_1522_, 1, v___x_1517_);
v___x_1523_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__11));
v___x_1524_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__0(v_weight_1510_);
v___x_1525_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1525_, 0, v___x_1523_);
lean_ctor_set(v___x_1525_, 1, v___x_1524_);
v___x_1526_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1526_, 0, v___x_1525_);
lean_ctor_set(v___x_1526_, 1, v___x_1517_);
v___x_1527_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__16));
v___x_1528_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1528_, 0, v_weightType_1511_);
v___x_1529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1529_, 0, v___x_1527_);
lean_ctor_set(v___x_1529_, 1, v___x_1528_);
v___x_1530_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1530_, 0, v___x_1529_);
lean_ctor_set(v___x_1530_, 1, v___x_1517_);
v___x_1531_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__14));
v___x_1532_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__1(v_threadCPUDelta_1512_);
v___x_1533_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1533_, 0, v___x_1531_);
lean_ctor_set(v___x_1533_, 1, v___x_1532_);
v___x_1534_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1534_, 0, v___x_1533_);
lean_ctor_set(v___x_1534_, 1, v___x_1517_);
v___x_1535_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_1536_ = l_Lean_JsonNumber_fromNat(v_length_1513_);
v___x_1537_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1537_, 0, v___x_1536_);
v___x_1538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1538_, 0, v___x_1535_);
lean_ctor_set(v___x_1538_, 1, v___x_1537_);
v___x_1539_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1539_, 0, v___x_1538_);
lean_ctor_set(v___x_1539_, 1, v___x_1517_);
v___x_1540_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1540_, 0, v___x_1539_);
lean_ctor_set(v___x_1540_, 1, v___x_1517_);
v___x_1541_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1541_, 0, v___x_1534_);
lean_ctor_set(v___x_1541_, 1, v___x_1540_);
v___x_1542_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1542_, 0, v___x_1530_);
lean_ctor_set(v___x_1542_, 1, v___x_1541_);
v___x_1543_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1543_, 0, v___x_1526_);
lean_ctor_set(v___x_1543_, 1, v___x_1542_);
v___x_1544_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1544_, 0, v___x_1522_);
lean_ctor_set(v___x_1544_, 1, v___x_1543_);
v___x_1545_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1545_, 0, v___x_1518_);
lean_ctor_set(v___x_1545_, 1, v___x_1544_);
v___x_1546_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_1547_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_1545_, v___x_1546_);
v___x_1548_ = l_Lean_Json_mkObj(v___x_1547_);
lean_dec(v___x_1547_);
return v___x_1548_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0_spec__0_spec__1(size_t v_sz_1551_, size_t v_i_1552_, lean_object* v_bs_1553_){
_start:
{
uint8_t v___x_1554_; 
v___x_1554_ = lean_usize_dec_lt(v_i_1552_, v_sz_1551_);
if (v___x_1554_ == 0)
{
lean_object* v___x_1555_; 
v___x_1555_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1555_, 0, v_bs_1553_);
return v___x_1555_;
}
else
{
lean_object* v_v_1556_; lean_object* v___x_1557_; 
v_v_1556_ = lean_array_uget_borrowed(v_bs_1553_, v_i_1552_);
lean_inc(v_v_1556_);
v___x_1557_ = l_Lean_Json_getInt_x3f(v_v_1556_);
if (lean_obj_tag(v___x_1557_) == 0)
{
lean_object* v_a_1558_; lean_object* v___x_1560_; uint8_t v_isShared_1561_; uint8_t v_isSharedCheck_1565_; 
lean_dec_ref(v_bs_1553_);
v_a_1558_ = lean_ctor_get(v___x_1557_, 0);
v_isSharedCheck_1565_ = !lean_is_exclusive(v___x_1557_);
if (v_isSharedCheck_1565_ == 0)
{
v___x_1560_ = v___x_1557_;
v_isShared_1561_ = v_isSharedCheck_1565_;
goto v_resetjp_1559_;
}
else
{
lean_inc(v_a_1558_);
lean_dec(v___x_1557_);
v___x_1560_ = lean_box(0);
v_isShared_1561_ = v_isSharedCheck_1565_;
goto v_resetjp_1559_;
}
v_resetjp_1559_:
{
lean_object* v___x_1563_; 
if (v_isShared_1561_ == 0)
{
v___x_1563_ = v___x_1560_;
goto v_reusejp_1562_;
}
else
{
lean_object* v_reuseFailAlloc_1564_; 
v_reuseFailAlloc_1564_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1564_, 0, v_a_1558_);
v___x_1563_ = v_reuseFailAlloc_1564_;
goto v_reusejp_1562_;
}
v_reusejp_1562_:
{
return v___x_1563_;
}
}
}
else
{
lean_object* v_a_1566_; lean_object* v___x_1567_; lean_object* v_bs_x27_1568_; size_t v___x_1569_; size_t v___x_1570_; lean_object* v___x_1571_; 
v_a_1566_ = lean_ctor_get(v___x_1557_, 0);
lean_inc(v_a_1566_);
lean_dec_ref_known(v___x_1557_, 1);
v___x_1567_ = lean_unsigned_to_nat(0u);
v_bs_x27_1568_ = lean_array_uset(v_bs_1553_, v_i_1552_, v___x_1567_);
v___x_1569_ = ((size_t)1ULL);
v___x_1570_ = lean_usize_add(v_i_1552_, v___x_1569_);
v___x_1571_ = lean_array_uset(v_bs_x27_1568_, v_i_1552_, v_a_1566_);
v_i_1552_ = v___x_1570_;
v_bs_1553_ = v___x_1571_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0_spec__0_spec__1___boxed(lean_object* v_sz_1573_, lean_object* v_i_1574_, lean_object* v_bs_1575_){
_start:
{
size_t v_sz_boxed_1576_; size_t v_i_boxed_1577_; lean_object* v_res_1578_; 
v_sz_boxed_1576_ = lean_unbox_usize(v_sz_1573_);
lean_dec(v_sz_1573_);
v_i_boxed_1577_ = lean_unbox_usize(v_i_1574_);
lean_dec(v_i_1574_);
v_res_1578_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0_spec__0_spec__1(v_sz_boxed_1576_, v_i_boxed_1577_, v_bs_1575_);
return v_res_1578_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0_spec__0(lean_object* v_x_1579_){
_start:
{
if (lean_obj_tag(v_x_1579_) == 4)
{
lean_object* v_elems_1580_; size_t v_sz_1581_; size_t v___x_1582_; lean_object* v___x_1583_; 
v_elems_1580_ = lean_ctor_get(v_x_1579_, 0);
lean_inc_ref(v_elems_1580_);
lean_dec_ref_known(v_x_1579_, 1);
v_sz_1581_ = lean_array_size(v_elems_1580_);
v___x_1582_ = ((size_t)0ULL);
v___x_1583_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0_spec__0_spec__1(v_sz_1581_, v___x_1582_, v_elems_1580_);
return v___x_1583_;
}
else
{
lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; 
v___x_1584_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_1585_ = lean_unsigned_to_nat(80u);
v___x_1586_ = l_Lean_Json_pretty(v_x_1579_, v___x_1585_);
v___x_1587_ = lean_string_append(v___x_1584_, v___x_1586_);
lean_dec_ref(v___x_1586_);
v___x_1588_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_1589_ = lean_string_append(v___x_1587_, v___x_1588_);
v___x_1590_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1590_, 0, v___x_1589_);
return v___x_1590_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0(lean_object* v_j_1591_, lean_object* v_k_1592_){
_start:
{
lean_object* v___x_1593_; lean_object* v___x_1594_; 
v___x_1593_ = l_Lean_Json_getObjValD(v_j_1591_, v_k_1592_);
v___x_1594_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0_spec__0(v___x_1593_);
return v___x_1594_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0___boxed(lean_object* v_j_1595_, lean_object* v_k_1596_){
_start:
{
lean_object* v_res_1597_; 
v_res_1597_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0(v_j_1595_, v_k_1596_);
lean_dec_ref(v_k_1596_);
return v_res_1597_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__2(void){
_start:
{
uint8_t v___x_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; 
v___x_1603_ = 1;
v___x_1604_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__1));
v___x_1605_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1604_, v___x_1603_);
return v___x_1605_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3(void){
_start:
{
lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; 
v___x_1606_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_1607_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__2, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__2_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__2);
v___x_1608_ = lean_string_append(v___x_1607_, v___x_1606_);
return v___x_1608_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__4(void){
_start:
{
lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; 
v___x_1609_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9);
v___x_1610_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3);
v___x_1611_ = lean_string_append(v___x_1610_, v___x_1609_);
return v___x_1611_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__5(void){
_start:
{
lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; 
v___x_1612_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1613_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__4);
v___x_1614_ = lean_string_append(v___x_1613_, v___x_1612_);
return v___x_1614_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__8(void){
_start:
{
uint8_t v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; 
v___x_1618_ = 1;
v___x_1619_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__7));
v___x_1620_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1619_, v___x_1618_);
return v___x_1620_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__9(void){
_start:
{
lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; 
v___x_1621_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__8, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__8_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__8);
v___x_1622_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3);
v___x_1623_ = lean_string_append(v___x_1622_, v___x_1621_);
return v___x_1623_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__10(void){
_start:
{
lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; 
v___x_1624_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1625_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__9, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__9_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__9);
v___x_1626_ = lean_string_append(v___x_1625_, v___x_1624_);
return v___x_1626_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__13(void){
_start:
{
uint8_t v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; 
v___x_1630_ = 1;
v___x_1631_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__12));
v___x_1632_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1631_, v___x_1630_);
return v___x_1632_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__14(void){
_start:
{
lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; 
v___x_1633_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__13, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__13_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__13);
v___x_1634_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3);
v___x_1635_ = lean_string_append(v___x_1634_, v___x_1633_);
return v___x_1635_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__15(void){
_start:
{
lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; 
v___x_1636_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1637_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__14, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__14_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__14);
v___x_1638_ = lean_string_append(v___x_1637_, v___x_1636_);
return v___x_1638_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__18(void){
_start:
{
uint8_t v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; 
v___x_1642_ = 1;
v___x_1643_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__17));
v___x_1644_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1643_, v___x_1642_);
return v___x_1644_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__19(void){
_start:
{
lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; 
v___x_1645_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__18, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__18_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__18);
v___x_1646_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3);
v___x_1647_ = lean_string_append(v___x_1646_, v___x_1645_);
return v___x_1647_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__20(void){
_start:
{
lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; 
v___x_1648_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1649_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__19, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__19_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__19);
v___x_1650_ = lean_string_append(v___x_1649_, v___x_1648_);
return v___x_1650_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__23(void){
_start:
{
uint8_t v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; 
v___x_1654_ = 1;
v___x_1655_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__22));
v___x_1656_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1655_, v___x_1654_);
return v___x_1656_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__24(void){
_start:
{
lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; 
v___x_1657_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__23, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__23_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__23);
v___x_1658_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3);
v___x_1659_ = lean_string_append(v___x_1658_, v___x_1657_);
return v___x_1659_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__25(void){
_start:
{
lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; 
v___x_1660_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1661_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__24, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__24_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__24);
v___x_1662_ = lean_string_append(v___x_1661_, v___x_1660_);
return v___x_1662_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__28(void){
_start:
{
uint8_t v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; 
v___x_1666_ = 1;
v___x_1667_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__27));
v___x_1668_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1667_, v___x_1666_);
return v___x_1668_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__29(void){
_start:
{
lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; 
v___x_1669_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__28, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__28_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__28);
v___x_1670_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3);
v___x_1671_ = lean_string_append(v___x_1670_, v___x_1669_);
return v___x_1671_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__30(void){
_start:
{
lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; 
v___x_1672_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1673_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__29, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__29_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__29);
v___x_1674_ = lean_string_append(v___x_1673_, v___x_1672_);
return v___x_1674_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__33(void){
_start:
{
uint8_t v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; 
v___x_1678_ = 1;
v___x_1679_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__32));
v___x_1680_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1679_, v___x_1678_);
return v___x_1680_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__34(void){
_start:
{
lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; 
v___x_1681_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__33, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__33_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__33);
v___x_1682_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3);
v___x_1683_ = lean_string_append(v___x_1682_, v___x_1681_);
return v___x_1683_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__35(void){
_start:
{
lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; 
v___x_1684_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1685_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__34, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__34_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__34);
v___x_1686_ = lean_string_append(v___x_1685_, v___x_1684_);
return v___x_1686_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__36(void){
_start:
{
lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; 
v___x_1687_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26);
v___x_1688_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3);
v___x_1689_ = lean_string_append(v___x_1688_, v___x_1687_);
return v___x_1689_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__37(void){
_start:
{
lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; 
v___x_1690_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1691_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__36, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__36_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__36);
v___x_1692_ = lean_string_append(v___x_1691_, v___x_1690_);
return v___x_1692_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson(lean_object* v_json_1693_){
_start:
{
lean_object* v___x_1694_; lean_object* v___x_1695_; 
v___x_1694_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0));
lean_inc(v_json_1693_);
v___x_1695_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(v_json_1693_, v___x_1694_);
if (lean_obj_tag(v___x_1695_) == 0)
{
lean_object* v_a_1696_; lean_object* v___x_1698_; uint8_t v_isShared_1699_; uint8_t v_isSharedCheck_1705_; 
lean_dec(v_json_1693_);
v_a_1696_ = lean_ctor_get(v___x_1695_, 0);
v_isSharedCheck_1705_ = !lean_is_exclusive(v___x_1695_);
if (v_isSharedCheck_1705_ == 0)
{
v___x_1698_ = v___x_1695_;
v_isShared_1699_ = v_isSharedCheck_1705_;
goto v_resetjp_1697_;
}
else
{
lean_inc(v_a_1696_);
lean_dec(v___x_1695_);
v___x_1698_ = lean_box(0);
v_isShared_1699_ = v_isSharedCheck_1705_;
goto v_resetjp_1697_;
}
v_resetjp_1697_:
{
lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1703_; 
v___x_1700_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__5, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__5_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__5);
v___x_1701_ = lean_string_append(v___x_1700_, v_a_1696_);
lean_dec(v_a_1696_);
if (v_isShared_1699_ == 0)
{
lean_ctor_set(v___x_1698_, 0, v___x_1701_);
v___x_1703_ = v___x_1698_;
goto v_reusejp_1702_;
}
else
{
lean_object* v_reuseFailAlloc_1704_; 
v_reuseFailAlloc_1704_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1704_, 0, v___x_1701_);
v___x_1703_ = v_reuseFailAlloc_1704_;
goto v_reusejp_1702_;
}
v_reusejp_1702_:
{
return v___x_1703_;
}
}
}
else
{
lean_object* v_a_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; 
v_a_1706_ = lean_ctor_get(v___x_1695_, 0);
lean_inc(v_a_1706_);
lean_dec_ref_known(v___x_1695_, 1);
v___x_1707_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__6));
lean_inc(v_json_1693_);
v___x_1708_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(v_json_1693_, v___x_1707_);
if (lean_obj_tag(v___x_1708_) == 0)
{
lean_object* v_a_1709_; lean_object* v___x_1711_; uint8_t v_isShared_1712_; uint8_t v_isSharedCheck_1718_; 
lean_dec(v_a_1706_);
lean_dec(v_json_1693_);
v_a_1709_ = lean_ctor_get(v___x_1708_, 0);
v_isSharedCheck_1718_ = !lean_is_exclusive(v___x_1708_);
if (v_isSharedCheck_1718_ == 0)
{
v___x_1711_ = v___x_1708_;
v_isShared_1712_ = v_isSharedCheck_1718_;
goto v_resetjp_1710_;
}
else
{
lean_inc(v_a_1709_);
lean_dec(v___x_1708_);
v___x_1711_ = lean_box(0);
v_isShared_1712_ = v_isSharedCheck_1718_;
goto v_resetjp_1710_;
}
v_resetjp_1710_:
{
lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1716_; 
v___x_1713_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__10, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__10_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__10);
v___x_1714_ = lean_string_append(v___x_1713_, v_a_1709_);
lean_dec(v_a_1709_);
if (v_isShared_1712_ == 0)
{
lean_ctor_set(v___x_1711_, 0, v___x_1714_);
v___x_1716_ = v___x_1711_;
goto v_reusejp_1715_;
}
else
{
lean_object* v_reuseFailAlloc_1717_; 
v_reuseFailAlloc_1717_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1717_, 0, v___x_1714_);
v___x_1716_ = v_reuseFailAlloc_1717_;
goto v_reusejp_1715_;
}
v_reusejp_1715_:
{
return v___x_1716_;
}
}
}
else
{
lean_object* v_a_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; 
v_a_1719_ = lean_ctor_get(v___x_1708_, 0);
lean_inc(v_a_1719_);
lean_dec_ref_known(v___x_1708_, 1);
v___x_1720_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__11));
lean_inc(v_json_1693_);
v___x_1721_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(v_json_1693_, v___x_1720_);
if (lean_obj_tag(v___x_1721_) == 0)
{
lean_object* v_a_1722_; lean_object* v___x_1724_; uint8_t v_isShared_1725_; uint8_t v_isSharedCheck_1731_; 
lean_dec(v_a_1719_);
lean_dec(v_a_1706_);
lean_dec(v_json_1693_);
v_a_1722_ = lean_ctor_get(v___x_1721_, 0);
v_isSharedCheck_1731_ = !lean_is_exclusive(v___x_1721_);
if (v_isSharedCheck_1731_ == 0)
{
v___x_1724_ = v___x_1721_;
v_isShared_1725_ = v_isSharedCheck_1731_;
goto v_resetjp_1723_;
}
else
{
lean_inc(v_a_1722_);
lean_dec(v___x_1721_);
v___x_1724_ = lean_box(0);
v_isShared_1725_ = v_isSharedCheck_1731_;
goto v_resetjp_1723_;
}
v_resetjp_1723_:
{
lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1729_; 
v___x_1726_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__15, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__15_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__15);
v___x_1727_ = lean_string_append(v___x_1726_, v_a_1722_);
lean_dec(v_a_1722_);
if (v_isShared_1725_ == 0)
{
lean_ctor_set(v___x_1724_, 0, v___x_1727_);
v___x_1729_ = v___x_1724_;
goto v_reusejp_1728_;
}
else
{
lean_object* v_reuseFailAlloc_1730_; 
v_reuseFailAlloc_1730_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1730_, 0, v___x_1727_);
v___x_1729_ = v_reuseFailAlloc_1730_;
goto v_reusejp_1728_;
}
v_reusejp_1728_:
{
return v___x_1729_;
}
}
}
else
{
lean_object* v_a_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; 
v_a_1732_ = lean_ctor_get(v___x_1721_, 0);
lean_inc(v_a_1732_);
lean_dec_ref_known(v___x_1721_, 1);
v___x_1733_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__16));
lean_inc(v_json_1693_);
v___x_1734_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0(v_json_1693_, v___x_1733_);
if (lean_obj_tag(v___x_1734_) == 0)
{
lean_object* v_a_1735_; lean_object* v___x_1737_; uint8_t v_isShared_1738_; uint8_t v_isSharedCheck_1744_; 
lean_dec(v_a_1732_);
lean_dec(v_a_1719_);
lean_dec(v_a_1706_);
lean_dec(v_json_1693_);
v_a_1735_ = lean_ctor_get(v___x_1734_, 0);
v_isSharedCheck_1744_ = !lean_is_exclusive(v___x_1734_);
if (v_isSharedCheck_1744_ == 0)
{
v___x_1737_ = v___x_1734_;
v_isShared_1738_ = v_isSharedCheck_1744_;
goto v_resetjp_1736_;
}
else
{
lean_inc(v_a_1735_);
lean_dec(v___x_1734_);
v___x_1737_ = lean_box(0);
v_isShared_1738_ = v_isSharedCheck_1744_;
goto v_resetjp_1736_;
}
v_resetjp_1736_:
{
lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1742_; 
v___x_1739_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__20, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__20_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__20);
v___x_1740_ = lean_string_append(v___x_1739_, v_a_1735_);
lean_dec(v_a_1735_);
if (v_isShared_1738_ == 0)
{
lean_ctor_set(v___x_1737_, 0, v___x_1740_);
v___x_1742_ = v___x_1737_;
goto v_reusejp_1741_;
}
else
{
lean_object* v_reuseFailAlloc_1743_; 
v_reuseFailAlloc_1743_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1743_, 0, v___x_1740_);
v___x_1742_ = v_reuseFailAlloc_1743_;
goto v_reusejp_1741_;
}
v_reusejp_1741_:
{
return v___x_1742_;
}
}
}
else
{
lean_object* v_a_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; 
v_a_1745_ = lean_ctor_get(v___x_1734_, 0);
lean_inc(v_a_1745_);
lean_dec_ref_known(v___x_1734_, 1);
v___x_1746_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__21));
lean_inc(v_json_1693_);
v___x_1747_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(v_json_1693_, v___x_1746_);
if (lean_obj_tag(v___x_1747_) == 0)
{
lean_object* v_a_1748_; lean_object* v___x_1750_; uint8_t v_isShared_1751_; uint8_t v_isSharedCheck_1757_; 
lean_dec(v_a_1745_);
lean_dec(v_a_1732_);
lean_dec(v_a_1719_);
lean_dec(v_a_1706_);
lean_dec(v_json_1693_);
v_a_1748_ = lean_ctor_get(v___x_1747_, 0);
v_isSharedCheck_1757_ = !lean_is_exclusive(v___x_1747_);
if (v_isSharedCheck_1757_ == 0)
{
v___x_1750_ = v___x_1747_;
v_isShared_1751_ = v_isSharedCheck_1757_;
goto v_resetjp_1749_;
}
else
{
lean_inc(v_a_1748_);
lean_dec(v___x_1747_);
v___x_1750_ = lean_box(0);
v_isShared_1751_ = v_isSharedCheck_1757_;
goto v_resetjp_1749_;
}
v_resetjp_1749_:
{
lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1755_; 
v___x_1752_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__25, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__25_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__25);
v___x_1753_ = lean_string_append(v___x_1752_, v_a_1748_);
lean_dec(v_a_1748_);
if (v_isShared_1751_ == 0)
{
lean_ctor_set(v___x_1750_, 0, v___x_1753_);
v___x_1755_ = v___x_1750_;
goto v_reusejp_1754_;
}
else
{
lean_object* v_reuseFailAlloc_1756_; 
v_reuseFailAlloc_1756_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1756_, 0, v___x_1753_);
v___x_1755_ = v_reuseFailAlloc_1756_;
goto v_reusejp_1754_;
}
v_reusejp_1754_:
{
return v___x_1755_;
}
}
}
else
{
lean_object* v_a_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; 
v_a_1758_ = lean_ctor_get(v___x_1747_, 0);
lean_inc(v_a_1758_);
lean_dec_ref_known(v___x_1747_, 1);
v___x_1759_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__26));
lean_inc(v_json_1693_);
v___x_1760_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(v_json_1693_, v___x_1759_);
if (lean_obj_tag(v___x_1760_) == 0)
{
lean_object* v_a_1761_; lean_object* v___x_1763_; uint8_t v_isShared_1764_; uint8_t v_isSharedCheck_1770_; 
lean_dec(v_a_1758_);
lean_dec(v_a_1745_);
lean_dec(v_a_1732_);
lean_dec(v_a_1719_);
lean_dec(v_a_1706_);
lean_dec(v_json_1693_);
v_a_1761_ = lean_ctor_get(v___x_1760_, 0);
v_isSharedCheck_1770_ = !lean_is_exclusive(v___x_1760_);
if (v_isSharedCheck_1770_ == 0)
{
v___x_1763_ = v___x_1760_;
v_isShared_1764_ = v_isSharedCheck_1770_;
goto v_resetjp_1762_;
}
else
{
lean_inc(v_a_1761_);
lean_dec(v___x_1760_);
v___x_1763_ = lean_box(0);
v_isShared_1764_ = v_isSharedCheck_1770_;
goto v_resetjp_1762_;
}
v_resetjp_1762_:
{
lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1768_; 
v___x_1765_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__30, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__30_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__30);
v___x_1766_ = lean_string_append(v___x_1765_, v_a_1761_);
lean_dec(v_a_1761_);
if (v_isShared_1764_ == 0)
{
lean_ctor_set(v___x_1763_, 0, v___x_1766_);
v___x_1768_ = v___x_1763_;
goto v_reusejp_1767_;
}
else
{
lean_object* v_reuseFailAlloc_1769_; 
v_reuseFailAlloc_1769_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1769_, 0, v___x_1766_);
v___x_1768_ = v_reuseFailAlloc_1769_;
goto v_reusejp_1767_;
}
v_reusejp_1767_:
{
return v___x_1768_;
}
}
}
else
{
lean_object* v_a_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; 
v_a_1771_ = lean_ctor_get(v___x_1760_, 0);
lean_inc(v_a_1771_);
lean_dec_ref_known(v___x_1760_, 1);
v___x_1772_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__31));
lean_inc(v_json_1693_);
v___x_1773_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(v_json_1693_, v___x_1772_);
if (lean_obj_tag(v___x_1773_) == 0)
{
lean_object* v_a_1774_; lean_object* v___x_1776_; uint8_t v_isShared_1777_; uint8_t v_isSharedCheck_1783_; 
lean_dec(v_a_1771_);
lean_dec(v_a_1758_);
lean_dec(v_a_1745_);
lean_dec(v_a_1732_);
lean_dec(v_a_1719_);
lean_dec(v_a_1706_);
lean_dec(v_json_1693_);
v_a_1774_ = lean_ctor_get(v___x_1773_, 0);
v_isSharedCheck_1783_ = !lean_is_exclusive(v___x_1773_);
if (v_isSharedCheck_1783_ == 0)
{
v___x_1776_ = v___x_1773_;
v_isShared_1777_ = v_isSharedCheck_1783_;
goto v_resetjp_1775_;
}
else
{
lean_inc(v_a_1774_);
lean_dec(v___x_1773_);
v___x_1776_ = lean_box(0);
v_isShared_1777_ = v_isSharedCheck_1783_;
goto v_resetjp_1775_;
}
v_resetjp_1775_:
{
lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1781_; 
v___x_1778_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__35, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__35_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__35);
v___x_1779_ = lean_string_append(v___x_1778_, v_a_1774_);
lean_dec(v_a_1774_);
if (v_isShared_1777_ == 0)
{
lean_ctor_set(v___x_1776_, 0, v___x_1779_);
v___x_1781_ = v___x_1776_;
goto v_reusejp_1780_;
}
else
{
lean_object* v_reuseFailAlloc_1782_; 
v_reuseFailAlloc_1782_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1782_, 0, v___x_1779_);
v___x_1781_ = v_reuseFailAlloc_1782_;
goto v_reusejp_1780_;
}
v_reusejp_1780_:
{
return v___x_1781_;
}
}
}
else
{
lean_object* v_a_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; 
v_a_1784_ = lean_ctor_get(v___x_1773_, 0);
lean_inc(v_a_1784_);
lean_dec_ref_known(v___x_1773_, 1);
v___x_1785_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_1786_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(v_json_1693_, v___x_1785_);
if (lean_obj_tag(v___x_1786_) == 0)
{
lean_object* v_a_1787_; lean_object* v___x_1789_; uint8_t v_isShared_1790_; uint8_t v_isSharedCheck_1796_; 
lean_dec(v_a_1784_);
lean_dec(v_a_1771_);
lean_dec(v_a_1758_);
lean_dec(v_a_1745_);
lean_dec(v_a_1732_);
lean_dec(v_a_1719_);
lean_dec(v_a_1706_);
v_a_1787_ = lean_ctor_get(v___x_1786_, 0);
v_isSharedCheck_1796_ = !lean_is_exclusive(v___x_1786_);
if (v_isSharedCheck_1796_ == 0)
{
v___x_1789_ = v___x_1786_;
v_isShared_1790_ = v_isSharedCheck_1796_;
goto v_resetjp_1788_;
}
else
{
lean_inc(v_a_1787_);
lean_dec(v___x_1786_);
v___x_1789_ = lean_box(0);
v_isShared_1790_ = v_isSharedCheck_1796_;
goto v_resetjp_1788_;
}
v_resetjp_1788_:
{
lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1794_; 
v___x_1791_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__37, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__37_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__37);
v___x_1792_ = lean_string_append(v___x_1791_, v_a_1787_);
lean_dec(v_a_1787_);
if (v_isShared_1790_ == 0)
{
lean_ctor_set(v___x_1789_, 0, v___x_1792_);
v___x_1794_ = v___x_1789_;
goto v_reusejp_1793_;
}
else
{
lean_object* v_reuseFailAlloc_1795_; 
v_reuseFailAlloc_1795_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1795_, 0, v___x_1792_);
v___x_1794_ = v_reuseFailAlloc_1795_;
goto v_reusejp_1793_;
}
v_reusejp_1793_:
{
return v___x_1794_;
}
}
}
else
{
lean_object* v_a_1797_; lean_object* v___x_1799_; uint8_t v_isShared_1800_; uint8_t v_isSharedCheck_1805_; 
v_a_1797_ = lean_ctor_get(v___x_1786_, 0);
v_isSharedCheck_1805_ = !lean_is_exclusive(v___x_1786_);
if (v_isSharedCheck_1805_ == 0)
{
v___x_1799_ = v___x_1786_;
v_isShared_1800_ = v_isSharedCheck_1805_;
goto v_resetjp_1798_;
}
else
{
lean_inc(v_a_1797_);
lean_dec(v___x_1786_);
v___x_1799_ = lean_box(0);
v_isShared_1800_ = v_isSharedCheck_1805_;
goto v_resetjp_1798_;
}
v_resetjp_1798_:
{
lean_object* v___x_1801_; lean_object* v___x_1803_; 
v___x_1801_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_1801_, 0, v_a_1706_);
lean_ctor_set(v___x_1801_, 1, v_a_1719_);
lean_ctor_set(v___x_1801_, 2, v_a_1732_);
lean_ctor_set(v___x_1801_, 3, v_a_1745_);
lean_ctor_set(v___x_1801_, 4, v_a_1758_);
lean_ctor_set(v___x_1801_, 5, v_a_1771_);
lean_ctor_set(v___x_1801_, 6, v_a_1784_);
lean_ctor_set(v___x_1801_, 7, v_a_1797_);
if (v_isShared_1800_ == 0)
{
lean_ctor_set(v___x_1799_, 0, v___x_1801_);
v___x_1803_ = v___x_1799_;
goto v_reusejp_1802_;
}
else
{
lean_object* v_reuseFailAlloc_1804_; 
v_reuseFailAlloc_1804_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1804_, 0, v___x_1801_);
v___x_1803_ = v_reuseFailAlloc_1804_;
goto v_reusejp_1802_;
}
v_reusejp_1802_:
{
return v___x_1803_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFuncTable_toJson_spec__0_spec__0(size_t v_sz_1808_, size_t v_i_1809_, lean_object* v_bs_1810_){
_start:
{
uint8_t v___x_1811_; 
v___x_1811_ = lean_usize_dec_lt(v_i_1809_, v_sz_1808_);
if (v___x_1811_ == 0)
{
return v_bs_1810_;
}
else
{
lean_object* v_v_1812_; lean_object* v___x_1813_; lean_object* v_bs_x27_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; size_t v___x_1817_; size_t v___x_1818_; lean_object* v___x_1819_; 
v_v_1812_ = lean_array_uget(v_bs_1810_, v_i_1809_);
v___x_1813_ = lean_unsigned_to_nat(0u);
v_bs_x27_1814_ = lean_array_uset(v_bs_1810_, v_i_1809_, v___x_1813_);
v___x_1815_ = l_Lean_JsonNumber_fromInt(v_v_1812_);
v___x_1816_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1816_, 0, v___x_1815_);
v___x_1817_ = ((size_t)1ULL);
v___x_1818_ = lean_usize_add(v_i_1809_, v___x_1817_);
v___x_1819_ = lean_array_uset(v_bs_x27_1814_, v_i_1809_, v___x_1816_);
v_i_1809_ = v___x_1818_;
v_bs_1810_ = v___x_1819_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFuncTable_toJson_spec__0_spec__0___boxed(lean_object* v_sz_1821_, lean_object* v_i_1822_, lean_object* v_bs_1823_){
_start:
{
size_t v_sz_boxed_1824_; size_t v_i_boxed_1825_; lean_object* v_res_1826_; 
v_sz_boxed_1824_ = lean_unbox_usize(v_sz_1821_);
lean_dec(v_sz_1821_);
v_i_boxed_1825_ = lean_unbox_usize(v_i_1822_);
lean_dec(v_i_1822_);
v_res_1826_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFuncTable_toJson_spec__0_spec__0(v_sz_boxed_1824_, v_i_boxed_1825_, v_bs_1823_);
return v_res_1826_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonFuncTable_toJson_spec__0(lean_object* v_a_1827_){
_start:
{
size_t v_sz_1828_; size_t v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; 
v_sz_1828_ = lean_array_size(v_a_1827_);
v___x_1829_ = ((size_t)0ULL);
v___x_1830_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFuncTable_toJson_spec__0_spec__0(v_sz_1828_, v___x_1829_, v_a_1827_);
v___x_1831_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1831_, 0, v___x_1830_);
return v___x_1831_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonFuncTable_toJson(lean_object* v_x_1832_){
_start:
{
lean_object* v_name_1833_; lean_object* v_isJS_1834_; lean_object* v_relevantForJS_1835_; lean_object* v_resource_1836_; lean_object* v_fileName_1837_; lean_object* v_lineNumber_1838_; lean_object* v_columnNumber_1839_; lean_object* v_length_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; 
v_name_1833_ = lean_ctor_get(v_x_1832_, 0);
lean_inc_ref(v_name_1833_);
v_isJS_1834_ = lean_ctor_get(v_x_1832_, 1);
lean_inc_ref(v_isJS_1834_);
v_relevantForJS_1835_ = lean_ctor_get(v_x_1832_, 2);
lean_inc_ref(v_relevantForJS_1835_);
v_resource_1836_ = lean_ctor_get(v_x_1832_, 3);
lean_inc_ref(v_resource_1836_);
v_fileName_1837_ = lean_ctor_get(v_x_1832_, 4);
lean_inc_ref(v_fileName_1837_);
v_lineNumber_1838_ = lean_ctor_get(v_x_1832_, 5);
lean_inc_ref(v_lineNumber_1838_);
v_columnNumber_1839_ = lean_ctor_get(v_x_1832_, 6);
lean_inc_ref(v_columnNumber_1839_);
v_length_1840_ = lean_ctor_get(v_x_1832_, 7);
lean_inc(v_length_1840_);
lean_dec_ref(v_x_1832_);
v___x_1841_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0));
v___x_1842_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(v_name_1833_);
v___x_1843_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1843_, 0, v___x_1841_);
lean_ctor_set(v___x_1843_, 1, v___x_1842_);
v___x_1844_ = lean_box(0);
v___x_1845_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1845_, 0, v___x_1843_);
lean_ctor_set(v___x_1845_, 1, v___x_1844_);
v___x_1846_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__6));
v___x_1847_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1(v_isJS_1834_);
v___x_1848_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1848_, 0, v___x_1846_);
lean_ctor_set(v___x_1848_, 1, v___x_1847_);
v___x_1849_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1849_, 0, v___x_1848_);
lean_ctor_set(v___x_1849_, 1, v___x_1844_);
v___x_1850_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__11));
v___x_1851_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1(v_relevantForJS_1835_);
v___x_1852_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1852_, 0, v___x_1850_);
lean_ctor_set(v___x_1852_, 1, v___x_1851_);
v___x_1853_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1853_, 0, v___x_1852_);
lean_ctor_set(v___x_1853_, 1, v___x_1844_);
v___x_1854_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__16));
v___x_1855_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonFuncTable_toJson_spec__0(v_resource_1836_);
v___x_1856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1856_, 0, v___x_1854_);
lean_ctor_set(v___x_1856_, 1, v___x_1855_);
v___x_1857_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1857_, 0, v___x_1856_);
lean_ctor_set(v___x_1857_, 1, v___x_1844_);
v___x_1858_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__21));
v___x_1859_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(v_fileName_1837_);
v___x_1860_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1860_, 0, v___x_1858_);
lean_ctor_set(v___x_1860_, 1, v___x_1859_);
v___x_1861_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1861_, 0, v___x_1860_);
lean_ctor_set(v___x_1861_, 1, v___x_1844_);
v___x_1862_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__26));
v___x_1863_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(v_lineNumber_1838_);
v___x_1864_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1864_, 0, v___x_1862_);
lean_ctor_set(v___x_1864_, 1, v___x_1863_);
v___x_1865_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1865_, 0, v___x_1864_);
lean_ctor_set(v___x_1865_, 1, v___x_1844_);
v___x_1866_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__31));
v___x_1867_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(v_columnNumber_1839_);
v___x_1868_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1868_, 0, v___x_1866_);
lean_ctor_set(v___x_1868_, 1, v___x_1867_);
v___x_1869_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1869_, 0, v___x_1868_);
lean_ctor_set(v___x_1869_, 1, v___x_1844_);
v___x_1870_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_1871_ = l_Lean_JsonNumber_fromNat(v_length_1840_);
v___x_1872_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1872_, 0, v___x_1871_);
v___x_1873_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1873_, 0, v___x_1870_);
lean_ctor_set(v___x_1873_, 1, v___x_1872_);
v___x_1874_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1874_, 0, v___x_1873_);
lean_ctor_set(v___x_1874_, 1, v___x_1844_);
v___x_1875_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1875_, 0, v___x_1874_);
lean_ctor_set(v___x_1875_, 1, v___x_1844_);
v___x_1876_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1876_, 0, v___x_1869_);
lean_ctor_set(v___x_1876_, 1, v___x_1875_);
v___x_1877_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1877_, 0, v___x_1865_);
lean_ctor_set(v___x_1877_, 1, v___x_1876_);
v___x_1878_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1878_, 0, v___x_1861_);
lean_ctor_set(v___x_1878_, 1, v___x_1877_);
v___x_1879_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1879_, 0, v___x_1857_);
lean_ctor_set(v___x_1879_, 1, v___x_1878_);
v___x_1880_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1880_, 0, v___x_1853_);
lean_ctor_set(v___x_1880_, 1, v___x_1879_);
v___x_1881_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1881_, 0, v___x_1849_);
lean_ctor_set(v___x_1881_, 1, v___x_1880_);
v___x_1882_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1882_, 0, v___x_1845_);
lean_ctor_set(v___x_1882_, 1, v___x_1881_);
v___x_1883_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_1884_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_1882_, v___x_1883_);
v___x_1885_ = l_Lean_Json_mkObj(v___x_1884_);
lean_dec(v___x_1884_);
return v___x_1885_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__1(lean_object* v_x_1890_){
_start:
{
lean_object* v_j_1892_; 
if (lean_obj_tag(v_x_1890_) == 0)
{
lean_object* v___x_1895_; 
v___x_1895_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__1___closed__0));
return v___x_1895_;
}
else
{
v_j_1892_ = v_x_1890_;
goto v___jp_1891_;
}
v___jp_1891_:
{
lean_object* v___x_1893_; lean_object* v___x_1894_; 
v___x_1893_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1893_, 0, v_j_1892_);
v___x_1894_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1894_, 0, v___x_1893_);
return v___x_1894_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__2(size_t v_sz_1896_, size_t v_i_1897_, lean_object* v_bs_1898_){
_start:
{
uint8_t v___x_1899_; 
v___x_1899_ = lean_usize_dec_lt(v_i_1897_, v_sz_1896_);
if (v___x_1899_ == 0)
{
lean_object* v___x_1900_; 
v___x_1900_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1900_, 0, v_bs_1898_);
return v___x_1900_;
}
else
{
lean_object* v_v_1901_; lean_object* v___x_1902_; 
v_v_1901_ = lean_array_uget_borrowed(v_bs_1898_, v_i_1897_);
lean_inc(v_v_1901_);
v___x_1902_ = l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__1(v_v_1901_);
if (lean_obj_tag(v___x_1902_) == 0)
{
lean_object* v_a_1903_; lean_object* v___x_1905_; uint8_t v_isShared_1906_; uint8_t v_isSharedCheck_1910_; 
lean_dec_ref(v_bs_1898_);
v_a_1903_ = lean_ctor_get(v___x_1902_, 0);
v_isSharedCheck_1910_ = !lean_is_exclusive(v___x_1902_);
if (v_isSharedCheck_1910_ == 0)
{
v___x_1905_ = v___x_1902_;
v_isShared_1906_ = v_isSharedCheck_1910_;
goto v_resetjp_1904_;
}
else
{
lean_inc(v_a_1903_);
lean_dec(v___x_1902_);
v___x_1905_ = lean_box(0);
v_isShared_1906_ = v_isSharedCheck_1910_;
goto v_resetjp_1904_;
}
v_resetjp_1904_:
{
lean_object* v___x_1908_; 
if (v_isShared_1906_ == 0)
{
v___x_1908_ = v___x_1905_;
goto v_reusejp_1907_;
}
else
{
lean_object* v_reuseFailAlloc_1909_; 
v_reuseFailAlloc_1909_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1909_, 0, v_a_1903_);
v___x_1908_ = v_reuseFailAlloc_1909_;
goto v_reusejp_1907_;
}
v_reusejp_1907_:
{
return v___x_1908_;
}
}
}
else
{
lean_object* v_a_1911_; lean_object* v___x_1912_; lean_object* v_bs_x27_1913_; size_t v___x_1914_; size_t v___x_1915_; lean_object* v___x_1916_; 
v_a_1911_ = lean_ctor_get(v___x_1902_, 0);
lean_inc(v_a_1911_);
lean_dec_ref_known(v___x_1902_, 1);
v___x_1912_ = lean_unsigned_to_nat(0u);
v_bs_x27_1913_ = lean_array_uset(v_bs_1898_, v_i_1897_, v___x_1912_);
v___x_1914_ = ((size_t)1ULL);
v___x_1915_ = lean_usize_add(v_i_1897_, v___x_1914_);
v___x_1916_ = lean_array_uset(v_bs_x27_1913_, v_i_1897_, v_a_1911_);
v_i_1897_ = v___x_1915_;
v_bs_1898_ = v___x_1916_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__2___boxed(lean_object* v_sz_1918_, lean_object* v_i_1919_, lean_object* v_bs_1920_){
_start:
{
size_t v_sz_boxed_1921_; size_t v_i_boxed_1922_; lean_object* v_res_1923_; 
v_sz_boxed_1921_ = lean_unbox_usize(v_sz_1918_);
lean_dec(v_sz_1918_);
v_i_boxed_1922_ = lean_unbox_usize(v_i_1919_);
lean_dec(v_i_1919_);
v_res_1923_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__2(v_sz_boxed_1921_, v_i_boxed_1922_, v_bs_1920_);
return v_res_1923_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0(lean_object* v_x_1924_){
_start:
{
if (lean_obj_tag(v_x_1924_) == 4)
{
lean_object* v_elems_1925_; size_t v_sz_1926_; size_t v___x_1927_; lean_object* v___x_1928_; 
v_elems_1925_ = lean_ctor_get(v_x_1924_, 0);
lean_inc_ref(v_elems_1925_);
lean_dec_ref_known(v_x_1924_, 1);
v_sz_1926_ = lean_array_size(v_elems_1925_);
v___x_1927_ = ((size_t)0ULL);
v___x_1928_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__2(v_sz_1926_, v___x_1927_, v_elems_1925_);
return v___x_1928_;
}
else
{
lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; 
v___x_1929_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_1930_ = lean_unsigned_to_nat(80u);
v___x_1931_ = l_Lean_Json_pretty(v_x_1924_, v___x_1930_);
v___x_1932_ = lean_string_append(v___x_1929_, v___x_1931_);
lean_dec_ref(v___x_1931_);
v___x_1933_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_1934_ = lean_string_append(v___x_1932_, v___x_1933_);
v___x_1935_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1935_, 0, v___x_1934_);
return v___x_1935_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0(lean_object* v_j_1936_, lean_object* v_k_1937_){
_start:
{
lean_object* v___x_1938_; lean_object* v___x_1939_; 
v___x_1938_ = l_Lean_Json_getObjValD(v_j_1936_, v_k_1937_);
v___x_1939_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0(v___x_1938_);
return v___x_1939_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0___boxed(lean_object* v_j_1940_, lean_object* v_k_1941_){
_start:
{
lean_object* v_res_1942_; 
v_res_1942_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0(v_j_1940_, v_k_1941_);
lean_dec_ref(v_k_1941_);
return v_res_1942_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__3(void){
_start:
{
uint8_t v___x_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; 
v___x_1949_ = 1;
v___x_1950_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__2));
v___x_1951_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1950_, v___x_1949_);
return v___x_1951_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4(void){
_start:
{
lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; 
v___x_1952_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_1953_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__3);
v___x_1954_ = lean_string_append(v___x_1953_, v___x_1952_);
return v___x_1954_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__6(void){
_start:
{
uint8_t v___x_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; 
v___x_1957_ = 1;
v___x_1958_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__5));
v___x_1959_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1958_, v___x_1957_);
return v___x_1959_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__7(void){
_start:
{
lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; 
v___x_1960_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__6, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__6);
v___x_1961_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_1962_ = lean_string_append(v___x_1961_, v___x_1960_);
return v___x_1962_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__8(void){
_start:
{
lean_object* v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1965_; 
v___x_1963_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1964_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__7, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__7);
v___x_1965_ = lean_string_append(v___x_1964_, v___x_1963_);
return v___x_1965_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__11(void){
_start:
{
uint8_t v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; 
v___x_1969_ = 1;
v___x_1970_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__10));
v___x_1971_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1970_, v___x_1969_);
return v___x_1971_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__12(void){
_start:
{
lean_object* v___x_1972_; lean_object* v___x_1973_; lean_object* v___x_1974_; 
v___x_1972_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__11, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__11_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__11);
v___x_1973_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_1974_ = lean_string_append(v___x_1973_, v___x_1972_);
return v___x_1974_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__13(void){
_start:
{
lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; 
v___x_1975_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1976_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__12, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__12_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__12);
v___x_1977_ = lean_string_append(v___x_1976_, v___x_1975_);
return v___x_1977_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__14(void){
_start:
{
lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; 
v___x_1978_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__11, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__11_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__11);
v___x_1979_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_1980_ = lean_string_append(v___x_1979_, v___x_1978_);
return v___x_1980_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__15(void){
_start:
{
lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; 
v___x_1981_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1982_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__14, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__14_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__14);
v___x_1983_ = lean_string_append(v___x_1982_, v___x_1981_);
return v___x_1983_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__16(void){
_start:
{
lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; 
v___x_1984_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__16, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__16_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__16);
v___x_1985_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_1986_ = lean_string_append(v___x_1985_, v___x_1984_);
return v___x_1986_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__17(void){
_start:
{
lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; 
v___x_1987_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1988_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__16, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__16_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__16);
v___x_1989_ = lean_string_append(v___x_1988_, v___x_1987_);
return v___x_1989_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__20(void){
_start:
{
uint8_t v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; 
v___x_1993_ = 1;
v___x_1994_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__19));
v___x_1995_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1994_, v___x_1993_);
return v___x_1995_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__21(void){
_start:
{
lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; 
v___x_1996_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__20, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__20_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__20);
v___x_1997_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_1998_ = lean_string_append(v___x_1997_, v___x_1996_);
return v___x_1998_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__22(void){
_start:
{
lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; 
v___x_1999_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2000_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__21, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__21_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__21);
v___x_2001_ = lean_string_append(v___x_2000_, v___x_1999_);
return v___x_2001_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__25(void){
_start:
{
uint8_t v___x_2005_; lean_object* v___x_2006_; lean_object* v___x_2007_; 
v___x_2005_ = 1;
v___x_2006_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__24));
v___x_2007_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2006_, v___x_2005_);
return v___x_2007_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__26(void){
_start:
{
lean_object* v___x_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; 
v___x_2008_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__25, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__25_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__25);
v___x_2009_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_2010_ = lean_string_append(v___x_2009_, v___x_2008_);
return v___x_2010_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__27(void){
_start:
{
lean_object* v___x_2011_; lean_object* v___x_2012_; lean_object* v___x_2013_; 
v___x_2011_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2012_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__26, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__26_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__26);
v___x_2013_ = lean_string_append(v___x_2012_, v___x_2011_);
return v___x_2013_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__30(void){
_start:
{
uint8_t v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; 
v___x_2017_ = 1;
v___x_2018_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__29));
v___x_2019_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2018_, v___x_2017_);
return v___x_2019_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__31(void){
_start:
{
lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; 
v___x_2020_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__30, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__30_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__30);
v___x_2021_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_2022_ = lean_string_append(v___x_2021_, v___x_2020_);
return v___x_2022_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__32(void){
_start:
{
lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; 
v___x_2023_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2024_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__31, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__31_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__31);
v___x_2025_ = lean_string_append(v___x_2024_, v___x_2023_);
return v___x_2025_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__35(void){
_start:
{
uint8_t v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; 
v___x_2029_ = 1;
v___x_2030_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__34));
v___x_2031_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2030_, v___x_2029_);
return v___x_2031_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__36(void){
_start:
{
lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; 
v___x_2032_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__35, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__35_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__35);
v___x_2033_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_2034_ = lean_string_append(v___x_2033_, v___x_2032_);
return v___x_2034_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__37(void){
_start:
{
lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; 
v___x_2035_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2036_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__36, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__36_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__36);
v___x_2037_ = lean_string_append(v___x_2036_, v___x_2035_);
return v___x_2037_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__40(void){
_start:
{
uint8_t v___x_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; 
v___x_2041_ = 1;
v___x_2042_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__39));
v___x_2043_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2042_, v___x_2041_);
return v___x_2043_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__41(void){
_start:
{
lean_object* v___x_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; 
v___x_2044_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__40, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__40_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__40);
v___x_2045_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_2046_ = lean_string_append(v___x_2045_, v___x_2044_);
return v___x_2046_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__42(void){
_start:
{
lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v___x_2049_; 
v___x_2047_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2048_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__41, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__41_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__41);
v___x_2049_ = lean_string_append(v___x_2048_, v___x_2047_);
return v___x_2049_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__45(void){
_start:
{
uint8_t v___x_2053_; lean_object* v___x_2054_; lean_object* v___x_2055_; 
v___x_2053_ = 1;
v___x_2054_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__44));
v___x_2055_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2054_, v___x_2053_);
return v___x_2055_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__46(void){
_start:
{
lean_object* v___x_2056_; lean_object* v___x_2057_; lean_object* v___x_2058_; 
v___x_2056_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__45, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__45_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__45);
v___x_2057_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_2058_ = lean_string_append(v___x_2057_, v___x_2056_);
return v___x_2058_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__47(void){
_start:
{
lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; 
v___x_2059_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2060_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__46, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__46_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__46);
v___x_2061_ = lean_string_append(v___x_2060_, v___x_2059_);
return v___x_2061_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__48(void){
_start:
{
lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; 
v___x_2062_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26);
v___x_2063_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_2064_ = lean_string_append(v___x_2063_, v___x_2062_);
return v___x_2064_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__49(void){
_start:
{
lean_object* v___x_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; 
v___x_2065_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2066_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__48, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__48_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__48);
v___x_2067_ = lean_string_append(v___x_2066_, v___x_2065_);
return v___x_2067_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson(lean_object* v_json_2068_){
_start:
{
lean_object* v___x_2069_; lean_object* v___x_2070_; 
v___x_2069_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__0));
lean_inc(v_json_2068_);
v___x_2070_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0(v_json_2068_, v___x_2069_);
if (lean_obj_tag(v___x_2070_) == 0)
{
lean_object* v_a_2071_; lean_object* v___x_2073_; uint8_t v_isShared_2074_; uint8_t v_isSharedCheck_2080_; 
lean_dec(v_json_2068_);
v_a_2071_ = lean_ctor_get(v___x_2070_, 0);
v_isSharedCheck_2080_ = !lean_is_exclusive(v___x_2070_);
if (v_isSharedCheck_2080_ == 0)
{
v___x_2073_ = v___x_2070_;
v_isShared_2074_ = v_isSharedCheck_2080_;
goto v_resetjp_2072_;
}
else
{
lean_inc(v_a_2071_);
lean_dec(v___x_2070_);
v___x_2073_ = lean_box(0);
v_isShared_2074_ = v_isSharedCheck_2080_;
goto v_resetjp_2072_;
}
v_resetjp_2072_:
{
lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2078_; 
v___x_2075_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__8, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__8_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__8);
v___x_2076_ = lean_string_append(v___x_2075_, v_a_2071_);
lean_dec(v_a_2071_);
if (v_isShared_2074_ == 0)
{
lean_ctor_set(v___x_2073_, 0, v___x_2076_);
v___x_2078_ = v___x_2073_;
goto v_reusejp_2077_;
}
else
{
lean_object* v_reuseFailAlloc_2079_; 
v_reuseFailAlloc_2079_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2079_, 0, v___x_2076_);
v___x_2078_ = v_reuseFailAlloc_2079_;
goto v_reusejp_2077_;
}
v_reusejp_2077_:
{
return v___x_2078_;
}
}
}
else
{
lean_object* v_a_2081_; lean_object* v___x_2082_; lean_object* v___x_2083_; 
v_a_2081_ = lean_ctor_get(v___x_2070_, 0);
lean_inc(v_a_2081_);
lean_dec_ref_known(v___x_2070_, 1);
v___x_2082_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__9));
lean_inc(v_json_2068_);
v___x_2083_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(v_json_2068_, v___x_2082_);
if (lean_obj_tag(v___x_2083_) == 0)
{
lean_object* v_a_2084_; lean_object* v___x_2086_; uint8_t v_isShared_2087_; uint8_t v_isSharedCheck_2093_; 
lean_dec(v_a_2081_);
lean_dec(v_json_2068_);
v_a_2084_ = lean_ctor_get(v___x_2083_, 0);
v_isSharedCheck_2093_ = !lean_is_exclusive(v___x_2083_);
if (v_isSharedCheck_2093_ == 0)
{
v___x_2086_ = v___x_2083_;
v_isShared_2087_ = v_isSharedCheck_2093_;
goto v_resetjp_2085_;
}
else
{
lean_inc(v_a_2084_);
lean_dec(v___x_2083_);
v___x_2086_ = lean_box(0);
v_isShared_2087_ = v_isSharedCheck_2093_;
goto v_resetjp_2085_;
}
v_resetjp_2085_:
{
lean_object* v___x_2088_; lean_object* v___x_2089_; lean_object* v___x_2091_; 
v___x_2088_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__13, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__13_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__13);
v___x_2089_ = lean_string_append(v___x_2088_, v_a_2084_);
lean_dec(v_a_2084_);
if (v_isShared_2087_ == 0)
{
lean_ctor_set(v___x_2086_, 0, v___x_2089_);
v___x_2091_ = v___x_2086_;
goto v_reusejp_2090_;
}
else
{
lean_object* v_reuseFailAlloc_2092_; 
v_reuseFailAlloc_2092_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2092_, 0, v___x_2089_);
v___x_2091_ = v_reuseFailAlloc_2092_;
goto v_reusejp_2090_;
}
v_reusejp_2090_:
{
return v___x_2091_;
}
}
}
else
{
lean_object* v_a_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; 
v_a_2094_ = lean_ctor_get(v___x_2083_, 0);
lean_inc(v_a_2094_);
lean_dec_ref_known(v___x_2083_, 1);
v___x_2095_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__9));
lean_inc(v_json_2068_);
v___x_2096_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(v_json_2068_, v___x_2095_);
if (lean_obj_tag(v___x_2096_) == 0)
{
lean_object* v_a_2097_; lean_object* v___x_2099_; uint8_t v_isShared_2100_; uint8_t v_isSharedCheck_2106_; 
lean_dec(v_a_2094_);
lean_dec(v_a_2081_);
lean_dec(v_json_2068_);
v_a_2097_ = lean_ctor_get(v___x_2096_, 0);
v_isSharedCheck_2106_ = !lean_is_exclusive(v___x_2096_);
if (v_isSharedCheck_2106_ == 0)
{
v___x_2099_ = v___x_2096_;
v_isShared_2100_ = v_isSharedCheck_2106_;
goto v_resetjp_2098_;
}
else
{
lean_inc(v_a_2097_);
lean_dec(v___x_2096_);
v___x_2099_ = lean_box(0);
v_isShared_2100_ = v_isSharedCheck_2106_;
goto v_resetjp_2098_;
}
v_resetjp_2098_:
{
lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2104_; 
v___x_2101_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__15, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__15_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__15);
v___x_2102_ = lean_string_append(v___x_2101_, v_a_2097_);
lean_dec(v_a_2097_);
if (v_isShared_2100_ == 0)
{
lean_ctor_set(v___x_2099_, 0, v___x_2102_);
v___x_2104_ = v___x_2099_;
goto v_reusejp_2103_;
}
else
{
lean_object* v_reuseFailAlloc_2105_; 
v_reuseFailAlloc_2105_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2105_, 0, v___x_2102_);
v___x_2104_ = v_reuseFailAlloc_2105_;
goto v_reusejp_2103_;
}
v_reusejp_2103_:
{
return v___x_2104_;
}
}
}
else
{
lean_object* v_a_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; 
v_a_2107_ = lean_ctor_get(v___x_2096_, 0);
lean_inc(v_a_2107_);
lean_dec_ref_known(v___x_2096_, 1);
v___x_2108_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__14));
lean_inc(v_json_2068_);
v___x_2109_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(v_json_2068_, v___x_2108_);
if (lean_obj_tag(v___x_2109_) == 0)
{
lean_object* v_a_2110_; lean_object* v___x_2112_; uint8_t v_isShared_2113_; uint8_t v_isSharedCheck_2119_; 
lean_dec(v_a_2107_);
lean_dec(v_a_2094_);
lean_dec(v_a_2081_);
lean_dec(v_json_2068_);
v_a_2110_ = lean_ctor_get(v___x_2109_, 0);
v_isSharedCheck_2119_ = !lean_is_exclusive(v___x_2109_);
if (v_isSharedCheck_2119_ == 0)
{
v___x_2112_ = v___x_2109_;
v_isShared_2113_ = v_isSharedCheck_2119_;
goto v_resetjp_2111_;
}
else
{
lean_inc(v_a_2110_);
lean_dec(v___x_2109_);
v___x_2112_ = lean_box(0);
v_isShared_2113_ = v_isSharedCheck_2119_;
goto v_resetjp_2111_;
}
v_resetjp_2111_:
{
lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2117_; 
v___x_2114_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__17, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__17_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__17);
v___x_2115_ = lean_string_append(v___x_2114_, v_a_2110_);
lean_dec(v_a_2110_);
if (v_isShared_2113_ == 0)
{
lean_ctor_set(v___x_2112_, 0, v___x_2115_);
v___x_2117_ = v___x_2112_;
goto v_reusejp_2116_;
}
else
{
lean_object* v_reuseFailAlloc_2118_; 
v_reuseFailAlloc_2118_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2118_, 0, v___x_2115_);
v___x_2117_ = v_reuseFailAlloc_2118_;
goto v_reusejp_2116_;
}
v_reusejp_2116_:
{
return v___x_2117_;
}
}
}
else
{
lean_object* v_a_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; 
v_a_2120_ = lean_ctor_get(v___x_2109_, 0);
lean_inc(v_a_2120_);
lean_dec_ref_known(v___x_2109_, 1);
v___x_2121_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__18));
lean_inc(v_json_2068_);
v___x_2122_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(v_json_2068_, v___x_2121_);
if (lean_obj_tag(v___x_2122_) == 0)
{
lean_object* v_a_2123_; lean_object* v___x_2125_; uint8_t v_isShared_2126_; uint8_t v_isSharedCheck_2132_; 
lean_dec(v_a_2120_);
lean_dec(v_a_2107_);
lean_dec(v_a_2094_);
lean_dec(v_a_2081_);
lean_dec(v_json_2068_);
v_a_2123_ = lean_ctor_get(v___x_2122_, 0);
v_isSharedCheck_2132_ = !lean_is_exclusive(v___x_2122_);
if (v_isSharedCheck_2132_ == 0)
{
v___x_2125_ = v___x_2122_;
v_isShared_2126_ = v_isSharedCheck_2132_;
goto v_resetjp_2124_;
}
else
{
lean_inc(v_a_2123_);
lean_dec(v___x_2122_);
v___x_2125_ = lean_box(0);
v_isShared_2126_ = v_isSharedCheck_2132_;
goto v_resetjp_2124_;
}
v_resetjp_2124_:
{
lean_object* v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2130_; 
v___x_2127_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__22, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__22_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__22);
v___x_2128_ = lean_string_append(v___x_2127_, v_a_2123_);
lean_dec(v_a_2123_);
if (v_isShared_2126_ == 0)
{
lean_ctor_set(v___x_2125_, 0, v___x_2128_);
v___x_2130_ = v___x_2125_;
goto v_reusejp_2129_;
}
else
{
lean_object* v_reuseFailAlloc_2131_; 
v_reuseFailAlloc_2131_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2131_, 0, v___x_2128_);
v___x_2130_ = v_reuseFailAlloc_2131_;
goto v_reusejp_2129_;
}
v_reusejp_2129_:
{
return v___x_2130_;
}
}
}
else
{
lean_object* v_a_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; 
v_a_2133_ = lean_ctor_get(v___x_2122_, 0);
lean_inc(v_a_2133_);
lean_dec_ref_known(v___x_2122_, 1);
v___x_2134_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__23));
lean_inc(v_json_2068_);
v___x_2135_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0(v_json_2068_, v___x_2134_);
if (lean_obj_tag(v___x_2135_) == 0)
{
lean_object* v_a_2136_; lean_object* v___x_2138_; uint8_t v_isShared_2139_; uint8_t v_isSharedCheck_2145_; 
lean_dec(v_a_2133_);
lean_dec(v_a_2120_);
lean_dec(v_a_2107_);
lean_dec(v_a_2094_);
lean_dec(v_a_2081_);
lean_dec(v_json_2068_);
v_a_2136_ = lean_ctor_get(v___x_2135_, 0);
v_isSharedCheck_2145_ = !lean_is_exclusive(v___x_2135_);
if (v_isSharedCheck_2145_ == 0)
{
v___x_2138_ = v___x_2135_;
v_isShared_2139_ = v_isSharedCheck_2145_;
goto v_resetjp_2137_;
}
else
{
lean_inc(v_a_2136_);
lean_dec(v___x_2135_);
v___x_2138_ = lean_box(0);
v_isShared_2139_ = v_isSharedCheck_2145_;
goto v_resetjp_2137_;
}
v_resetjp_2137_:
{
lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2143_; 
v___x_2140_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__27, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__27_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__27);
v___x_2141_ = lean_string_append(v___x_2140_, v_a_2136_);
lean_dec(v_a_2136_);
if (v_isShared_2139_ == 0)
{
lean_ctor_set(v___x_2138_, 0, v___x_2141_);
v___x_2143_ = v___x_2138_;
goto v_reusejp_2142_;
}
else
{
lean_object* v_reuseFailAlloc_2144_; 
v_reuseFailAlloc_2144_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2144_, 0, v___x_2141_);
v___x_2143_ = v_reuseFailAlloc_2144_;
goto v_reusejp_2142_;
}
v_reusejp_2142_:
{
return v___x_2143_;
}
}
}
else
{
lean_object* v_a_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; 
v_a_2146_ = lean_ctor_get(v___x_2135_, 0);
lean_inc(v_a_2146_);
lean_dec_ref_known(v___x_2135_, 1);
v___x_2147_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__28));
lean_inc(v_json_2068_);
v___x_2148_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0(v_json_2068_, v___x_2147_);
if (lean_obj_tag(v___x_2148_) == 0)
{
lean_object* v_a_2149_; lean_object* v___x_2151_; uint8_t v_isShared_2152_; uint8_t v_isSharedCheck_2158_; 
lean_dec(v_a_2146_);
lean_dec(v_a_2133_);
lean_dec(v_a_2120_);
lean_dec(v_a_2107_);
lean_dec(v_a_2094_);
lean_dec(v_a_2081_);
lean_dec(v_json_2068_);
v_a_2149_ = lean_ctor_get(v___x_2148_, 0);
v_isSharedCheck_2158_ = !lean_is_exclusive(v___x_2148_);
if (v_isSharedCheck_2158_ == 0)
{
v___x_2151_ = v___x_2148_;
v_isShared_2152_ = v_isSharedCheck_2158_;
goto v_resetjp_2150_;
}
else
{
lean_inc(v_a_2149_);
lean_dec(v___x_2148_);
v___x_2151_ = lean_box(0);
v_isShared_2152_ = v_isSharedCheck_2158_;
goto v_resetjp_2150_;
}
v_resetjp_2150_:
{
lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2156_; 
v___x_2153_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__32, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__32_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__32);
v___x_2154_ = lean_string_append(v___x_2153_, v_a_2149_);
lean_dec(v_a_2149_);
if (v_isShared_2152_ == 0)
{
lean_ctor_set(v___x_2151_, 0, v___x_2154_);
v___x_2156_ = v___x_2151_;
goto v_reusejp_2155_;
}
else
{
lean_object* v_reuseFailAlloc_2157_; 
v_reuseFailAlloc_2157_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2157_, 0, v___x_2154_);
v___x_2156_ = v_reuseFailAlloc_2157_;
goto v_reusejp_2155_;
}
v_reusejp_2155_:
{
return v___x_2156_;
}
}
}
else
{
lean_object* v_a_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; 
v_a_2159_ = lean_ctor_get(v___x_2148_, 0);
lean_inc(v_a_2159_);
lean_dec_ref_known(v___x_2148_, 1);
v___x_2160_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__33));
lean_inc(v_json_2068_);
v___x_2161_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0(v_json_2068_, v___x_2160_);
if (lean_obj_tag(v___x_2161_) == 0)
{
lean_object* v_a_2162_; lean_object* v___x_2164_; uint8_t v_isShared_2165_; uint8_t v_isSharedCheck_2171_; 
lean_dec(v_a_2159_);
lean_dec(v_a_2146_);
lean_dec(v_a_2133_);
lean_dec(v_a_2120_);
lean_dec(v_a_2107_);
lean_dec(v_a_2094_);
lean_dec(v_a_2081_);
lean_dec(v_json_2068_);
v_a_2162_ = lean_ctor_get(v___x_2161_, 0);
v_isSharedCheck_2171_ = !lean_is_exclusive(v___x_2161_);
if (v_isSharedCheck_2171_ == 0)
{
v___x_2164_ = v___x_2161_;
v_isShared_2165_ = v_isSharedCheck_2171_;
goto v_resetjp_2163_;
}
else
{
lean_inc(v_a_2162_);
lean_dec(v___x_2161_);
v___x_2164_ = lean_box(0);
v_isShared_2165_ = v_isSharedCheck_2171_;
goto v_resetjp_2163_;
}
v_resetjp_2163_:
{
lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2169_; 
v___x_2166_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__37, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__37_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__37);
v___x_2167_ = lean_string_append(v___x_2166_, v_a_2162_);
lean_dec(v_a_2162_);
if (v_isShared_2165_ == 0)
{
lean_ctor_set(v___x_2164_, 0, v___x_2167_);
v___x_2169_ = v___x_2164_;
goto v_reusejp_2168_;
}
else
{
lean_object* v_reuseFailAlloc_2170_; 
v_reuseFailAlloc_2170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2170_, 0, v___x_2167_);
v___x_2169_ = v_reuseFailAlloc_2170_;
goto v_reusejp_2168_;
}
v_reusejp_2168_:
{
return v___x_2169_;
}
}
}
else
{
lean_object* v_a_2172_; lean_object* v___x_2173_; lean_object* v___x_2174_; 
v_a_2172_ = lean_ctor_get(v___x_2161_, 0);
lean_inc(v_a_2172_);
lean_dec_ref_known(v___x_2161_, 1);
v___x_2173_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__38));
lean_inc(v_json_2068_);
v___x_2174_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(v_json_2068_, v___x_2173_);
if (lean_obj_tag(v___x_2174_) == 0)
{
lean_object* v_a_2175_; lean_object* v___x_2177_; uint8_t v_isShared_2178_; uint8_t v_isSharedCheck_2184_; 
lean_dec(v_a_2172_);
lean_dec(v_a_2159_);
lean_dec(v_a_2146_);
lean_dec(v_a_2133_);
lean_dec(v_a_2120_);
lean_dec(v_a_2107_);
lean_dec(v_a_2094_);
lean_dec(v_a_2081_);
lean_dec(v_json_2068_);
v_a_2175_ = lean_ctor_get(v___x_2174_, 0);
v_isSharedCheck_2184_ = !lean_is_exclusive(v___x_2174_);
if (v_isSharedCheck_2184_ == 0)
{
v___x_2177_ = v___x_2174_;
v_isShared_2178_ = v_isSharedCheck_2184_;
goto v_resetjp_2176_;
}
else
{
lean_inc(v_a_2175_);
lean_dec(v___x_2174_);
v___x_2177_ = lean_box(0);
v_isShared_2178_ = v_isSharedCheck_2184_;
goto v_resetjp_2176_;
}
v_resetjp_2176_:
{
lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2182_; 
v___x_2179_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__42, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__42_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__42);
v___x_2180_ = lean_string_append(v___x_2179_, v_a_2175_);
lean_dec(v_a_2175_);
if (v_isShared_2178_ == 0)
{
lean_ctor_set(v___x_2177_, 0, v___x_2180_);
v___x_2182_ = v___x_2177_;
goto v_reusejp_2181_;
}
else
{
lean_object* v_reuseFailAlloc_2183_; 
v_reuseFailAlloc_2183_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2183_, 0, v___x_2180_);
v___x_2182_ = v_reuseFailAlloc_2183_;
goto v_reusejp_2181_;
}
v_reusejp_2181_:
{
return v___x_2182_;
}
}
}
else
{
lean_object* v_a_2185_; lean_object* v___x_2186_; lean_object* v___x_2187_; 
v_a_2185_ = lean_ctor_get(v___x_2174_, 0);
lean_inc(v_a_2185_);
lean_dec_ref_known(v___x_2174_, 1);
v___x_2186_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__43));
lean_inc(v_json_2068_);
v___x_2187_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(v_json_2068_, v___x_2186_);
if (lean_obj_tag(v___x_2187_) == 0)
{
lean_object* v_a_2188_; lean_object* v___x_2190_; uint8_t v_isShared_2191_; uint8_t v_isSharedCheck_2197_; 
lean_dec(v_a_2185_);
lean_dec(v_a_2172_);
lean_dec(v_a_2159_);
lean_dec(v_a_2146_);
lean_dec(v_a_2133_);
lean_dec(v_a_2120_);
lean_dec(v_a_2107_);
lean_dec(v_a_2094_);
lean_dec(v_a_2081_);
lean_dec(v_json_2068_);
v_a_2188_ = lean_ctor_get(v___x_2187_, 0);
v_isSharedCheck_2197_ = !lean_is_exclusive(v___x_2187_);
if (v_isSharedCheck_2197_ == 0)
{
v___x_2190_ = v___x_2187_;
v_isShared_2191_ = v_isSharedCheck_2197_;
goto v_resetjp_2189_;
}
else
{
lean_inc(v_a_2188_);
lean_dec(v___x_2187_);
v___x_2190_ = lean_box(0);
v_isShared_2191_ = v_isSharedCheck_2197_;
goto v_resetjp_2189_;
}
v_resetjp_2189_:
{
lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2195_; 
v___x_2192_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__47, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__47_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__47);
v___x_2193_ = lean_string_append(v___x_2192_, v_a_2188_);
lean_dec(v_a_2188_);
if (v_isShared_2191_ == 0)
{
lean_ctor_set(v___x_2190_, 0, v___x_2193_);
v___x_2195_ = v___x_2190_;
goto v_reusejp_2194_;
}
else
{
lean_object* v_reuseFailAlloc_2196_; 
v_reuseFailAlloc_2196_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2196_, 0, v___x_2193_);
v___x_2195_ = v_reuseFailAlloc_2196_;
goto v_reusejp_2194_;
}
v_reusejp_2194_:
{
return v___x_2195_;
}
}
}
else
{
lean_object* v_a_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; 
v_a_2198_ = lean_ctor_get(v___x_2187_, 0);
lean_inc(v_a_2198_);
lean_dec_ref_known(v___x_2187_, 1);
v___x_2199_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_2200_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(v_json_2068_, v___x_2199_);
if (lean_obj_tag(v___x_2200_) == 0)
{
lean_object* v_a_2201_; lean_object* v___x_2203_; uint8_t v_isShared_2204_; uint8_t v_isSharedCheck_2210_; 
lean_dec(v_a_2198_);
lean_dec(v_a_2185_);
lean_dec(v_a_2172_);
lean_dec(v_a_2159_);
lean_dec(v_a_2146_);
lean_dec(v_a_2133_);
lean_dec(v_a_2120_);
lean_dec(v_a_2107_);
lean_dec(v_a_2094_);
lean_dec(v_a_2081_);
v_a_2201_ = lean_ctor_get(v___x_2200_, 0);
v_isSharedCheck_2210_ = !lean_is_exclusive(v___x_2200_);
if (v_isSharedCheck_2210_ == 0)
{
v___x_2203_ = v___x_2200_;
v_isShared_2204_ = v_isSharedCheck_2210_;
goto v_resetjp_2202_;
}
else
{
lean_inc(v_a_2201_);
lean_dec(v___x_2200_);
v___x_2203_ = lean_box(0);
v_isShared_2204_ = v_isSharedCheck_2210_;
goto v_resetjp_2202_;
}
v_resetjp_2202_:
{
lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2208_; 
v___x_2205_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__49, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__49_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__49);
v___x_2206_ = lean_string_append(v___x_2205_, v_a_2201_);
lean_dec(v_a_2201_);
if (v_isShared_2204_ == 0)
{
lean_ctor_set(v___x_2203_, 0, v___x_2206_);
v___x_2208_ = v___x_2203_;
goto v_reusejp_2207_;
}
else
{
lean_object* v_reuseFailAlloc_2209_; 
v_reuseFailAlloc_2209_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2209_, 0, v___x_2206_);
v___x_2208_ = v_reuseFailAlloc_2209_;
goto v_reusejp_2207_;
}
v_reusejp_2207_:
{
return v___x_2208_;
}
}
}
else
{
lean_object* v_a_2211_; lean_object* v___x_2213_; uint8_t v_isShared_2214_; uint8_t v_isSharedCheck_2219_; 
v_a_2211_ = lean_ctor_get(v___x_2200_, 0);
v_isSharedCheck_2219_ = !lean_is_exclusive(v___x_2200_);
if (v_isSharedCheck_2219_ == 0)
{
v___x_2213_ = v___x_2200_;
v_isShared_2214_ = v_isSharedCheck_2219_;
goto v_resetjp_2212_;
}
else
{
lean_inc(v_a_2211_);
lean_dec(v___x_2200_);
v___x_2213_ = lean_box(0);
v_isShared_2214_ = v_isSharedCheck_2219_;
goto v_resetjp_2212_;
}
v_resetjp_2212_:
{
lean_object* v___x_2215_; lean_object* v___x_2217_; 
v___x_2215_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_2215_, 0, v_a_2081_);
lean_ctor_set(v___x_2215_, 1, v_a_2094_);
lean_ctor_set(v___x_2215_, 2, v_a_2107_);
lean_ctor_set(v___x_2215_, 3, v_a_2120_);
lean_ctor_set(v___x_2215_, 4, v_a_2133_);
lean_ctor_set(v___x_2215_, 5, v_a_2146_);
lean_ctor_set(v___x_2215_, 6, v_a_2159_);
lean_ctor_set(v___x_2215_, 7, v_a_2172_);
lean_ctor_set(v___x_2215_, 8, v_a_2185_);
lean_ctor_set(v___x_2215_, 9, v_a_2198_);
lean_ctor_set(v___x_2215_, 10, v_a_2211_);
if (v_isShared_2214_ == 0)
{
lean_ctor_set(v___x_2213_, 0, v___x_2215_);
v___x_2217_ = v___x_2213_;
goto v_reusejp_2216_;
}
else
{
lean_object* v_reuseFailAlloc_2218_; 
v_reuseFailAlloc_2218_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2218_, 0, v___x_2215_);
v___x_2217_ = v_reuseFailAlloc_2218_;
goto v_reusejp_2216_;
}
v_reusejp_2216_:
{
return v___x_2217_;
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
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__0(lean_object* v_x_2222_){
_start:
{
if (lean_obj_tag(v_x_2222_) == 0)
{
lean_object* v___x_2223_; 
v___x_2223_ = lean_box(0);
return v___x_2223_;
}
else
{
lean_object* v_val_2224_; 
v_val_2224_ = lean_ctor_get(v_x_2222_, 0);
lean_inc(v_val_2224_);
return v_val_2224_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__0___boxed(lean_object* v_x_2225_){
_start:
{
lean_object* v_res_2226_; 
v_res_2226_ = l_Lean_Option_toJson___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__0(v_x_2225_);
lean_dec(v_x_2225_);
return v_res_2226_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__1(size_t v_sz_2227_, size_t v_i_2228_, lean_object* v_bs_2229_){
_start:
{
uint8_t v___x_2230_; 
v___x_2230_ = lean_usize_dec_lt(v_i_2228_, v_sz_2227_);
if (v___x_2230_ == 0)
{
return v_bs_2229_;
}
else
{
lean_object* v_v_2231_; lean_object* v___x_2232_; lean_object* v_bs_x27_2233_; lean_object* v___x_2234_; size_t v___x_2235_; size_t v___x_2236_; lean_object* v___x_2237_; 
v_v_2231_ = lean_array_uget(v_bs_2229_, v_i_2228_);
v___x_2232_ = lean_unsigned_to_nat(0u);
v_bs_x27_2233_ = lean_array_uset(v_bs_2229_, v_i_2228_, v___x_2232_);
v___x_2234_ = l_Lean_Option_toJson___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__0(v_v_2231_);
lean_dec(v_v_2231_);
v___x_2235_ = ((size_t)1ULL);
v___x_2236_ = lean_usize_add(v_i_2228_, v___x_2235_);
v___x_2237_ = lean_array_uset(v_bs_x27_2233_, v_i_2228_, v___x_2234_);
v_i_2228_ = v___x_2236_;
v_bs_2229_ = v___x_2237_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__1___boxed(lean_object* v_sz_2239_, lean_object* v_i_2240_, lean_object* v_bs_2241_){
_start:
{
size_t v_sz_boxed_2242_; size_t v_i_boxed_2243_; lean_object* v_res_2244_; 
v_sz_boxed_2242_ = lean_unbox_usize(v_sz_2239_);
lean_dec(v_sz_2239_);
v_i_boxed_2243_ = lean_unbox_usize(v_i_2240_);
lean_dec(v_i_2240_);
v_res_2244_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__1(v_sz_boxed_2242_, v_i_boxed_2243_, v_bs_2241_);
return v_res_2244_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0(lean_object* v_a_2245_){
_start:
{
size_t v_sz_2246_; size_t v___x_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; 
v_sz_2246_ = lean_array_size(v_a_2245_);
v___x_2247_ = ((size_t)0ULL);
v___x_2248_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__1(v_sz_2246_, v___x_2247_, v_a_2245_);
v___x_2249_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2249_, 0, v___x_2248_);
return v___x_2249_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonFrameTable_toJson(lean_object* v_x_2250_){
_start:
{
lean_object* v_address_2251_; lean_object* v_inlineDepth_2252_; lean_object* v_category_2253_; lean_object* v_subcategory_2254_; lean_object* v_func_2255_; lean_object* v_nativeSymbol_2256_; lean_object* v_innerWindowID_2257_; lean_object* v_implementation_2258_; lean_object* v_line_2259_; lean_object* v_column_2260_; lean_object* v_length_2261_; lean_object* v___x_2262_; lean_object* v___x_2263_; lean_object* v___x_2264_; lean_object* v___x_2265_; lean_object* v___x_2266_; lean_object* v___x_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; lean_object* v___x_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; lean_object* v___x_2291_; lean_object* v___x_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; lean_object* v___x_2295_; lean_object* v___x_2296_; lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; lean_object* v___x_2304_; lean_object* v___x_2305_; lean_object* v___x_2306_; lean_object* v___x_2307_; lean_object* v___x_2308_; lean_object* v___x_2309_; lean_object* v___x_2310_; lean_object* v___x_2311_; lean_object* v___x_2312_; lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; 
v_address_2251_ = lean_ctor_get(v_x_2250_, 0);
lean_inc_ref(v_address_2251_);
v_inlineDepth_2252_ = lean_ctor_get(v_x_2250_, 1);
lean_inc_ref(v_inlineDepth_2252_);
v_category_2253_ = lean_ctor_get(v_x_2250_, 2);
lean_inc_ref(v_category_2253_);
v_subcategory_2254_ = lean_ctor_get(v_x_2250_, 3);
lean_inc_ref(v_subcategory_2254_);
v_func_2255_ = lean_ctor_get(v_x_2250_, 4);
lean_inc_ref(v_func_2255_);
v_nativeSymbol_2256_ = lean_ctor_get(v_x_2250_, 5);
lean_inc_ref(v_nativeSymbol_2256_);
v_innerWindowID_2257_ = lean_ctor_get(v_x_2250_, 6);
lean_inc_ref(v_innerWindowID_2257_);
v_implementation_2258_ = lean_ctor_get(v_x_2250_, 7);
lean_inc_ref(v_implementation_2258_);
v_line_2259_ = lean_ctor_get(v_x_2250_, 8);
lean_inc_ref(v_line_2259_);
v_column_2260_ = lean_ctor_get(v_x_2250_, 9);
lean_inc_ref(v_column_2260_);
v_length_2261_ = lean_ctor_get(v_x_2250_, 10);
lean_inc(v_length_2261_);
lean_dec_ref(v_x_2250_);
v___x_2262_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__0));
v___x_2263_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonFuncTable_toJson_spec__0(v_address_2251_);
v___x_2264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2264_, 0, v___x_2262_);
lean_ctor_set(v___x_2264_, 1, v___x_2263_);
v___x_2265_ = lean_box(0);
v___x_2266_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2266_, 0, v___x_2264_);
lean_ctor_set(v___x_2266_, 1, v___x_2265_);
v___x_2267_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__9));
v___x_2268_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(v_inlineDepth_2252_);
v___x_2269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2269_, 0, v___x_2267_);
lean_ctor_set(v___x_2269_, 1, v___x_2268_);
v___x_2270_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2270_, 0, v___x_2269_);
lean_ctor_set(v___x_2270_, 1, v___x_2265_);
v___x_2271_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__9));
v___x_2272_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(v_category_2253_);
v___x_2273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2273_, 0, v___x_2271_);
lean_ctor_set(v___x_2273_, 1, v___x_2272_);
v___x_2274_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2274_, 0, v___x_2273_);
lean_ctor_set(v___x_2274_, 1, v___x_2265_);
v___x_2275_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__14));
v___x_2276_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(v_subcategory_2254_);
v___x_2277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2277_, 0, v___x_2275_);
lean_ctor_set(v___x_2277_, 1, v___x_2276_);
v___x_2278_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2278_, 0, v___x_2277_);
lean_ctor_set(v___x_2278_, 1, v___x_2265_);
v___x_2279_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__18));
v___x_2280_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(v_func_2255_);
v___x_2281_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2281_, 0, v___x_2279_);
lean_ctor_set(v___x_2281_, 1, v___x_2280_);
v___x_2282_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2282_, 0, v___x_2281_);
lean_ctor_set(v___x_2282_, 1, v___x_2265_);
v___x_2283_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__23));
v___x_2284_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0(v_nativeSymbol_2256_);
v___x_2285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2285_, 0, v___x_2283_);
lean_ctor_set(v___x_2285_, 1, v___x_2284_);
v___x_2286_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2286_, 0, v___x_2285_);
lean_ctor_set(v___x_2286_, 1, v___x_2265_);
v___x_2287_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__28));
v___x_2288_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0(v_innerWindowID_2257_);
v___x_2289_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2289_, 0, v___x_2287_);
lean_ctor_set(v___x_2289_, 1, v___x_2288_);
v___x_2290_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2290_, 0, v___x_2289_);
lean_ctor_set(v___x_2290_, 1, v___x_2265_);
v___x_2291_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__33));
v___x_2292_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0(v_implementation_2258_);
v___x_2293_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2293_, 0, v___x_2291_);
lean_ctor_set(v___x_2293_, 1, v___x_2292_);
v___x_2294_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2294_, 0, v___x_2293_);
lean_ctor_set(v___x_2294_, 1, v___x_2265_);
v___x_2295_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__38));
v___x_2296_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(v_line_2259_);
v___x_2297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2297_, 0, v___x_2295_);
lean_ctor_set(v___x_2297_, 1, v___x_2296_);
v___x_2298_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2298_, 0, v___x_2297_);
lean_ctor_set(v___x_2298_, 1, v___x_2265_);
v___x_2299_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__43));
v___x_2300_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(v_column_2260_);
v___x_2301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2301_, 0, v___x_2299_);
lean_ctor_set(v___x_2301_, 1, v___x_2300_);
v___x_2302_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2302_, 0, v___x_2301_);
lean_ctor_set(v___x_2302_, 1, v___x_2265_);
v___x_2303_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_2304_ = l_Lean_JsonNumber_fromNat(v_length_2261_);
v___x_2305_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2305_, 0, v___x_2304_);
v___x_2306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2306_, 0, v___x_2303_);
lean_ctor_set(v___x_2306_, 1, v___x_2305_);
v___x_2307_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2307_, 0, v___x_2306_);
lean_ctor_set(v___x_2307_, 1, v___x_2265_);
v___x_2308_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2308_, 0, v___x_2307_);
lean_ctor_set(v___x_2308_, 1, v___x_2265_);
v___x_2309_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2309_, 0, v___x_2302_);
lean_ctor_set(v___x_2309_, 1, v___x_2308_);
v___x_2310_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2310_, 0, v___x_2298_);
lean_ctor_set(v___x_2310_, 1, v___x_2309_);
v___x_2311_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2311_, 0, v___x_2294_);
lean_ctor_set(v___x_2311_, 1, v___x_2310_);
v___x_2312_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2312_, 0, v___x_2290_);
lean_ctor_set(v___x_2312_, 1, v___x_2311_);
v___x_2313_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2313_, 0, v___x_2286_);
lean_ctor_set(v___x_2313_, 1, v___x_2312_);
v___x_2314_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2314_, 0, v___x_2282_);
lean_ctor_set(v___x_2314_, 1, v___x_2313_);
v___x_2315_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2315_, 0, v___x_2278_);
lean_ctor_set(v___x_2315_, 1, v___x_2314_);
v___x_2316_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2316_, 0, v___x_2274_);
lean_ctor_set(v___x_2316_, 1, v___x_2315_);
v___x_2317_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2317_, 0, v___x_2270_);
lean_ctor_set(v___x_2317_, 1, v___x_2316_);
v___x_2318_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2318_, 0, v___x_2266_);
lean_ctor_set(v___x_2318_, 1, v___x_2317_);
v___x_2319_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_2320_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_2318_, v___x_2319_);
v___x_2321_ = l_Lean_Json_mkObj(v___x_2320_);
lean_dec(v___x_2320_);
return v___x_2321_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_FrameTable_push(lean_object* v_t_2331_, lean_object* v_e_2332_){
_start:
{
lean_object* v_address_2333_; lean_object* v_inlineDepth_2334_; lean_object* v_category_2335_; lean_object* v_subcategory_2336_; lean_object* v_func_2337_; lean_object* v_nativeSymbol_2338_; lean_object* v_innerWindowID_2339_; lean_object* v_implementation_2340_; lean_object* v_line_2341_; lean_object* v_column_2342_; lean_object* v_length_2343_; lean_object* v___x_2345_; uint8_t v_isShared_2346_; uint8_t v_isSharedCheck_2372_; 
v_address_2333_ = lean_ctor_get(v_t_2331_, 0);
v_inlineDepth_2334_ = lean_ctor_get(v_t_2331_, 1);
v_category_2335_ = lean_ctor_get(v_t_2331_, 2);
v_subcategory_2336_ = lean_ctor_get(v_t_2331_, 3);
v_func_2337_ = lean_ctor_get(v_t_2331_, 4);
v_nativeSymbol_2338_ = lean_ctor_get(v_t_2331_, 5);
v_innerWindowID_2339_ = lean_ctor_get(v_t_2331_, 6);
v_implementation_2340_ = lean_ctor_get(v_t_2331_, 7);
v_line_2341_ = lean_ctor_get(v_t_2331_, 8);
v_column_2342_ = lean_ctor_get(v_t_2331_, 9);
v_length_2343_ = lean_ctor_get(v_t_2331_, 10);
v_isSharedCheck_2372_ = !lean_is_exclusive(v_t_2331_);
if (v_isSharedCheck_2372_ == 0)
{
v___x_2345_ = v_t_2331_;
v_isShared_2346_ = v_isSharedCheck_2372_;
goto v_resetjp_2344_;
}
else
{
lean_inc(v_length_2343_);
lean_inc(v_column_2342_);
lean_inc(v_line_2341_);
lean_inc(v_implementation_2340_);
lean_inc(v_innerWindowID_2339_);
lean_inc(v_nativeSymbol_2338_);
lean_inc(v_func_2337_);
lean_inc(v_subcategory_2336_);
lean_inc(v_category_2335_);
lean_inc(v_inlineDepth_2334_);
lean_inc(v_address_2333_);
lean_dec(v_t_2331_);
v___x_2345_ = lean_box(0);
v_isShared_2346_ = v_isSharedCheck_2372_;
goto v_resetjp_2344_;
}
v_resetjp_2344_:
{
lean_object* v_address_2347_; lean_object* v_inlineDepth_2348_; lean_object* v_category_2349_; lean_object* v_subcategory_2350_; lean_object* v_func_2351_; lean_object* v_nativeSymbol_2352_; lean_object* v_innerWindowID_2353_; lean_object* v_implementation_2354_; lean_object* v_line_2355_; lean_object* v_column_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v___x_2370_; 
v_address_2347_ = lean_ctor_get(v_e_2332_, 0);
lean_inc(v_address_2347_);
v_inlineDepth_2348_ = lean_ctor_get(v_e_2332_, 1);
lean_inc(v_inlineDepth_2348_);
v_category_2349_ = lean_ctor_get(v_e_2332_, 2);
lean_inc(v_category_2349_);
v_subcategory_2350_ = lean_ctor_get(v_e_2332_, 3);
lean_inc(v_subcategory_2350_);
v_func_2351_ = lean_ctor_get(v_e_2332_, 4);
lean_inc(v_func_2351_);
v_nativeSymbol_2352_ = lean_ctor_get(v_e_2332_, 5);
lean_inc(v_nativeSymbol_2352_);
v_innerWindowID_2353_ = lean_ctor_get(v_e_2332_, 6);
lean_inc(v_innerWindowID_2353_);
v_implementation_2354_ = lean_ctor_get(v_e_2332_, 7);
lean_inc(v_implementation_2354_);
v_line_2355_ = lean_ctor_get(v_e_2332_, 8);
lean_inc(v_line_2355_);
v_column_2356_ = lean_ctor_get(v_e_2332_, 9);
lean_inc(v_column_2356_);
lean_dec_ref(v_e_2332_);
v___x_2357_ = lean_array_push(v_address_2333_, v_address_2347_);
v___x_2358_ = lean_array_push(v_inlineDepth_2334_, v_inlineDepth_2348_);
v___x_2359_ = lean_array_push(v_category_2335_, v_category_2349_);
v___x_2360_ = lean_array_push(v_subcategory_2336_, v_subcategory_2350_);
v___x_2361_ = lean_array_push(v_func_2337_, v_func_2351_);
v___x_2362_ = lean_array_push(v_nativeSymbol_2338_, v_nativeSymbol_2352_);
v___x_2363_ = lean_array_push(v_innerWindowID_2339_, v_innerWindowID_2353_);
v___x_2364_ = lean_array_push(v_implementation_2340_, v_implementation_2354_);
v___x_2365_ = lean_array_push(v_line_2341_, v_line_2355_);
v___x_2366_ = lean_array_push(v_column_2342_, v_column_2356_);
v___x_2367_ = lean_unsigned_to_nat(1u);
v___x_2368_ = lean_nat_add(v_length_2343_, v___x_2367_);
lean_dec(v_length_2343_);
if (v_isShared_2346_ == 0)
{
lean_ctor_set(v___x_2345_, 10, v___x_2368_);
lean_ctor_set(v___x_2345_, 9, v___x_2366_);
lean_ctor_set(v___x_2345_, 8, v___x_2365_);
lean_ctor_set(v___x_2345_, 7, v___x_2364_);
lean_ctor_set(v___x_2345_, 6, v___x_2363_);
lean_ctor_set(v___x_2345_, 5, v___x_2362_);
lean_ctor_set(v___x_2345_, 4, v___x_2361_);
lean_ctor_set(v___x_2345_, 3, v___x_2360_);
lean_ctor_set(v___x_2345_, 2, v___x_2359_);
lean_ctor_set(v___x_2345_, 1, v___x_2358_);
lean_ctor_set(v___x_2345_, 0, v___x_2357_);
v___x_2370_ = v___x_2345_;
goto v_reusejp_2369_;
}
else
{
lean_object* v_reuseFailAlloc_2371_; 
v_reuseFailAlloc_2371_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_2371_, 0, v___x_2357_);
lean_ctor_set(v_reuseFailAlloc_2371_, 1, v___x_2358_);
lean_ctor_set(v_reuseFailAlloc_2371_, 2, v___x_2359_);
lean_ctor_set(v_reuseFailAlloc_2371_, 3, v___x_2360_);
lean_ctor_set(v_reuseFailAlloc_2371_, 4, v___x_2361_);
lean_ctor_set(v_reuseFailAlloc_2371_, 5, v___x_2362_);
lean_ctor_set(v_reuseFailAlloc_2371_, 6, v___x_2363_);
lean_ctor_set(v_reuseFailAlloc_2371_, 7, v___x_2364_);
lean_ctor_set(v_reuseFailAlloc_2371_, 8, v___x_2365_);
lean_ctor_set(v_reuseFailAlloc_2371_, 9, v___x_2366_);
lean_ctor_set(v_reuseFailAlloc_2371_, 10, v___x_2368_);
v___x_2370_ = v_reuseFailAlloc_2371_;
goto v_reusejp_2369_;
}
v_reusejp_2369_:
{
return v___x_2370_;
}
}
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__3(void){
_start:
{
uint8_t v___x_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; 
v___x_2379_ = 1;
v___x_2380_ = ((lean_object*)(l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__2));
v___x_2381_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2380_, v___x_2379_);
return v___x_2381_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4(void){
_start:
{
lean_object* v___x_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; 
v___x_2382_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_2383_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__3);
v___x_2384_ = lean_string_append(v___x_2383_, v___x_2382_);
return v___x_2384_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__6(void){
_start:
{
uint8_t v___x_2387_; lean_object* v___x_2388_; lean_object* v___x_2389_; 
v___x_2387_ = 1;
v___x_2388_ = ((lean_object*)(l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__5));
v___x_2389_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2388_, v___x_2387_);
return v___x_2389_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__7(void){
_start:
{
lean_object* v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; 
v___x_2390_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__6, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__6);
v___x_2391_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4);
v___x_2392_ = lean_string_append(v___x_2391_, v___x_2390_);
return v___x_2392_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__8(void){
_start:
{
lean_object* v___x_2393_; lean_object* v___x_2394_; lean_object* v___x_2395_; 
v___x_2393_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2394_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__7, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__7);
v___x_2395_ = lean_string_append(v___x_2394_, v___x_2393_);
return v___x_2395_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__9(void){
_start:
{
lean_object* v___x_2396_; lean_object* v___x_2397_; lean_object* v___x_2398_; 
v___x_2396_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9);
v___x_2397_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4);
v___x_2398_ = lean_string_append(v___x_2397_, v___x_2396_);
return v___x_2398_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__10(void){
_start:
{
lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; 
v___x_2399_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2400_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__9, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__9_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__9);
v___x_2401_ = lean_string_append(v___x_2400_, v___x_2399_);
return v___x_2401_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__11(void){
_start:
{
lean_object* v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; 
v___x_2402_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26);
v___x_2403_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4);
v___x_2404_ = lean_string_append(v___x_2403_, v___x_2402_);
return v___x_2404_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__12(void){
_start:
{
lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; 
v___x_2405_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2406_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__11, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__11_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__11);
v___x_2407_ = lean_string_append(v___x_2406_, v___x_2405_);
return v___x_2407_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson(lean_object* v_json_2408_){
_start:
{
lean_object* v___x_2409_; lean_object* v___x_2410_; 
v___x_2409_ = ((lean_object*)(l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__0));
lean_inc(v_json_2408_);
v___x_2410_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(v_json_2408_, v___x_2409_);
if (lean_obj_tag(v___x_2410_) == 0)
{
lean_object* v_a_2411_; lean_object* v___x_2413_; uint8_t v_isShared_2414_; uint8_t v_isSharedCheck_2420_; 
lean_dec(v_json_2408_);
v_a_2411_ = lean_ctor_get(v___x_2410_, 0);
v_isSharedCheck_2420_ = !lean_is_exclusive(v___x_2410_);
if (v_isSharedCheck_2420_ == 0)
{
v___x_2413_ = v___x_2410_;
v_isShared_2414_ = v_isSharedCheck_2420_;
goto v_resetjp_2412_;
}
else
{
lean_inc(v_a_2411_);
lean_dec(v___x_2410_);
v___x_2413_ = lean_box(0);
v_isShared_2414_ = v_isSharedCheck_2420_;
goto v_resetjp_2412_;
}
v_resetjp_2412_:
{
lean_object* v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2418_; 
v___x_2415_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__8, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__8_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__8);
v___x_2416_ = lean_string_append(v___x_2415_, v_a_2411_);
lean_dec(v_a_2411_);
if (v_isShared_2414_ == 0)
{
lean_ctor_set(v___x_2413_, 0, v___x_2416_);
v___x_2418_ = v___x_2413_;
goto v_reusejp_2417_;
}
else
{
lean_object* v_reuseFailAlloc_2419_; 
v_reuseFailAlloc_2419_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2419_, 0, v___x_2416_);
v___x_2418_ = v_reuseFailAlloc_2419_;
goto v_reusejp_2417_;
}
v_reusejp_2417_:
{
return v___x_2418_;
}
}
}
else
{
lean_object* v_a_2421_; lean_object* v___x_2422_; lean_object* v___x_2423_; 
v_a_2421_ = lean_ctor_get(v___x_2410_, 0);
lean_inc(v_a_2421_);
lean_dec_ref_known(v___x_2410_, 1);
v___x_2422_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0));
lean_inc(v_json_2408_);
v___x_2423_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(v_json_2408_, v___x_2422_);
if (lean_obj_tag(v___x_2423_) == 0)
{
lean_object* v_a_2424_; lean_object* v___x_2426_; uint8_t v_isShared_2427_; uint8_t v_isSharedCheck_2433_; 
lean_dec(v_a_2421_);
lean_dec(v_json_2408_);
v_a_2424_ = lean_ctor_get(v___x_2423_, 0);
v_isSharedCheck_2433_ = !lean_is_exclusive(v___x_2423_);
if (v_isSharedCheck_2433_ == 0)
{
v___x_2426_ = v___x_2423_;
v_isShared_2427_ = v_isSharedCheck_2433_;
goto v_resetjp_2425_;
}
else
{
lean_inc(v_a_2424_);
lean_dec(v___x_2423_);
v___x_2426_ = lean_box(0);
v_isShared_2427_ = v_isSharedCheck_2433_;
goto v_resetjp_2425_;
}
v_resetjp_2425_:
{
lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2431_; 
v___x_2428_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__10, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__10_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__10);
v___x_2429_ = lean_string_append(v___x_2428_, v_a_2424_);
lean_dec(v_a_2424_);
if (v_isShared_2427_ == 0)
{
lean_ctor_set(v___x_2426_, 0, v___x_2429_);
v___x_2431_ = v___x_2426_;
goto v_reusejp_2430_;
}
else
{
lean_object* v_reuseFailAlloc_2432_; 
v_reuseFailAlloc_2432_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2432_, 0, v___x_2429_);
v___x_2431_ = v_reuseFailAlloc_2432_;
goto v_reusejp_2430_;
}
v_reusejp_2430_:
{
return v___x_2431_;
}
}
}
else
{
lean_object* v_a_2434_; lean_object* v___x_2435_; lean_object* v___x_2436_; 
v_a_2434_ = lean_ctor_get(v___x_2423_, 0);
lean_inc(v_a_2434_);
lean_dec_ref_known(v___x_2423_, 1);
v___x_2435_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_2436_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(v_json_2408_, v___x_2435_);
if (lean_obj_tag(v___x_2436_) == 0)
{
lean_object* v_a_2437_; lean_object* v___x_2439_; uint8_t v_isShared_2440_; uint8_t v_isSharedCheck_2446_; 
lean_dec(v_a_2434_);
lean_dec(v_a_2421_);
v_a_2437_ = lean_ctor_get(v___x_2436_, 0);
v_isSharedCheck_2446_ = !lean_is_exclusive(v___x_2436_);
if (v_isSharedCheck_2446_ == 0)
{
v___x_2439_ = v___x_2436_;
v_isShared_2440_ = v_isSharedCheck_2446_;
goto v_resetjp_2438_;
}
else
{
lean_inc(v_a_2437_);
lean_dec(v___x_2436_);
v___x_2439_ = lean_box(0);
v_isShared_2440_ = v_isSharedCheck_2446_;
goto v_resetjp_2438_;
}
v_resetjp_2438_:
{
lean_object* v___x_2441_; lean_object* v___x_2442_; lean_object* v___x_2444_; 
v___x_2441_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__12, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__12_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__12);
v___x_2442_ = lean_string_append(v___x_2441_, v_a_2437_);
lean_dec(v_a_2437_);
if (v_isShared_2440_ == 0)
{
lean_ctor_set(v___x_2439_, 0, v___x_2442_);
v___x_2444_ = v___x_2439_;
goto v_reusejp_2443_;
}
else
{
lean_object* v_reuseFailAlloc_2445_; 
v_reuseFailAlloc_2445_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2445_, 0, v___x_2442_);
v___x_2444_ = v_reuseFailAlloc_2445_;
goto v_reusejp_2443_;
}
v_reusejp_2443_:
{
return v___x_2444_;
}
}
}
else
{
lean_object* v_a_2447_; lean_object* v___x_2449_; uint8_t v_isShared_2450_; uint8_t v_isSharedCheck_2455_; 
v_a_2447_ = lean_ctor_get(v___x_2436_, 0);
v_isSharedCheck_2455_ = !lean_is_exclusive(v___x_2436_);
if (v_isSharedCheck_2455_ == 0)
{
v___x_2449_ = v___x_2436_;
v_isShared_2450_ = v_isSharedCheck_2455_;
goto v_resetjp_2448_;
}
else
{
lean_inc(v_a_2447_);
lean_dec(v___x_2436_);
v___x_2449_ = lean_box(0);
v_isShared_2450_ = v_isSharedCheck_2455_;
goto v_resetjp_2448_;
}
v_resetjp_2448_:
{
lean_object* v___x_2451_; lean_object* v___x_2453_; 
v___x_2451_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2451_, 0, v_a_2421_);
lean_ctor_set(v___x_2451_, 1, v_a_2434_);
lean_ctor_set(v___x_2451_, 2, v_a_2447_);
if (v_isShared_2450_ == 0)
{
lean_ctor_set(v___x_2449_, 0, v___x_2451_);
v___x_2453_ = v___x_2449_;
goto v_reusejp_2452_;
}
else
{
lean_object* v_reuseFailAlloc_2454_; 
v_reuseFailAlloc_2454_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2454_, 0, v___x_2451_);
v___x_2453_ = v_reuseFailAlloc_2454_;
goto v_reusejp_2452_;
}
v_reusejp_2452_:
{
return v___x_2453_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonRawMarkerTable_toJson(lean_object* v_x_2458_){
_start:
{
lean_object* v_data_2459_; lean_object* v_name_2460_; lean_object* v_length_2461_; lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; lean_object* v___x_2480_; lean_object* v___x_2481_; 
v_data_2459_ = lean_ctor_get(v_x_2458_, 0);
lean_inc_ref(v_data_2459_);
v_name_2460_ = lean_ctor_get(v_x_2458_, 1);
lean_inc_ref(v_name_2460_);
v_length_2461_ = lean_ctor_get(v_x_2458_, 2);
lean_inc(v_length_2461_);
lean_dec_ref(v_x_2458_);
v___x_2462_ = ((lean_object*)(l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__0));
v___x_2463_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1(v_data_2459_);
v___x_2464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2464_, 0, v___x_2462_);
lean_ctor_set(v___x_2464_, 1, v___x_2463_);
v___x_2465_ = lean_box(0);
v___x_2466_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2466_, 0, v___x_2464_);
lean_ctor_set(v___x_2466_, 1, v___x_2465_);
v___x_2467_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0));
v___x_2468_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1(v_name_2460_);
v___x_2469_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2469_, 0, v___x_2467_);
lean_ctor_set(v___x_2469_, 1, v___x_2468_);
v___x_2470_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2470_, 0, v___x_2469_);
lean_ctor_set(v___x_2470_, 1, v___x_2465_);
v___x_2471_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_2472_ = l_Lean_JsonNumber_fromNat(v_length_2461_);
v___x_2473_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2473_, 0, v___x_2472_);
v___x_2474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2474_, 0, v___x_2471_);
lean_ctor_set(v___x_2474_, 1, v___x_2473_);
v___x_2475_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2475_, 0, v___x_2474_);
lean_ctor_set(v___x_2475_, 1, v___x_2465_);
v___x_2476_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2476_, 0, v___x_2475_);
lean_ctor_set(v___x_2476_, 1, v___x_2465_);
v___x_2477_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2477_, 0, v___x_2470_);
lean_ctor_set(v___x_2477_, 1, v___x_2476_);
v___x_2478_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2478_, 0, v___x_2466_);
lean_ctor_set(v___x_2478_, 1, v___x_2477_);
v___x_2479_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_2480_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_2478_, v___x_2479_);
v___x_2481_ = l_Lean_Json_mkObj(v___x_2480_);
lean_dec(v___x_2480_);
return v___x_2481_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__3(void){
_start:
{
uint8_t v___x_2490_; lean_object* v___x_2491_; lean_object* v___x_2492_; 
v___x_2490_ = 1;
v___x_2491_ = ((lean_object*)(l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__2));
v___x_2492_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2491_, v___x_2490_);
return v___x_2492_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__4(void){
_start:
{
lean_object* v___x_2493_; lean_object* v___x_2494_; lean_object* v___x_2495_; 
v___x_2493_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_2494_ = lean_obj_once(&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__3);
v___x_2495_ = lean_string_append(v___x_2494_, v___x_2493_);
return v___x_2495_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__6(void){
_start:
{
uint8_t v___x_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; 
v___x_2498_ = 1;
v___x_2499_ = ((lean_object*)(l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__5));
v___x_2500_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2499_, v___x_2498_);
return v___x_2500_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__7(void){
_start:
{
lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; 
v___x_2501_ = lean_obj_once(&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__6, &l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__6);
v___x_2502_ = lean_obj_once(&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__4);
v___x_2503_ = lean_string_append(v___x_2502_, v___x_2501_);
return v___x_2503_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__8(void){
_start:
{
lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; 
v___x_2504_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2505_ = lean_obj_once(&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__7, &l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__7);
v___x_2506_ = lean_string_append(v___x_2505_, v___x_2504_);
return v___x_2506_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__9(void){
_start:
{
lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; 
v___x_2507_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26);
v___x_2508_ = lean_obj_once(&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__4);
v___x_2509_ = lean_string_append(v___x_2508_, v___x_2507_);
return v___x_2509_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__10(void){
_start:
{
lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; 
v___x_2510_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2511_ = lean_obj_once(&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__9, &l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__9_once, _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__9);
v___x_2512_ = lean_string_append(v___x_2511_, v___x_2510_);
return v___x_2512_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonResourceTable_fromJson(lean_object* v_json_2513_){
_start:
{
lean_object* v___x_2514_; lean_object* v___x_2515_; 
v___x_2514_ = ((lean_object*)(l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__0));
lean_inc(v_json_2513_);
v___x_2515_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(v_json_2513_, v___x_2514_);
if (lean_obj_tag(v___x_2515_) == 0)
{
lean_object* v_a_2516_; lean_object* v___x_2518_; uint8_t v_isShared_2519_; uint8_t v_isSharedCheck_2525_; 
lean_dec(v_json_2513_);
v_a_2516_ = lean_ctor_get(v___x_2515_, 0);
v_isSharedCheck_2525_ = !lean_is_exclusive(v___x_2515_);
if (v_isSharedCheck_2525_ == 0)
{
v___x_2518_ = v___x_2515_;
v_isShared_2519_ = v_isSharedCheck_2525_;
goto v_resetjp_2517_;
}
else
{
lean_inc(v_a_2516_);
lean_dec(v___x_2515_);
v___x_2518_ = lean_box(0);
v_isShared_2519_ = v_isSharedCheck_2525_;
goto v_resetjp_2517_;
}
v_resetjp_2517_:
{
lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2523_; 
v___x_2520_ = lean_obj_once(&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__8, &l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__8_once, _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__8);
v___x_2521_ = lean_string_append(v___x_2520_, v_a_2516_);
lean_dec(v_a_2516_);
if (v_isShared_2519_ == 0)
{
lean_ctor_set(v___x_2518_, 0, v___x_2521_);
v___x_2523_ = v___x_2518_;
goto v_reusejp_2522_;
}
else
{
lean_object* v_reuseFailAlloc_2524_; 
v_reuseFailAlloc_2524_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2524_, 0, v___x_2521_);
v___x_2523_ = v_reuseFailAlloc_2524_;
goto v_reusejp_2522_;
}
v_reusejp_2522_:
{
return v___x_2523_;
}
}
}
else
{
lean_object* v_a_2526_; lean_object* v___x_2527_; lean_object* v___x_2528_; 
v_a_2526_ = lean_ctor_get(v___x_2515_, 0);
lean_inc(v_a_2526_);
lean_dec_ref_known(v___x_2515_, 1);
v___x_2527_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_2528_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(v_json_2513_, v___x_2527_);
if (lean_obj_tag(v___x_2528_) == 0)
{
lean_object* v_a_2529_; lean_object* v___x_2531_; uint8_t v_isShared_2532_; uint8_t v_isSharedCheck_2538_; 
lean_dec(v_a_2526_);
v_a_2529_ = lean_ctor_get(v___x_2528_, 0);
v_isSharedCheck_2538_ = !lean_is_exclusive(v___x_2528_);
if (v_isSharedCheck_2538_ == 0)
{
v___x_2531_ = v___x_2528_;
v_isShared_2532_ = v_isSharedCheck_2538_;
goto v_resetjp_2530_;
}
else
{
lean_inc(v_a_2529_);
lean_dec(v___x_2528_);
v___x_2531_ = lean_box(0);
v_isShared_2532_ = v_isSharedCheck_2538_;
goto v_resetjp_2530_;
}
v_resetjp_2530_:
{
lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v___x_2536_; 
v___x_2533_ = lean_obj_once(&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__10, &l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__10_once, _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__10);
v___x_2534_ = lean_string_append(v___x_2533_, v_a_2529_);
lean_dec(v_a_2529_);
if (v_isShared_2532_ == 0)
{
lean_ctor_set(v___x_2531_, 0, v___x_2534_);
v___x_2536_ = v___x_2531_;
goto v_reusejp_2535_;
}
else
{
lean_object* v_reuseFailAlloc_2537_; 
v_reuseFailAlloc_2537_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2537_, 0, v___x_2534_);
v___x_2536_ = v_reuseFailAlloc_2537_;
goto v_reusejp_2535_;
}
v_reusejp_2535_:
{
return v___x_2536_;
}
}
}
else
{
lean_object* v_a_2539_; lean_object* v___x_2541_; uint8_t v_isShared_2542_; uint8_t v_isSharedCheck_2547_; 
v_a_2539_ = lean_ctor_get(v___x_2528_, 0);
v_isSharedCheck_2547_ = !lean_is_exclusive(v___x_2528_);
if (v_isSharedCheck_2547_ == 0)
{
v___x_2541_ = v___x_2528_;
v_isShared_2542_ = v_isSharedCheck_2547_;
goto v_resetjp_2540_;
}
else
{
lean_inc(v_a_2539_);
lean_dec(v___x_2528_);
v___x_2541_ = lean_box(0);
v_isShared_2542_ = v_isSharedCheck_2547_;
goto v_resetjp_2540_;
}
v_resetjp_2540_:
{
lean_object* v___x_2543_; lean_object* v___x_2545_; 
v___x_2543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2543_, 0, v_a_2526_);
lean_ctor_set(v___x_2543_, 1, v_a_2539_);
if (v_isShared_2542_ == 0)
{
lean_ctor_set(v___x_2541_, 0, v___x_2543_);
v___x_2545_ = v___x_2541_;
goto v_reusejp_2544_;
}
else
{
lean_object* v_reuseFailAlloc_2546_; 
v_reuseFailAlloc_2546_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2546_, 0, v___x_2543_);
v___x_2545_ = v_reuseFailAlloc_2546_;
goto v_reusejp_2544_;
}
v_reusejp_2544_:
{
return v___x_2545_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonResourceTable_toJson(lean_object* v_x_2550_){
_start:
{
lean_object* v_type_2551_; lean_object* v_length_2552_; lean_object* v___x_2554_; uint8_t v_isShared_2555_; uint8_t v_isSharedCheck_2573_; 
v_type_2551_ = lean_ctor_get(v_x_2550_, 0);
v_length_2552_ = lean_ctor_get(v_x_2550_, 1);
v_isSharedCheck_2573_ = !lean_is_exclusive(v_x_2550_);
if (v_isSharedCheck_2573_ == 0)
{
v___x_2554_ = v_x_2550_;
v_isShared_2555_ = v_isSharedCheck_2573_;
goto v_resetjp_2553_;
}
else
{
lean_inc(v_length_2552_);
lean_inc(v_type_2551_);
lean_dec(v_x_2550_);
v___x_2554_ = lean_box(0);
v_isShared_2555_ = v_isSharedCheck_2573_;
goto v_resetjp_2553_;
}
v_resetjp_2553_:
{
lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2559_; 
v___x_2556_ = ((lean_object*)(l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__0));
v___x_2557_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1(v_type_2551_);
if (v_isShared_2555_ == 0)
{
lean_ctor_set(v___x_2554_, 1, v___x_2557_);
lean_ctor_set(v___x_2554_, 0, v___x_2556_);
v___x_2559_ = v___x_2554_;
goto v_reusejp_2558_;
}
else
{
lean_object* v_reuseFailAlloc_2572_; 
v_reuseFailAlloc_2572_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2572_, 0, v___x_2556_);
lean_ctor_set(v_reuseFailAlloc_2572_, 1, v___x_2557_);
v___x_2559_ = v_reuseFailAlloc_2572_;
goto v_reusejp_2558_;
}
v_reusejp_2558_:
{
lean_object* v___x_2560_; lean_object* v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; lean_object* v___x_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; 
v___x_2560_ = lean_box(0);
v___x_2561_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2561_, 0, v___x_2559_);
lean_ctor_set(v___x_2561_, 1, v___x_2560_);
v___x_2562_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_2563_ = l_Lean_JsonNumber_fromNat(v_length_2552_);
v___x_2564_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2564_, 0, v___x_2563_);
v___x_2565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2565_, 0, v___x_2562_);
lean_ctor_set(v___x_2565_, 1, v___x_2564_);
v___x_2566_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2566_, 0, v___x_2565_);
lean_ctor_set(v___x_2566_, 1, v___x_2560_);
v___x_2567_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2567_, 0, v___x_2566_);
lean_ctor_set(v___x_2567_, 1, v___x_2560_);
v___x_2568_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2568_, 0, v___x_2561_);
lean_ctor_set(v___x_2568_, 1, v___x_2567_);
v___x_2569_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_2570_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_2568_, v___x_2569_);
v___x_2571_ = l_Lean_Json_mkObj(v___x_2570_);
lean_dec(v___x_2570_);
return v___x_2571_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__0(lean_object* v_j_2576_, lean_object* v_k_2577_){
_start:
{
lean_object* v___x_2578_; lean_object* v___x_2579_; 
v___x_2578_ = l_Lean_Json_getObjValD(v_j_2576_, v_k_2577_);
v___x_2579_ = l_Lean_Json_getBool_x3f(v___x_2578_);
lean_dec(v___x_2578_);
return v___x_2579_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__0___boxed(lean_object* v_j_2580_, lean_object* v_k_2581_){
_start:
{
lean_object* v_res_2582_; 
v_res_2582_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__0(v_j_2580_, v_k_2581_);
lean_dec_ref(v_k_2581_);
return v_res_2582_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__1(lean_object* v_j_2583_, lean_object* v_k_2584_){
_start:
{
lean_object* v___x_2585_; lean_object* v___x_2586_; 
v___x_2585_ = l_Lean_Json_getObjValD(v_j_2583_, v_k_2584_);
v___x_2586_ = l_Lean_Firefox_instFromJsonSamplesTable_fromJson(v___x_2585_);
return v___x_2586_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__1___boxed(lean_object* v_j_2587_, lean_object* v_k_2588_){
_start:
{
lean_object* v_res_2589_; 
v_res_2589_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__1(v_j_2587_, v_k_2588_);
lean_dec_ref(v_k_2588_);
return v_res_2589_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__2(lean_object* v_j_2590_, lean_object* v_k_2591_){
_start:
{
lean_object* v___x_2592_; lean_object* v___x_2593_; 
v___x_2592_ = l_Lean_Json_getObjValD(v_j_2590_, v_k_2591_);
v___x_2593_ = l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson(v___x_2592_);
return v___x_2593_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__2___boxed(lean_object* v_j_2594_, lean_object* v_k_2595_){
_start:
{
lean_object* v_res_2596_; 
v_res_2596_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__2(v_j_2594_, v_k_2595_);
lean_dec_ref(v_k_2595_);
return v_res_2596_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__3(lean_object* v_j_2597_, lean_object* v_k_2598_){
_start:
{
lean_object* v___x_2599_; lean_object* v___x_2600_; 
v___x_2599_ = l_Lean_Json_getObjValD(v_j_2597_, v_k_2598_);
v___x_2600_ = l_Lean_Firefox_instFromJsonStackTable_fromJson(v___x_2599_);
return v___x_2600_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__3___boxed(lean_object* v_j_2601_, lean_object* v_k_2602_){
_start:
{
lean_object* v_res_2603_; 
v_res_2603_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__3(v_j_2601_, v_k_2602_);
lean_dec_ref(v_k_2602_);
return v_res_2603_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__4(lean_object* v_j_2604_, lean_object* v_k_2605_){
_start:
{
lean_object* v___x_2606_; lean_object* v___x_2607_; 
v___x_2606_ = l_Lean_Json_getObjValD(v_j_2604_, v_k_2605_);
v___x_2607_ = l_Lean_Firefox_instFromJsonFrameTable_fromJson(v___x_2606_);
return v___x_2607_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__4___boxed(lean_object* v_j_2608_, lean_object* v_k_2609_){
_start:
{
lean_object* v_res_2610_; 
v_res_2610_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__4(v_j_2608_, v_k_2609_);
lean_dec_ref(v_k_2609_);
return v_res_2610_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__5(lean_object* v_j_2611_, lean_object* v_k_2612_){
_start:
{
lean_object* v___x_2613_; lean_object* v___x_2614_; 
v___x_2613_ = l_Lean_Json_getObjValD(v_j_2611_, v_k_2612_);
v___x_2614_ = l_Lean_Firefox_instFromJsonResourceTable_fromJson(v___x_2613_);
return v___x_2614_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__5___boxed(lean_object* v_j_2615_, lean_object* v_k_2616_){
_start:
{
lean_object* v_res_2617_; 
v_res_2617_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__5(v_j_2615_, v_k_2616_);
lean_dec_ref(v_k_2616_);
return v_res_2617_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__6(lean_object* v_j_2618_, lean_object* v_k_2619_){
_start:
{
lean_object* v___x_2620_; lean_object* v___x_2621_; 
v___x_2620_ = l_Lean_Json_getObjValD(v_j_2618_, v_k_2619_);
v___x_2621_ = l_Lean_Firefox_instFromJsonFuncTable_fromJson(v___x_2620_);
return v___x_2621_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__6___boxed(lean_object* v_j_2622_, lean_object* v_k_2623_){
_start:
{
lean_object* v_res_2624_; 
v_res_2624_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__6(v_j_2622_, v_k_2623_);
lean_dec_ref(v_k_2623_);
return v_res_2624_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__2(void){
_start:
{
uint8_t v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; 
v___x_2630_ = 1;
v___x_2631_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__1));
v___x_2632_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2631_, v___x_2630_);
return v___x_2632_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3(void){
_start:
{
lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; 
v___x_2633_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_2634_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__2, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__2_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__2);
v___x_2635_ = lean_string_append(v___x_2634_, v___x_2633_);
return v___x_2635_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__4(void){
_start:
{
lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; 
v___x_2636_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9);
v___x_2637_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2638_ = lean_string_append(v___x_2637_, v___x_2636_);
return v___x_2638_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__5(void){
_start:
{
lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; 
v___x_2639_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2640_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__4, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__4);
v___x_2641_ = lean_string_append(v___x_2640_, v___x_2639_);
return v___x_2641_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__6(void){
_start:
{
lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; 
v___x_2642_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__21, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__21_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__21);
v___x_2643_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2644_ = lean_string_append(v___x_2643_, v___x_2642_);
return v___x_2644_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__7(void){
_start:
{
lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; 
v___x_2645_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2646_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__6, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__6);
v___x_2647_ = lean_string_append(v___x_2646_, v___x_2645_);
return v___x_2647_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__10(void){
_start:
{
uint8_t v___x_2651_; lean_object* v___x_2652_; lean_object* v___x_2653_; 
v___x_2651_ = 1;
v___x_2652_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__9));
v___x_2653_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2652_, v___x_2651_);
return v___x_2653_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__11(void){
_start:
{
lean_object* v___x_2654_; lean_object* v___x_2655_; lean_object* v___x_2656_; 
v___x_2654_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__10, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__10_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__10);
v___x_2655_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2656_ = lean_string_append(v___x_2655_, v___x_2654_);
return v___x_2656_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__12(void){
_start:
{
lean_object* v___x_2657_; lean_object* v___x_2658_; lean_object* v___x_2659_; 
v___x_2657_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2658_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__11, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__11_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__11);
v___x_2659_ = lean_string_append(v___x_2658_, v___x_2657_);
return v___x_2659_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__15(void){
_start:
{
uint8_t v___x_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; 
v___x_2663_ = 1;
v___x_2664_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__14));
v___x_2665_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2664_, v___x_2663_);
return v___x_2665_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__16(void){
_start:
{
lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; 
v___x_2666_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__15, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__15_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__15);
v___x_2667_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2668_ = lean_string_append(v___x_2667_, v___x_2666_);
return v___x_2668_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__17(void){
_start:
{
lean_object* v___x_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; 
v___x_2669_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2670_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__16, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__16_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__16);
v___x_2671_ = lean_string_append(v___x_2670_, v___x_2669_);
return v___x_2671_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__20(void){
_start:
{
uint8_t v___x_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; 
v___x_2675_ = 1;
v___x_2676_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__19));
v___x_2677_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2676_, v___x_2675_);
return v___x_2677_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__21(void){
_start:
{
lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; 
v___x_2678_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__20, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__20_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__20);
v___x_2679_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2680_ = lean_string_append(v___x_2679_, v___x_2678_);
return v___x_2680_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__22(void){
_start:
{
lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; 
v___x_2681_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2682_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__21, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__21_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__21);
v___x_2683_ = lean_string_append(v___x_2682_, v___x_2681_);
return v___x_2683_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__25(void){
_start:
{
uint8_t v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; 
v___x_2687_ = 1;
v___x_2688_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__24));
v___x_2689_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2688_, v___x_2687_);
return v___x_2689_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__26(void){
_start:
{
lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; 
v___x_2690_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__25, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__25_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__25);
v___x_2691_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2692_ = lean_string_append(v___x_2691_, v___x_2690_);
return v___x_2692_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__27(void){
_start:
{
lean_object* v___x_2693_; lean_object* v___x_2694_; lean_object* v___x_2695_; 
v___x_2693_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2694_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__26, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__26_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__26);
v___x_2695_ = lean_string_append(v___x_2694_, v___x_2693_);
return v___x_2695_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__30(void){
_start:
{
uint8_t v___x_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; 
v___x_2699_ = 1;
v___x_2700_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__29));
v___x_2701_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2700_, v___x_2699_);
return v___x_2701_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__31(void){
_start:
{
lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; 
v___x_2702_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__30, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__30_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__30);
v___x_2703_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2704_ = lean_string_append(v___x_2703_, v___x_2702_);
return v___x_2704_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__32(void){
_start:
{
lean_object* v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2707_; 
v___x_2705_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2706_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__31, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__31_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__31);
v___x_2707_ = lean_string_append(v___x_2706_, v___x_2705_);
return v___x_2707_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__35(void){
_start:
{
uint8_t v___x_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; 
v___x_2711_ = 1;
v___x_2712_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__34));
v___x_2713_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2712_, v___x_2711_);
return v___x_2713_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__36(void){
_start:
{
lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; 
v___x_2714_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__35, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__35_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__35);
v___x_2715_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2716_ = lean_string_append(v___x_2715_, v___x_2714_);
return v___x_2716_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__37(void){
_start:
{
lean_object* v___x_2717_; lean_object* v___x_2718_; lean_object* v___x_2719_; 
v___x_2717_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2718_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__36, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__36_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__36);
v___x_2719_ = lean_string_append(v___x_2718_, v___x_2717_);
return v___x_2719_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__40(void){
_start:
{
uint8_t v___x_2723_; lean_object* v___x_2724_; lean_object* v___x_2725_; 
v___x_2723_ = 1;
v___x_2724_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__39));
v___x_2725_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2724_, v___x_2723_);
return v___x_2725_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__41(void){
_start:
{
lean_object* v___x_2726_; lean_object* v___x_2727_; lean_object* v___x_2728_; 
v___x_2726_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__40, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__40_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__40);
v___x_2727_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2728_ = lean_string_append(v___x_2727_, v___x_2726_);
return v___x_2728_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__42(void){
_start:
{
lean_object* v___x_2729_; lean_object* v___x_2730_; lean_object* v___x_2731_; 
v___x_2729_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2730_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__41, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__41_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__41);
v___x_2731_ = lean_string_append(v___x_2730_, v___x_2729_);
return v___x_2731_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__45(void){
_start:
{
uint8_t v___x_2735_; lean_object* v___x_2736_; lean_object* v___x_2737_; 
v___x_2735_ = 1;
v___x_2736_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__44));
v___x_2737_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2736_, v___x_2735_);
return v___x_2737_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__46(void){
_start:
{
lean_object* v___x_2738_; lean_object* v___x_2739_; lean_object* v___x_2740_; 
v___x_2738_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__45, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__45_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__45);
v___x_2739_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2740_ = lean_string_append(v___x_2739_, v___x_2738_);
return v___x_2740_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__47(void){
_start:
{
lean_object* v___x_2741_; lean_object* v___x_2742_; lean_object* v___x_2743_; 
v___x_2741_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2742_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__46, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__46_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__46);
v___x_2743_ = lean_string_append(v___x_2742_, v___x_2741_);
return v___x_2743_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__50(void){
_start:
{
uint8_t v___x_2747_; lean_object* v___x_2748_; lean_object* v___x_2749_; 
v___x_2747_ = 1;
v___x_2748_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__49));
v___x_2749_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2748_, v___x_2747_);
return v___x_2749_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__51(void){
_start:
{
lean_object* v___x_2750_; lean_object* v___x_2751_; lean_object* v___x_2752_; 
v___x_2750_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__50, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__50_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__50);
v___x_2751_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2752_ = lean_string_append(v___x_2751_, v___x_2750_);
return v___x_2752_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__52(void){
_start:
{
lean_object* v___x_2753_; lean_object* v___x_2754_; lean_object* v___x_2755_; 
v___x_2753_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2754_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__51, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__51_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__51);
v___x_2755_ = lean_string_append(v___x_2754_, v___x_2753_);
return v___x_2755_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonThread_fromJson(lean_object* v_json_2756_){
_start:
{
lean_object* v___x_2757_; lean_object* v___x_2758_; 
v___x_2757_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0));
lean_inc(v_json_2756_);
v___x_2758_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(v_json_2756_, v___x_2757_);
if (lean_obj_tag(v___x_2758_) == 0)
{
lean_object* v_a_2759_; lean_object* v___x_2761_; uint8_t v_isShared_2762_; uint8_t v_isSharedCheck_2768_; 
lean_dec(v_json_2756_);
v_a_2759_ = lean_ctor_get(v___x_2758_, 0);
v_isSharedCheck_2768_ = !lean_is_exclusive(v___x_2758_);
if (v_isSharedCheck_2768_ == 0)
{
v___x_2761_ = v___x_2758_;
v_isShared_2762_ = v_isSharedCheck_2768_;
goto v_resetjp_2760_;
}
else
{
lean_inc(v_a_2759_);
lean_dec(v___x_2758_);
v___x_2761_ = lean_box(0);
v_isShared_2762_ = v_isSharedCheck_2768_;
goto v_resetjp_2760_;
}
v_resetjp_2760_:
{
lean_object* v___x_2763_; lean_object* v___x_2764_; lean_object* v___x_2766_; 
v___x_2763_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__5, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__5_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__5);
v___x_2764_ = lean_string_append(v___x_2763_, v_a_2759_);
lean_dec(v_a_2759_);
if (v_isShared_2762_ == 0)
{
lean_ctor_set(v___x_2761_, 0, v___x_2764_);
v___x_2766_ = v___x_2761_;
goto v_reusejp_2765_;
}
else
{
lean_object* v_reuseFailAlloc_2767_; 
v_reuseFailAlloc_2767_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2767_, 0, v___x_2764_);
v___x_2766_ = v_reuseFailAlloc_2767_;
goto v_reusejp_2765_;
}
v_reusejp_2765_:
{
return v___x_2766_;
}
}
}
else
{
lean_object* v_a_2769_; lean_object* v___x_2770_; lean_object* v___x_2771_; 
v_a_2769_ = lean_ctor_get(v___x_2758_, 0);
lean_inc(v_a_2769_);
lean_dec_ref_known(v___x_2758_, 1);
v___x_2770_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__19));
lean_inc(v_json_2756_);
v___x_2771_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(v_json_2756_, v___x_2770_);
if (lean_obj_tag(v___x_2771_) == 0)
{
lean_object* v_a_2772_; lean_object* v___x_2774_; uint8_t v_isShared_2775_; uint8_t v_isSharedCheck_2781_; 
lean_dec(v_a_2769_);
lean_dec(v_json_2756_);
v_a_2772_ = lean_ctor_get(v___x_2771_, 0);
v_isSharedCheck_2781_ = !lean_is_exclusive(v___x_2771_);
if (v_isSharedCheck_2781_ == 0)
{
v___x_2774_ = v___x_2771_;
v_isShared_2775_ = v_isSharedCheck_2781_;
goto v_resetjp_2773_;
}
else
{
lean_inc(v_a_2772_);
lean_dec(v___x_2771_);
v___x_2774_ = lean_box(0);
v_isShared_2775_ = v_isSharedCheck_2781_;
goto v_resetjp_2773_;
}
v_resetjp_2773_:
{
lean_object* v___x_2776_; lean_object* v___x_2777_; lean_object* v___x_2779_; 
v___x_2776_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__7, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__7);
v___x_2777_ = lean_string_append(v___x_2776_, v_a_2772_);
lean_dec(v_a_2772_);
if (v_isShared_2775_ == 0)
{
lean_ctor_set(v___x_2774_, 0, v___x_2777_);
v___x_2779_ = v___x_2774_;
goto v_reusejp_2778_;
}
else
{
lean_object* v_reuseFailAlloc_2780_; 
v_reuseFailAlloc_2780_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2780_, 0, v___x_2777_);
v___x_2779_ = v_reuseFailAlloc_2780_;
goto v_reusejp_2778_;
}
v_reusejp_2778_:
{
return v___x_2779_;
}
}
}
else
{
lean_object* v_a_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; 
v_a_2782_ = lean_ctor_get(v___x_2771_, 0);
lean_inc(v_a_2782_);
lean_dec_ref_known(v___x_2771_, 1);
v___x_2783_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__8));
lean_inc(v_json_2756_);
v___x_2784_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__0(v_json_2756_, v___x_2783_);
if (lean_obj_tag(v___x_2784_) == 0)
{
lean_object* v_a_2785_; lean_object* v___x_2787_; uint8_t v_isShared_2788_; uint8_t v_isSharedCheck_2794_; 
lean_dec(v_a_2782_);
lean_dec(v_a_2769_);
lean_dec(v_json_2756_);
v_a_2785_ = lean_ctor_get(v___x_2784_, 0);
v_isSharedCheck_2794_ = !lean_is_exclusive(v___x_2784_);
if (v_isSharedCheck_2794_ == 0)
{
v___x_2787_ = v___x_2784_;
v_isShared_2788_ = v_isSharedCheck_2794_;
goto v_resetjp_2786_;
}
else
{
lean_inc(v_a_2785_);
lean_dec(v___x_2784_);
v___x_2787_ = lean_box(0);
v_isShared_2788_ = v_isSharedCheck_2794_;
goto v_resetjp_2786_;
}
v_resetjp_2786_:
{
lean_object* v___x_2789_; lean_object* v___x_2790_; lean_object* v___x_2792_; 
v___x_2789_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__12, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__12_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__12);
v___x_2790_ = lean_string_append(v___x_2789_, v_a_2785_);
lean_dec(v_a_2785_);
if (v_isShared_2788_ == 0)
{
lean_ctor_set(v___x_2787_, 0, v___x_2790_);
v___x_2792_ = v___x_2787_;
goto v_reusejp_2791_;
}
else
{
lean_object* v_reuseFailAlloc_2793_; 
v_reuseFailAlloc_2793_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2793_, 0, v___x_2790_);
v___x_2792_ = v_reuseFailAlloc_2793_;
goto v_reusejp_2791_;
}
v_reusejp_2791_:
{
return v___x_2792_;
}
}
}
else
{
lean_object* v_a_2795_; lean_object* v___x_2796_; lean_object* v___x_2797_; 
v_a_2795_ = lean_ctor_get(v___x_2784_, 0);
lean_inc(v_a_2795_);
lean_dec_ref_known(v___x_2784_, 1);
v___x_2796_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__13));
lean_inc(v_json_2756_);
v___x_2797_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__1(v_json_2756_, v___x_2796_);
if (lean_obj_tag(v___x_2797_) == 0)
{
lean_object* v_a_2798_; lean_object* v___x_2800_; uint8_t v_isShared_2801_; uint8_t v_isSharedCheck_2807_; 
lean_dec(v_a_2795_);
lean_dec(v_a_2782_);
lean_dec(v_a_2769_);
lean_dec(v_json_2756_);
v_a_2798_ = lean_ctor_get(v___x_2797_, 0);
v_isSharedCheck_2807_ = !lean_is_exclusive(v___x_2797_);
if (v_isSharedCheck_2807_ == 0)
{
v___x_2800_ = v___x_2797_;
v_isShared_2801_ = v_isSharedCheck_2807_;
goto v_resetjp_2799_;
}
else
{
lean_inc(v_a_2798_);
lean_dec(v___x_2797_);
v___x_2800_ = lean_box(0);
v_isShared_2801_ = v_isSharedCheck_2807_;
goto v_resetjp_2799_;
}
v_resetjp_2799_:
{
lean_object* v___x_2802_; lean_object* v___x_2803_; lean_object* v___x_2805_; 
v___x_2802_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__17, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__17_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__17);
v___x_2803_ = lean_string_append(v___x_2802_, v_a_2798_);
lean_dec(v_a_2798_);
if (v_isShared_2801_ == 0)
{
lean_ctor_set(v___x_2800_, 0, v___x_2803_);
v___x_2805_ = v___x_2800_;
goto v_reusejp_2804_;
}
else
{
lean_object* v_reuseFailAlloc_2806_; 
v_reuseFailAlloc_2806_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2806_, 0, v___x_2803_);
v___x_2805_ = v_reuseFailAlloc_2806_;
goto v_reusejp_2804_;
}
v_reusejp_2804_:
{
return v___x_2805_;
}
}
}
else
{
lean_object* v_a_2808_; lean_object* v___x_2809_; lean_object* v___x_2810_; 
v_a_2808_ = lean_ctor_get(v___x_2797_, 0);
lean_inc(v_a_2808_);
lean_dec_ref_known(v___x_2797_, 1);
v___x_2809_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__18));
lean_inc(v_json_2756_);
v___x_2810_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__2(v_json_2756_, v___x_2809_);
if (lean_obj_tag(v___x_2810_) == 0)
{
lean_object* v_a_2811_; lean_object* v___x_2813_; uint8_t v_isShared_2814_; uint8_t v_isSharedCheck_2820_; 
lean_dec(v_a_2808_);
lean_dec(v_a_2795_);
lean_dec(v_a_2782_);
lean_dec(v_a_2769_);
lean_dec(v_json_2756_);
v_a_2811_ = lean_ctor_get(v___x_2810_, 0);
v_isSharedCheck_2820_ = !lean_is_exclusive(v___x_2810_);
if (v_isSharedCheck_2820_ == 0)
{
v___x_2813_ = v___x_2810_;
v_isShared_2814_ = v_isSharedCheck_2820_;
goto v_resetjp_2812_;
}
else
{
lean_inc(v_a_2811_);
lean_dec(v___x_2810_);
v___x_2813_ = lean_box(0);
v_isShared_2814_ = v_isSharedCheck_2820_;
goto v_resetjp_2812_;
}
v_resetjp_2812_:
{
lean_object* v___x_2815_; lean_object* v___x_2816_; lean_object* v___x_2818_; 
v___x_2815_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__22, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__22_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__22);
v___x_2816_ = lean_string_append(v___x_2815_, v_a_2811_);
lean_dec(v_a_2811_);
if (v_isShared_2814_ == 0)
{
lean_ctor_set(v___x_2813_, 0, v___x_2816_);
v___x_2818_ = v___x_2813_;
goto v_reusejp_2817_;
}
else
{
lean_object* v_reuseFailAlloc_2819_; 
v_reuseFailAlloc_2819_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2819_, 0, v___x_2816_);
v___x_2818_ = v_reuseFailAlloc_2819_;
goto v_reusejp_2817_;
}
v_reusejp_2817_:
{
return v___x_2818_;
}
}
}
else
{
lean_object* v_a_2821_; lean_object* v___x_2822_; lean_object* v___x_2823_; 
v_a_2821_ = lean_ctor_get(v___x_2810_, 0);
lean_inc(v_a_2821_);
lean_dec_ref_known(v___x_2810_, 1);
v___x_2822_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__23));
lean_inc(v_json_2756_);
v___x_2823_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__3(v_json_2756_, v___x_2822_);
if (lean_obj_tag(v___x_2823_) == 0)
{
lean_object* v_a_2824_; lean_object* v___x_2826_; uint8_t v_isShared_2827_; uint8_t v_isSharedCheck_2833_; 
lean_dec(v_a_2821_);
lean_dec(v_a_2808_);
lean_dec(v_a_2795_);
lean_dec(v_a_2782_);
lean_dec(v_a_2769_);
lean_dec(v_json_2756_);
v_a_2824_ = lean_ctor_get(v___x_2823_, 0);
v_isSharedCheck_2833_ = !lean_is_exclusive(v___x_2823_);
if (v_isSharedCheck_2833_ == 0)
{
v___x_2826_ = v___x_2823_;
v_isShared_2827_ = v_isSharedCheck_2833_;
goto v_resetjp_2825_;
}
else
{
lean_inc(v_a_2824_);
lean_dec(v___x_2823_);
v___x_2826_ = lean_box(0);
v_isShared_2827_ = v_isSharedCheck_2833_;
goto v_resetjp_2825_;
}
v_resetjp_2825_:
{
lean_object* v___x_2828_; lean_object* v___x_2829_; lean_object* v___x_2831_; 
v___x_2828_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__27, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__27_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__27);
v___x_2829_ = lean_string_append(v___x_2828_, v_a_2824_);
lean_dec(v_a_2824_);
if (v_isShared_2827_ == 0)
{
lean_ctor_set(v___x_2826_, 0, v___x_2829_);
v___x_2831_ = v___x_2826_;
goto v_reusejp_2830_;
}
else
{
lean_object* v_reuseFailAlloc_2832_; 
v_reuseFailAlloc_2832_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2832_, 0, v___x_2829_);
v___x_2831_ = v_reuseFailAlloc_2832_;
goto v_reusejp_2830_;
}
v_reusejp_2830_:
{
return v___x_2831_;
}
}
}
else
{
lean_object* v_a_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; 
v_a_2834_ = lean_ctor_get(v___x_2823_, 0);
lean_inc(v_a_2834_);
lean_dec_ref_known(v___x_2823_, 1);
v___x_2835_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__28));
lean_inc(v_json_2756_);
v___x_2836_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__4(v_json_2756_, v___x_2835_);
if (lean_obj_tag(v___x_2836_) == 0)
{
lean_object* v_a_2837_; lean_object* v___x_2839_; uint8_t v_isShared_2840_; uint8_t v_isSharedCheck_2846_; 
lean_dec(v_a_2834_);
lean_dec(v_a_2821_);
lean_dec(v_a_2808_);
lean_dec(v_a_2795_);
lean_dec(v_a_2782_);
lean_dec(v_a_2769_);
lean_dec(v_json_2756_);
v_a_2837_ = lean_ctor_get(v___x_2836_, 0);
v_isSharedCheck_2846_ = !lean_is_exclusive(v___x_2836_);
if (v_isSharedCheck_2846_ == 0)
{
v___x_2839_ = v___x_2836_;
v_isShared_2840_ = v_isSharedCheck_2846_;
goto v_resetjp_2838_;
}
else
{
lean_inc(v_a_2837_);
lean_dec(v___x_2836_);
v___x_2839_ = lean_box(0);
v_isShared_2840_ = v_isSharedCheck_2846_;
goto v_resetjp_2838_;
}
v_resetjp_2838_:
{
lean_object* v___x_2841_; lean_object* v___x_2842_; lean_object* v___x_2844_; 
v___x_2841_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__32, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__32_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__32);
v___x_2842_ = lean_string_append(v___x_2841_, v_a_2837_);
lean_dec(v_a_2837_);
if (v_isShared_2840_ == 0)
{
lean_ctor_set(v___x_2839_, 0, v___x_2842_);
v___x_2844_ = v___x_2839_;
goto v_reusejp_2843_;
}
else
{
lean_object* v_reuseFailAlloc_2845_; 
v_reuseFailAlloc_2845_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2845_, 0, v___x_2842_);
v___x_2844_ = v_reuseFailAlloc_2845_;
goto v_reusejp_2843_;
}
v_reusejp_2843_:
{
return v___x_2844_;
}
}
}
else
{
lean_object* v_a_2847_; lean_object* v___x_2848_; lean_object* v___x_2849_; 
v_a_2847_ = lean_ctor_get(v___x_2836_, 0);
lean_inc(v_a_2847_);
lean_dec_ref_known(v___x_2836_, 1);
v___x_2848_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__33));
lean_inc(v_json_2756_);
v___x_2849_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__5(v_json_2756_, v___x_2848_);
if (lean_obj_tag(v___x_2849_) == 0)
{
lean_object* v_a_2850_; lean_object* v___x_2852_; uint8_t v_isShared_2853_; uint8_t v_isSharedCheck_2859_; 
lean_dec(v_a_2847_);
lean_dec(v_a_2834_);
lean_dec(v_a_2821_);
lean_dec(v_a_2808_);
lean_dec(v_a_2795_);
lean_dec(v_a_2782_);
lean_dec(v_a_2769_);
lean_dec(v_json_2756_);
v_a_2850_ = lean_ctor_get(v___x_2849_, 0);
v_isSharedCheck_2859_ = !lean_is_exclusive(v___x_2849_);
if (v_isSharedCheck_2859_ == 0)
{
v___x_2852_ = v___x_2849_;
v_isShared_2853_ = v_isSharedCheck_2859_;
goto v_resetjp_2851_;
}
else
{
lean_inc(v_a_2850_);
lean_dec(v___x_2849_);
v___x_2852_ = lean_box(0);
v_isShared_2853_ = v_isSharedCheck_2859_;
goto v_resetjp_2851_;
}
v_resetjp_2851_:
{
lean_object* v___x_2854_; lean_object* v___x_2855_; lean_object* v___x_2857_; 
v___x_2854_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__37, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__37_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__37);
v___x_2855_ = lean_string_append(v___x_2854_, v_a_2850_);
lean_dec(v_a_2850_);
if (v_isShared_2853_ == 0)
{
lean_ctor_set(v___x_2852_, 0, v___x_2855_);
v___x_2857_ = v___x_2852_;
goto v_reusejp_2856_;
}
else
{
lean_object* v_reuseFailAlloc_2858_; 
v_reuseFailAlloc_2858_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2858_, 0, v___x_2855_);
v___x_2857_ = v_reuseFailAlloc_2858_;
goto v_reusejp_2856_;
}
v_reusejp_2856_:
{
return v___x_2857_;
}
}
}
else
{
lean_object* v_a_2860_; lean_object* v___x_2861_; lean_object* v___x_2862_; 
v_a_2860_ = lean_ctor_get(v___x_2849_, 0);
lean_inc(v_a_2860_);
lean_dec_ref_known(v___x_2849_, 1);
v___x_2861_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__38));
lean_inc(v_json_2756_);
v___x_2862_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__5(v_json_2756_, v___x_2861_);
if (lean_obj_tag(v___x_2862_) == 0)
{
lean_object* v_a_2863_; lean_object* v___x_2865_; uint8_t v_isShared_2866_; uint8_t v_isSharedCheck_2872_; 
lean_dec(v_a_2860_);
lean_dec(v_a_2847_);
lean_dec(v_a_2834_);
lean_dec(v_a_2821_);
lean_dec(v_a_2808_);
lean_dec(v_a_2795_);
lean_dec(v_a_2782_);
lean_dec(v_a_2769_);
lean_dec(v_json_2756_);
v_a_2863_ = lean_ctor_get(v___x_2862_, 0);
v_isSharedCheck_2872_ = !lean_is_exclusive(v___x_2862_);
if (v_isSharedCheck_2872_ == 0)
{
v___x_2865_ = v___x_2862_;
v_isShared_2866_ = v_isSharedCheck_2872_;
goto v_resetjp_2864_;
}
else
{
lean_inc(v_a_2863_);
lean_dec(v___x_2862_);
v___x_2865_ = lean_box(0);
v_isShared_2866_ = v_isSharedCheck_2872_;
goto v_resetjp_2864_;
}
v_resetjp_2864_:
{
lean_object* v___x_2867_; lean_object* v___x_2868_; lean_object* v___x_2870_; 
v___x_2867_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__42, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__42_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__42);
v___x_2868_ = lean_string_append(v___x_2867_, v_a_2863_);
lean_dec(v_a_2863_);
if (v_isShared_2866_ == 0)
{
lean_ctor_set(v___x_2865_, 0, v___x_2868_);
v___x_2870_ = v___x_2865_;
goto v_reusejp_2869_;
}
else
{
lean_object* v_reuseFailAlloc_2871_; 
v_reuseFailAlloc_2871_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2871_, 0, v___x_2868_);
v___x_2870_ = v_reuseFailAlloc_2871_;
goto v_reusejp_2869_;
}
v_reusejp_2869_:
{
return v___x_2870_;
}
}
}
else
{
lean_object* v_a_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; 
v_a_2873_ = lean_ctor_get(v___x_2862_, 0);
lean_inc(v_a_2873_);
lean_dec_ref_known(v___x_2862_, 1);
v___x_2874_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__43));
lean_inc(v_json_2756_);
v___x_2875_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2(v_json_2756_, v___x_2874_);
if (lean_obj_tag(v___x_2875_) == 0)
{
lean_object* v_a_2876_; lean_object* v___x_2878_; uint8_t v_isShared_2879_; uint8_t v_isSharedCheck_2885_; 
lean_dec(v_a_2873_);
lean_dec(v_a_2860_);
lean_dec(v_a_2847_);
lean_dec(v_a_2834_);
lean_dec(v_a_2821_);
lean_dec(v_a_2808_);
lean_dec(v_a_2795_);
lean_dec(v_a_2782_);
lean_dec(v_a_2769_);
lean_dec(v_json_2756_);
v_a_2876_ = lean_ctor_get(v___x_2875_, 0);
v_isSharedCheck_2885_ = !lean_is_exclusive(v___x_2875_);
if (v_isSharedCheck_2885_ == 0)
{
v___x_2878_ = v___x_2875_;
v_isShared_2879_ = v_isSharedCheck_2885_;
goto v_resetjp_2877_;
}
else
{
lean_inc(v_a_2876_);
lean_dec(v___x_2875_);
v___x_2878_ = lean_box(0);
v_isShared_2879_ = v_isSharedCheck_2885_;
goto v_resetjp_2877_;
}
v_resetjp_2877_:
{
lean_object* v___x_2880_; lean_object* v___x_2881_; lean_object* v___x_2883_; 
v___x_2880_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__47, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__47_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__47);
v___x_2881_ = lean_string_append(v___x_2880_, v_a_2876_);
lean_dec(v_a_2876_);
if (v_isShared_2879_ == 0)
{
lean_ctor_set(v___x_2878_, 0, v___x_2881_);
v___x_2883_ = v___x_2878_;
goto v_reusejp_2882_;
}
else
{
lean_object* v_reuseFailAlloc_2884_; 
v_reuseFailAlloc_2884_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2884_, 0, v___x_2881_);
v___x_2883_ = v_reuseFailAlloc_2884_;
goto v_reusejp_2882_;
}
v_reusejp_2882_:
{
return v___x_2883_;
}
}
}
else
{
lean_object* v_a_2886_; lean_object* v___x_2887_; lean_object* v___x_2888_; 
v_a_2886_ = lean_ctor_get(v___x_2875_, 0);
lean_inc(v_a_2886_);
lean_dec_ref_known(v___x_2875_, 1);
v___x_2887_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__48));
v___x_2888_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__6(v_json_2756_, v___x_2887_);
if (lean_obj_tag(v___x_2888_) == 0)
{
lean_object* v_a_2889_; lean_object* v___x_2891_; uint8_t v_isShared_2892_; uint8_t v_isSharedCheck_2898_; 
lean_dec(v_a_2886_);
lean_dec(v_a_2873_);
lean_dec(v_a_2860_);
lean_dec(v_a_2847_);
lean_dec(v_a_2834_);
lean_dec(v_a_2821_);
lean_dec(v_a_2808_);
lean_dec(v_a_2795_);
lean_dec(v_a_2782_);
lean_dec(v_a_2769_);
v_a_2889_ = lean_ctor_get(v___x_2888_, 0);
v_isSharedCheck_2898_ = !lean_is_exclusive(v___x_2888_);
if (v_isSharedCheck_2898_ == 0)
{
v___x_2891_ = v___x_2888_;
v_isShared_2892_ = v_isSharedCheck_2898_;
goto v_resetjp_2890_;
}
else
{
lean_inc(v_a_2889_);
lean_dec(v___x_2888_);
v___x_2891_ = lean_box(0);
v_isShared_2892_ = v_isSharedCheck_2898_;
goto v_resetjp_2890_;
}
v_resetjp_2890_:
{
lean_object* v___x_2893_; lean_object* v___x_2894_; lean_object* v___x_2896_; 
v___x_2893_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__52, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__52_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__52);
v___x_2894_ = lean_string_append(v___x_2893_, v_a_2889_);
lean_dec(v_a_2889_);
if (v_isShared_2892_ == 0)
{
lean_ctor_set(v___x_2891_, 0, v___x_2894_);
v___x_2896_ = v___x_2891_;
goto v_reusejp_2895_;
}
else
{
lean_object* v_reuseFailAlloc_2897_; 
v_reuseFailAlloc_2897_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2897_, 0, v___x_2894_);
v___x_2896_ = v_reuseFailAlloc_2897_;
goto v_reusejp_2895_;
}
v_reusejp_2895_:
{
return v___x_2896_;
}
}
}
else
{
lean_object* v_a_2899_; lean_object* v___x_2901_; uint8_t v_isShared_2902_; uint8_t v_isSharedCheck_2908_; 
v_a_2899_ = lean_ctor_get(v___x_2888_, 0);
v_isSharedCheck_2908_ = !lean_is_exclusive(v___x_2888_);
if (v_isSharedCheck_2908_ == 0)
{
v___x_2901_ = v___x_2888_;
v_isShared_2902_ = v_isSharedCheck_2908_;
goto v_resetjp_2900_;
}
else
{
lean_inc(v_a_2899_);
lean_dec(v___x_2888_);
v___x_2901_ = lean_box(0);
v_isShared_2902_ = v_isSharedCheck_2908_;
goto v_resetjp_2900_;
}
v_resetjp_2900_:
{
lean_object* v___x_2903_; uint8_t v___x_2904_; lean_object* v___x_2906_; 
v___x_2903_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v___x_2903_, 0, v_a_2769_);
lean_ctor_set(v___x_2903_, 1, v_a_2782_);
lean_ctor_set(v___x_2903_, 2, v_a_2808_);
lean_ctor_set(v___x_2903_, 3, v_a_2821_);
lean_ctor_set(v___x_2903_, 4, v_a_2834_);
lean_ctor_set(v___x_2903_, 5, v_a_2847_);
lean_ctor_set(v___x_2903_, 6, v_a_2860_);
lean_ctor_set(v___x_2903_, 7, v_a_2873_);
lean_ctor_set(v___x_2903_, 8, v_a_2886_);
lean_ctor_set(v___x_2903_, 9, v_a_2899_);
v___x_2904_ = lean_unbox(v_a_2795_);
lean_dec(v_a_2795_);
lean_ctor_set_uint8(v___x_2903_, sizeof(void*)*10, v___x_2904_);
if (v_isShared_2902_ == 0)
{
lean_ctor_set(v___x_2901_, 0, v___x_2903_);
v___x_2906_ = v___x_2901_;
goto v_reusejp_2905_;
}
else
{
lean_object* v_reuseFailAlloc_2907_; 
v_reuseFailAlloc_2907_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2907_, 0, v___x_2903_);
v___x_2906_ = v_reuseFailAlloc_2907_;
goto v_reusejp_2905_;
}
v_reusejp_2905_:
{
return v___x_2906_;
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
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonThread_toJson(lean_object* v_x_2911_){
_start:
{
lean_object* v_name_2912_; lean_object* v_processType_2913_; uint8_t v_isMainThread_2914_; lean_object* v_samples_2915_; lean_object* v_markers_2916_; lean_object* v_stackTable_2917_; lean_object* v_frameTable_2918_; lean_object* v_resourceTable_2919_; lean_object* v_nativeSymbols_2920_; lean_object* v_stringArray_2921_; lean_object* v_funcTable_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; lean_object* v___x_2925_; lean_object* v___x_2926_; lean_object* v___x_2927_; lean_object* v___x_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2931_; lean_object* v___x_2932_; lean_object* v___x_2933_; lean_object* v___x_2934_; lean_object* v___x_2935_; lean_object* v___x_2936_; lean_object* v___x_2937_; lean_object* v___x_2938_; lean_object* v___x_2939_; lean_object* v___x_2940_; lean_object* v___x_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; lean_object* v___x_2946_; lean_object* v___x_2947_; lean_object* v___x_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; lean_object* v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; lean_object* v___x_2962_; lean_object* v___x_2963_; lean_object* v___x_2964_; lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___x_2967_; lean_object* v___x_2968_; lean_object* v___x_2969_; lean_object* v___x_2970_; lean_object* v___x_2971_; lean_object* v___x_2972_; lean_object* v___x_2973_; lean_object* v___x_2974_; lean_object* v___x_2975_; lean_object* v___x_2976_; lean_object* v___x_2977_; lean_object* v___x_2978_; lean_object* v___x_2979_; lean_object* v___x_2980_; lean_object* v___x_2981_; 
v_name_2912_ = lean_ctor_get(v_x_2911_, 0);
lean_inc_ref(v_name_2912_);
v_processType_2913_ = lean_ctor_get(v_x_2911_, 1);
lean_inc_ref(v_processType_2913_);
v_isMainThread_2914_ = lean_ctor_get_uint8(v_x_2911_, sizeof(void*)*10);
v_samples_2915_ = lean_ctor_get(v_x_2911_, 2);
lean_inc_ref(v_samples_2915_);
v_markers_2916_ = lean_ctor_get(v_x_2911_, 3);
lean_inc_ref(v_markers_2916_);
v_stackTable_2917_ = lean_ctor_get(v_x_2911_, 4);
lean_inc_ref(v_stackTable_2917_);
v_frameTable_2918_ = lean_ctor_get(v_x_2911_, 5);
lean_inc_ref(v_frameTable_2918_);
v_resourceTable_2919_ = lean_ctor_get(v_x_2911_, 6);
lean_inc_ref(v_resourceTable_2919_);
v_nativeSymbols_2920_ = lean_ctor_get(v_x_2911_, 7);
lean_inc_ref(v_nativeSymbols_2920_);
v_stringArray_2921_ = lean_ctor_get(v_x_2911_, 8);
lean_inc_ref(v_stringArray_2921_);
v_funcTable_2922_ = lean_ctor_get(v_x_2911_, 9);
lean_inc_ref(v_funcTable_2922_);
lean_dec_ref(v_x_2911_);
v___x_2923_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0));
v___x_2924_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2924_, 0, v_name_2912_);
v___x_2925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2925_, 0, v___x_2923_);
lean_ctor_set(v___x_2925_, 1, v___x_2924_);
v___x_2926_ = lean_box(0);
v___x_2927_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2927_, 0, v___x_2925_);
lean_ctor_set(v___x_2927_, 1, v___x_2926_);
v___x_2928_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__19));
v___x_2929_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2929_, 0, v_processType_2913_);
v___x_2930_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2930_, 0, v___x_2928_);
lean_ctor_set(v___x_2930_, 1, v___x_2929_);
v___x_2931_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2931_, 0, v___x_2930_);
lean_ctor_set(v___x_2931_, 1, v___x_2926_);
v___x_2932_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__8));
v___x_2933_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_2933_, 0, v_isMainThread_2914_);
v___x_2934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2934_, 0, v___x_2932_);
lean_ctor_set(v___x_2934_, 1, v___x_2933_);
v___x_2935_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2935_, 0, v___x_2934_);
lean_ctor_set(v___x_2935_, 1, v___x_2926_);
v___x_2936_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__13));
v___x_2937_ = l_Lean_Firefox_instToJsonSamplesTable_toJson(v_samples_2915_);
v___x_2938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2938_, 0, v___x_2936_);
lean_ctor_set(v___x_2938_, 1, v___x_2937_);
v___x_2939_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2939_, 0, v___x_2938_);
lean_ctor_set(v___x_2939_, 1, v___x_2926_);
v___x_2940_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__18));
v___x_2941_ = l_Lean_Firefox_instToJsonRawMarkerTable_toJson(v_markers_2916_);
v___x_2942_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2942_, 0, v___x_2940_);
lean_ctor_set(v___x_2942_, 1, v___x_2941_);
v___x_2943_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2943_, 0, v___x_2942_);
lean_ctor_set(v___x_2943_, 1, v___x_2926_);
v___x_2944_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__23));
v___x_2945_ = l_Lean_Firefox_instToJsonStackTable_toJson(v_stackTable_2917_);
v___x_2946_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2946_, 0, v___x_2944_);
lean_ctor_set(v___x_2946_, 1, v___x_2945_);
v___x_2947_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2947_, 0, v___x_2946_);
lean_ctor_set(v___x_2947_, 1, v___x_2926_);
v___x_2948_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__28));
v___x_2949_ = l_Lean_Firefox_instToJsonFrameTable_toJson(v_frameTable_2918_);
v___x_2950_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2950_, 0, v___x_2948_);
lean_ctor_set(v___x_2950_, 1, v___x_2949_);
v___x_2951_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2951_, 0, v___x_2950_);
lean_ctor_set(v___x_2951_, 1, v___x_2926_);
v___x_2952_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__33));
v___x_2953_ = l_Lean_Firefox_instToJsonResourceTable_toJson(v_resourceTable_2919_);
v___x_2954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2954_, 0, v___x_2952_);
lean_ctor_set(v___x_2954_, 1, v___x_2953_);
v___x_2955_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2955_, 0, v___x_2954_);
lean_ctor_set(v___x_2955_, 1, v___x_2926_);
v___x_2956_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__38));
v___x_2957_ = l_Lean_Firefox_instToJsonResourceTable_toJson(v_nativeSymbols_2920_);
v___x_2958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2958_, 0, v___x_2956_);
lean_ctor_set(v___x_2958_, 1, v___x_2957_);
v___x_2959_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2959_, 0, v___x_2958_);
lean_ctor_set(v___x_2959_, 1, v___x_2926_);
v___x_2960_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__43));
v___x_2961_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonCategory_toJson_spec__0(v_stringArray_2921_);
v___x_2962_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2962_, 0, v___x_2960_);
lean_ctor_set(v___x_2962_, 1, v___x_2961_);
v___x_2963_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2963_, 0, v___x_2962_);
lean_ctor_set(v___x_2963_, 1, v___x_2926_);
v___x_2964_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__48));
v___x_2965_ = l_Lean_Firefox_instToJsonFuncTable_toJson(v_funcTable_2922_);
v___x_2966_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2966_, 0, v___x_2964_);
lean_ctor_set(v___x_2966_, 1, v___x_2965_);
v___x_2967_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2967_, 0, v___x_2966_);
lean_ctor_set(v___x_2967_, 1, v___x_2926_);
v___x_2968_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2968_, 0, v___x_2967_);
lean_ctor_set(v___x_2968_, 1, v___x_2926_);
v___x_2969_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2969_, 0, v___x_2963_);
lean_ctor_set(v___x_2969_, 1, v___x_2968_);
v___x_2970_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2970_, 0, v___x_2959_);
lean_ctor_set(v___x_2970_, 1, v___x_2969_);
v___x_2971_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2971_, 0, v___x_2955_);
lean_ctor_set(v___x_2971_, 1, v___x_2970_);
v___x_2972_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2972_, 0, v___x_2951_);
lean_ctor_set(v___x_2972_, 1, v___x_2971_);
v___x_2973_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2973_, 0, v___x_2947_);
lean_ctor_set(v___x_2973_, 1, v___x_2972_);
v___x_2974_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2974_, 0, v___x_2943_);
lean_ctor_set(v___x_2974_, 1, v___x_2973_);
v___x_2975_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2975_, 0, v___x_2939_);
lean_ctor_set(v___x_2975_, 1, v___x_2974_);
v___x_2976_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2976_, 0, v___x_2935_);
lean_ctor_set(v___x_2976_, 1, v___x_2975_);
v___x_2977_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2977_, 0, v___x_2931_);
lean_ctor_set(v___x_2977_, 1, v___x_2976_);
v___x_2978_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2978_, 0, v___x_2927_);
lean_ctor_set(v___x_2978_, 1, v___x_2977_);
v___x_2979_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_2980_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_2978_, v___x_2979_);
v___x_2981_ = l_Lean_Json_mkObj(v___x_2980_);
lean_dec(v___x_2980_);
return v___x_2981_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__0(lean_object* v_j_2984_, lean_object* v_k_2985_){
_start:
{
lean_object* v___x_2986_; lean_object* v___x_2987_; 
v___x_2986_ = l_Lean_Json_getObjValD(v_j_2984_, v_k_2985_);
v___x_2987_ = l_Lean_Firefox_instFromJsonProfileMeta_fromJson(v___x_2986_);
return v___x_2987_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__0___boxed(lean_object* v_j_2988_, lean_object* v_k_2989_){
_start:
{
lean_object* v_res_2990_; 
v_res_2990_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__0(v_j_2988_, v_k_2989_);
lean_dec_ref(v_k_2989_);
return v_res_2990_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1_spec__1_spec__2(size_t v_sz_2991_, size_t v_i_2992_, lean_object* v_bs_2993_){
_start:
{
uint8_t v___x_2994_; 
v___x_2994_ = lean_usize_dec_lt(v_i_2992_, v_sz_2991_);
if (v___x_2994_ == 0)
{
lean_object* v___x_2995_; 
v___x_2995_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2995_, 0, v_bs_2993_);
return v___x_2995_;
}
else
{
lean_object* v_v_2996_; lean_object* v___x_2997_; 
v_v_2996_ = lean_array_uget_borrowed(v_bs_2993_, v_i_2992_);
lean_inc(v_v_2996_);
v___x_2997_ = l_Lean_Firefox_instFromJsonThread_fromJson(v_v_2996_);
if (lean_obj_tag(v___x_2997_) == 0)
{
lean_object* v_a_2998_; lean_object* v___x_3000_; uint8_t v_isShared_3001_; uint8_t v_isSharedCheck_3005_; 
lean_dec_ref(v_bs_2993_);
v_a_2998_ = lean_ctor_get(v___x_2997_, 0);
v_isSharedCheck_3005_ = !lean_is_exclusive(v___x_2997_);
if (v_isSharedCheck_3005_ == 0)
{
v___x_3000_ = v___x_2997_;
v_isShared_3001_ = v_isSharedCheck_3005_;
goto v_resetjp_2999_;
}
else
{
lean_inc(v_a_2998_);
lean_dec(v___x_2997_);
v___x_3000_ = lean_box(0);
v_isShared_3001_ = v_isSharedCheck_3005_;
goto v_resetjp_2999_;
}
v_resetjp_2999_:
{
lean_object* v___x_3003_; 
if (v_isShared_3001_ == 0)
{
v___x_3003_ = v___x_3000_;
goto v_reusejp_3002_;
}
else
{
lean_object* v_reuseFailAlloc_3004_; 
v_reuseFailAlloc_3004_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3004_, 0, v_a_2998_);
v___x_3003_ = v_reuseFailAlloc_3004_;
goto v_reusejp_3002_;
}
v_reusejp_3002_:
{
return v___x_3003_;
}
}
}
else
{
lean_object* v_a_3006_; lean_object* v___x_3007_; lean_object* v_bs_x27_3008_; size_t v___x_3009_; size_t v___x_3010_; lean_object* v___x_3011_; 
v_a_3006_ = lean_ctor_get(v___x_2997_, 0);
lean_inc(v_a_3006_);
lean_dec_ref_known(v___x_2997_, 1);
v___x_3007_ = lean_unsigned_to_nat(0u);
v_bs_x27_3008_ = lean_array_uset(v_bs_2993_, v_i_2992_, v___x_3007_);
v___x_3009_ = ((size_t)1ULL);
v___x_3010_ = lean_usize_add(v_i_2992_, v___x_3009_);
v___x_3011_ = lean_array_uset(v_bs_x27_3008_, v_i_2992_, v_a_3006_);
v_i_2992_ = v___x_3010_;
v_bs_2993_ = v___x_3011_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1_spec__1_spec__2___boxed(lean_object* v_sz_3013_, lean_object* v_i_3014_, lean_object* v_bs_3015_){
_start:
{
size_t v_sz_boxed_3016_; size_t v_i_boxed_3017_; lean_object* v_res_3018_; 
v_sz_boxed_3016_ = lean_unbox_usize(v_sz_3013_);
lean_dec(v_sz_3013_);
v_i_boxed_3017_ = lean_unbox_usize(v_i_3014_);
lean_dec(v_i_3014_);
v_res_3018_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1_spec__1_spec__2(v_sz_boxed_3016_, v_i_boxed_3017_, v_bs_3015_);
return v_res_3018_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1_spec__1(lean_object* v_x_3019_){
_start:
{
if (lean_obj_tag(v_x_3019_) == 4)
{
lean_object* v_elems_3020_; size_t v_sz_3021_; size_t v___x_3022_; lean_object* v___x_3023_; 
v_elems_3020_ = lean_ctor_get(v_x_3019_, 0);
lean_inc_ref(v_elems_3020_);
lean_dec_ref_known(v_x_3019_, 1);
v_sz_3021_ = lean_array_size(v_elems_3020_);
v___x_3022_ = ((size_t)0ULL);
v___x_3023_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1_spec__1_spec__2(v_sz_3021_, v___x_3022_, v_elems_3020_);
return v___x_3023_;
}
else
{
lean_object* v___x_3024_; lean_object* v___x_3025_; lean_object* v___x_3026_; lean_object* v___x_3027_; lean_object* v___x_3028_; lean_object* v___x_3029_; lean_object* v___x_3030_; 
v___x_3024_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_3025_ = lean_unsigned_to_nat(80u);
v___x_3026_ = l_Lean_Json_pretty(v_x_3019_, v___x_3025_);
v___x_3027_ = lean_string_append(v___x_3024_, v___x_3026_);
lean_dec_ref(v___x_3026_);
v___x_3028_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_3029_ = lean_string_append(v___x_3027_, v___x_3028_);
v___x_3030_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3030_, 0, v___x_3029_);
return v___x_3030_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1(lean_object* v_j_3031_, lean_object* v_k_3032_){
_start:
{
lean_object* v___x_3033_; lean_object* v___x_3034_; 
v___x_3033_ = l_Lean_Json_getObjValD(v_j_3031_, v_k_3032_);
v___x_3034_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1_spec__1(v___x_3033_);
return v___x_3034_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1___boxed(lean_object* v_j_3035_, lean_object* v_k_3036_){
_start:
{
lean_object* v_res_3037_; 
v_res_3037_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1(v_j_3035_, v_k_3036_);
lean_dec_ref(v_k_3036_);
return v_res_3037_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__3(void){
_start:
{
uint8_t v___x_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; 
v___x_3044_ = 1;
v___x_3045_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__2));
v___x_3046_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3045_, v___x_3044_);
return v___x_3046_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4(void){
_start:
{
lean_object* v___x_3047_; lean_object* v___x_3048_; lean_object* v___x_3049_; 
v___x_3047_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_3048_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__3, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__3);
v___x_3049_ = lean_string_append(v___x_3048_, v___x_3047_);
return v___x_3049_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__6(void){
_start:
{
uint8_t v___x_3052_; lean_object* v___x_3053_; lean_object* v___x_3054_; 
v___x_3052_ = 1;
v___x_3053_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__5));
v___x_3054_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3053_, v___x_3052_);
return v___x_3054_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__7(void){
_start:
{
lean_object* v___x_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; 
v___x_3055_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__6, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__6);
v___x_3056_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4);
v___x_3057_ = lean_string_append(v___x_3056_, v___x_3055_);
return v___x_3057_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__8(void){
_start:
{
lean_object* v___x_3058_; lean_object* v___x_3059_; lean_object* v___x_3060_; 
v___x_3058_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_3059_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__7, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__7);
v___x_3060_ = lean_string_append(v___x_3059_, v___x_3058_);
return v___x_3060_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__11(void){
_start:
{
uint8_t v___x_3064_; lean_object* v___x_3065_; lean_object* v___x_3066_; 
v___x_3064_ = 1;
v___x_3065_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__10));
v___x_3066_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3065_, v___x_3064_);
return v___x_3066_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__12(void){
_start:
{
lean_object* v___x_3067_; lean_object* v___x_3068_; lean_object* v___x_3069_; 
v___x_3067_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__11, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__11_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__11);
v___x_3068_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4);
v___x_3069_ = lean_string_append(v___x_3068_, v___x_3067_);
return v___x_3069_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__13(void){
_start:
{
lean_object* v___x_3070_; lean_object* v___x_3071_; lean_object* v___x_3072_; 
v___x_3070_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_3071_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__12, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__12_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__12);
v___x_3072_ = lean_string_append(v___x_3071_, v___x_3070_);
return v___x_3072_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__16(void){
_start:
{
uint8_t v___x_3076_; lean_object* v___x_3077_; lean_object* v___x_3078_; 
v___x_3076_ = 1;
v___x_3077_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__15));
v___x_3078_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3077_, v___x_3076_);
return v___x_3078_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__17(void){
_start:
{
lean_object* v___x_3079_; lean_object* v___x_3080_; lean_object* v___x_3081_; 
v___x_3079_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__16, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__16_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__16);
v___x_3080_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4);
v___x_3081_ = lean_string_append(v___x_3080_, v___x_3079_);
return v___x_3081_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__18(void){
_start:
{
lean_object* v___x_3082_; lean_object* v___x_3083_; lean_object* v___x_3084_; 
v___x_3082_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_3083_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__17, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__17_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__17);
v___x_3084_ = lean_string_append(v___x_3083_, v___x_3082_);
return v___x_3084_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonProfile_fromJson(lean_object* v_json_3085_){
_start:
{
lean_object* v___x_3086_; lean_object* v___x_3087_; 
v___x_3086_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__0));
lean_inc(v_json_3085_);
v___x_3087_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__0(v_json_3085_, v___x_3086_);
if (lean_obj_tag(v___x_3087_) == 0)
{
lean_object* v_a_3088_; lean_object* v___x_3090_; uint8_t v_isShared_3091_; uint8_t v_isSharedCheck_3097_; 
lean_dec(v_json_3085_);
v_a_3088_ = lean_ctor_get(v___x_3087_, 0);
v_isSharedCheck_3097_ = !lean_is_exclusive(v___x_3087_);
if (v_isSharedCheck_3097_ == 0)
{
v___x_3090_ = v___x_3087_;
v_isShared_3091_ = v_isSharedCheck_3097_;
goto v_resetjp_3089_;
}
else
{
lean_inc(v_a_3088_);
lean_dec(v___x_3087_);
v___x_3090_ = lean_box(0);
v_isShared_3091_ = v_isSharedCheck_3097_;
goto v_resetjp_3089_;
}
v_resetjp_3089_:
{
lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3095_; 
v___x_3092_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__8, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__8_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__8);
v___x_3093_ = lean_string_append(v___x_3092_, v_a_3088_);
lean_dec(v_a_3088_);
if (v_isShared_3091_ == 0)
{
lean_ctor_set(v___x_3090_, 0, v___x_3093_);
v___x_3095_ = v___x_3090_;
goto v_reusejp_3094_;
}
else
{
lean_object* v_reuseFailAlloc_3096_; 
v_reuseFailAlloc_3096_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3096_, 0, v___x_3093_);
v___x_3095_ = v_reuseFailAlloc_3096_;
goto v_reusejp_3094_;
}
v_reusejp_3094_:
{
return v___x_3095_;
}
}
}
else
{
lean_object* v_a_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; 
v_a_3098_ = lean_ctor_get(v___x_3087_, 0);
lean_inc(v_a_3098_);
lean_dec_ref_known(v___x_3087_, 1);
v___x_3099_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__9));
lean_inc(v_json_3085_);
v___x_3100_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(v_json_3085_, v___x_3099_);
if (lean_obj_tag(v___x_3100_) == 0)
{
lean_object* v_a_3101_; lean_object* v___x_3103_; uint8_t v_isShared_3104_; uint8_t v_isSharedCheck_3110_; 
lean_dec(v_a_3098_);
lean_dec(v_json_3085_);
v_a_3101_ = lean_ctor_get(v___x_3100_, 0);
v_isSharedCheck_3110_ = !lean_is_exclusive(v___x_3100_);
if (v_isSharedCheck_3110_ == 0)
{
v___x_3103_ = v___x_3100_;
v_isShared_3104_ = v_isSharedCheck_3110_;
goto v_resetjp_3102_;
}
else
{
lean_inc(v_a_3101_);
lean_dec(v___x_3100_);
v___x_3103_ = lean_box(0);
v_isShared_3104_ = v_isSharedCheck_3110_;
goto v_resetjp_3102_;
}
v_resetjp_3102_:
{
lean_object* v___x_3105_; lean_object* v___x_3106_; lean_object* v___x_3108_; 
v___x_3105_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__13, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__13_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__13);
v___x_3106_ = lean_string_append(v___x_3105_, v_a_3101_);
lean_dec(v_a_3101_);
if (v_isShared_3104_ == 0)
{
lean_ctor_set(v___x_3103_, 0, v___x_3106_);
v___x_3108_ = v___x_3103_;
goto v_reusejp_3107_;
}
else
{
lean_object* v_reuseFailAlloc_3109_; 
v_reuseFailAlloc_3109_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3109_, 0, v___x_3106_);
v___x_3108_ = v_reuseFailAlloc_3109_;
goto v_reusejp_3107_;
}
v_reusejp_3107_:
{
return v___x_3108_;
}
}
}
else
{
lean_object* v_a_3111_; lean_object* v___x_3112_; lean_object* v___x_3113_; 
v_a_3111_ = lean_ctor_get(v___x_3100_, 0);
lean_inc(v_a_3111_);
lean_dec_ref_known(v___x_3100_, 1);
v___x_3112_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__14));
v___x_3113_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1(v_json_3085_, v___x_3112_);
if (lean_obj_tag(v___x_3113_) == 0)
{
lean_object* v_a_3114_; lean_object* v___x_3116_; uint8_t v_isShared_3117_; uint8_t v_isSharedCheck_3123_; 
lean_dec(v_a_3111_);
lean_dec(v_a_3098_);
v_a_3114_ = lean_ctor_get(v___x_3113_, 0);
v_isSharedCheck_3123_ = !lean_is_exclusive(v___x_3113_);
if (v_isSharedCheck_3123_ == 0)
{
v___x_3116_ = v___x_3113_;
v_isShared_3117_ = v_isSharedCheck_3123_;
goto v_resetjp_3115_;
}
else
{
lean_inc(v_a_3114_);
lean_dec(v___x_3113_);
v___x_3116_ = lean_box(0);
v_isShared_3117_ = v_isSharedCheck_3123_;
goto v_resetjp_3115_;
}
v_resetjp_3115_:
{
lean_object* v___x_3118_; lean_object* v___x_3119_; lean_object* v___x_3121_; 
v___x_3118_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__18, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__18_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__18);
v___x_3119_ = lean_string_append(v___x_3118_, v_a_3114_);
lean_dec(v_a_3114_);
if (v_isShared_3117_ == 0)
{
lean_ctor_set(v___x_3116_, 0, v___x_3119_);
v___x_3121_ = v___x_3116_;
goto v_reusejp_3120_;
}
else
{
lean_object* v_reuseFailAlloc_3122_; 
v_reuseFailAlloc_3122_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3122_, 0, v___x_3119_);
v___x_3121_ = v_reuseFailAlloc_3122_;
goto v_reusejp_3120_;
}
v_reusejp_3120_:
{
return v___x_3121_;
}
}
}
else
{
lean_object* v_a_3124_; lean_object* v___x_3126_; uint8_t v_isShared_3127_; uint8_t v_isSharedCheck_3132_; 
v_a_3124_ = lean_ctor_get(v___x_3113_, 0);
v_isSharedCheck_3132_ = !lean_is_exclusive(v___x_3113_);
if (v_isSharedCheck_3132_ == 0)
{
v___x_3126_ = v___x_3113_;
v_isShared_3127_ = v_isSharedCheck_3132_;
goto v_resetjp_3125_;
}
else
{
lean_inc(v_a_3124_);
lean_dec(v___x_3113_);
v___x_3126_ = lean_box(0);
v_isShared_3127_ = v_isSharedCheck_3132_;
goto v_resetjp_3125_;
}
v_resetjp_3125_:
{
lean_object* v___x_3128_; lean_object* v___x_3130_; 
v___x_3128_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3128_, 0, v_a_3098_);
lean_ctor_set(v___x_3128_, 1, v_a_3111_);
lean_ctor_set(v___x_3128_, 2, v_a_3124_);
if (v_isShared_3127_ == 0)
{
lean_ctor_set(v___x_3126_, 0, v___x_3128_);
v___x_3130_ = v___x_3126_;
goto v_reusejp_3129_;
}
else
{
lean_object* v_reuseFailAlloc_3131_; 
v_reuseFailAlloc_3131_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3131_, 0, v___x_3128_);
v___x_3130_ = v_reuseFailAlloc_3131_;
goto v_reusejp_3129_;
}
v_reusejp_3129_:
{
return v___x_3130_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfile_toJson_spec__0_spec__0(size_t v_sz_3135_, size_t v_i_3136_, lean_object* v_bs_3137_){
_start:
{
uint8_t v___x_3138_; 
v___x_3138_ = lean_usize_dec_lt(v_i_3136_, v_sz_3135_);
if (v___x_3138_ == 0)
{
return v_bs_3137_;
}
else
{
lean_object* v_v_3139_; lean_object* v___x_3140_; lean_object* v_bs_x27_3141_; lean_object* v___x_3142_; size_t v___x_3143_; size_t v___x_3144_; lean_object* v___x_3145_; 
v_v_3139_ = lean_array_uget(v_bs_3137_, v_i_3136_);
v___x_3140_ = lean_unsigned_to_nat(0u);
v_bs_x27_3141_ = lean_array_uset(v_bs_3137_, v_i_3136_, v___x_3140_);
v___x_3142_ = l_Lean_Firefox_instToJsonThread_toJson(v_v_3139_);
v___x_3143_ = ((size_t)1ULL);
v___x_3144_ = lean_usize_add(v_i_3136_, v___x_3143_);
v___x_3145_ = lean_array_uset(v_bs_x27_3141_, v_i_3136_, v___x_3142_);
v_i_3136_ = v___x_3144_;
v_bs_3137_ = v___x_3145_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfile_toJson_spec__0_spec__0___boxed(lean_object* v_sz_3147_, lean_object* v_i_3148_, lean_object* v_bs_3149_){
_start:
{
size_t v_sz_boxed_3150_; size_t v_i_boxed_3151_; lean_object* v_res_3152_; 
v_sz_boxed_3150_ = lean_unbox_usize(v_sz_3147_);
lean_dec(v_sz_3147_);
v_i_boxed_3151_ = lean_unbox_usize(v_i_3148_);
lean_dec(v_i_3148_);
v_res_3152_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfile_toJson_spec__0_spec__0(v_sz_boxed_3150_, v_i_boxed_3151_, v_bs_3149_);
return v_res_3152_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfile_toJson_spec__0(lean_object* v_a_3153_){
_start:
{
size_t v_sz_3154_; size_t v___x_3155_; lean_object* v___x_3156_; lean_object* v___x_3157_; 
v_sz_3154_ = lean_array_size(v_a_3153_);
v___x_3155_ = ((size_t)0ULL);
v___x_3156_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfile_toJson_spec__0_spec__0(v_sz_3154_, v___x_3155_, v_a_3153_);
v___x_3157_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3157_, 0, v___x_3156_);
return v___x_3157_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonProfile_toJson(lean_object* v_x_3158_){
_start:
{
lean_object* v_meta_3159_; lean_object* v_libs_3160_; lean_object* v_threads_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; lean_object* v___x_3165_; lean_object* v___x_3166_; lean_object* v___x_3167_; lean_object* v___x_3168_; lean_object* v___x_3169_; lean_object* v___x_3170_; lean_object* v___x_3171_; lean_object* v___x_3172_; lean_object* v___x_3173_; lean_object* v___x_3174_; lean_object* v___x_3175_; lean_object* v___x_3176_; lean_object* v___x_3177_; lean_object* v___x_3178_; lean_object* v___x_3179_; lean_object* v___x_3180_; 
v_meta_3159_ = lean_ctor_get(v_x_3158_, 0);
lean_inc_ref(v_meta_3159_);
v_libs_3160_ = lean_ctor_get(v_x_3158_, 1);
lean_inc_ref(v_libs_3160_);
v_threads_3161_ = lean_ctor_get(v_x_3158_, 2);
lean_inc_ref(v_threads_3161_);
lean_dec_ref(v_x_3158_);
v___x_3162_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__0));
v___x_3163_ = l_Lean_Firefox_instToJsonProfileMeta_toJson(v_meta_3159_);
v___x_3164_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3164_, 0, v___x_3162_);
lean_ctor_set(v___x_3164_, 1, v___x_3163_);
v___x_3165_ = lean_box(0);
v___x_3166_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3166_, 0, v___x_3164_);
lean_ctor_set(v___x_3166_, 1, v___x_3165_);
v___x_3167_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__9));
v___x_3168_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1(v_libs_3160_);
v___x_3169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3169_, 0, v___x_3167_);
lean_ctor_set(v___x_3169_, 1, v___x_3168_);
v___x_3170_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3170_, 0, v___x_3169_);
lean_ctor_set(v___x_3170_, 1, v___x_3165_);
v___x_3171_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__14));
v___x_3172_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfile_toJson_spec__0(v_threads_3161_);
v___x_3173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3173_, 0, v___x_3171_);
lean_ctor_set(v___x_3173_, 1, v___x_3172_);
v___x_3174_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3174_, 0, v___x_3173_);
lean_ctor_set(v___x_3174_, 1, v___x_3165_);
v___x_3175_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3175_, 0, v___x_3174_);
lean_ctor_set(v___x_3175_, 1, v___x_3165_);
v___x_3176_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3176_, 0, v___x_3170_);
lean_ctor_set(v___x_3176_, 1, v___x_3175_);
v___x_3177_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3177_, 0, v___x_3166_);
lean_ctor_set(v___x_3177_, 1, v___x_3176_);
v___x_3178_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_3179_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_3177_, v___x_3178_);
v___x_3180_ = l_Lean_Json_mkObj(v___x_3179_);
lean_dec(v___x_3179_);
return v___x_3180_;
}
}
static double _init_l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f___closed__0(void){
_start:
{
lean_object* v___x_3252_; double v___x_3253_; 
v___x_3252_ = lean_unsigned_to_nat(0u);
v___x_3253_ = lean_float_of_nat(v___x_3252_);
return v___x_3253_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f(lean_object* v_x_3254_){
_start:
{
switch(lean_obj_tag(v_x_3254_))
{
case 3:
{
lean_object* v_a_3255_; 
v_a_3255_ = lean_ctor_get(v_x_3254_, 1);
v_x_3254_ = v_a_3255_;
goto _start;
}
case 9:
{
lean_object* v_data_3257_; lean_object* v_children_3258_; double v_startTime_3259_; double v___x_3260_; uint8_t v___x_3261_; 
v_data_3257_ = lean_ctor_get(v_x_3254_, 0);
v_children_3258_ = lean_ctor_get(v_x_3254_, 2);
v_startTime_3259_ = lean_ctor_get_float(v_data_3257_, sizeof(void*)*3);
v___x_3260_ = lean_float_once(&l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f___closed__0, &l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f___closed__0_once, _init_l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f___closed__0);
v___x_3261_ = lean_float_beq(v_startTime_3259_, v___x_3260_);
if (v___x_3261_ == 0)
{
lean_object* v___x_3262_; lean_object* v___x_3263_; 
v___x_3262_ = lean_box_float(v_startTime_3259_);
v___x_3263_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3263_, 0, v___x_3262_);
return v___x_3263_;
}
else
{
lean_object* v___x_3264_; lean_object* v___x_3265_; size_t v_sz_3266_; size_t v___x_3267_; lean_object* v___x_3268_; lean_object* v_fst_3269_; 
v___x_3264_ = lean_box(0);
v___x_3265_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f_spec__0___closed__0));
v_sz_3266_ = lean_array_size(v_children_3258_);
v___x_3267_ = ((size_t)0ULL);
v___x_3268_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f_spec__0(v_children_3258_, v_sz_3266_, v___x_3267_, v___x_3265_);
v_fst_3269_ = lean_ctor_get(v___x_3268_, 0);
lean_inc(v_fst_3269_);
lean_dec_ref(v___x_3268_);
if (lean_obj_tag(v_fst_3269_) == 0)
{
return v___x_3264_;
}
else
{
lean_object* v_val_3270_; 
v_val_3270_ = lean_ctor_get(v_fst_3269_, 0);
lean_inc(v_val_3270_);
lean_dec_ref_known(v_fst_3269_, 1);
return v_val_3270_;
}
}
}
default: 
{
lean_object* v___x_3271_; 
v___x_3271_ = lean_box(0);
return v___x_3271_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f_spec__0(lean_object* v_as_3272_, size_t v_sz_3273_, size_t v_i_3274_, lean_object* v_b_3275_){
_start:
{
uint8_t v___x_3276_; 
v___x_3276_ = lean_usize_dec_lt(v_i_3274_, v_sz_3273_);
if (v___x_3276_ == 0)
{
lean_inc_ref(v_b_3275_);
return v_b_3275_;
}
else
{
lean_object* v___x_3277_; lean_object* v_a_3278_; lean_object* v___x_3279_; 
v___x_3277_ = lean_box(0);
v_a_3278_ = lean_array_uget_borrowed(v_as_3272_, v_i_3274_);
v___x_3279_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f(v_a_3278_);
if (lean_obj_tag(v___x_3279_) == 0)
{
lean_object* v___x_3280_; size_t v___x_3281_; size_t v___x_3282_; 
v___x_3280_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f_spec__0___closed__0));
v___x_3281_ = ((size_t)1ULL);
v___x_3282_ = lean_usize_add(v_i_3274_, v___x_3281_);
v_i_3274_ = v___x_3282_;
v_b_3275_ = v___x_3280_;
goto _start;
}
else
{
lean_object* v___x_3284_; lean_object* v___x_3285_; 
v___x_3284_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3284_, 0, v___x_3279_);
v___x_3285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3285_, 0, v___x_3284_);
lean_ctor_set(v___x_3285_, 1, v___x_3277_);
return v___x_3285_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f_spec__0___boxed(lean_object* v_as_3286_, lean_object* v_sz_3287_, lean_object* v_i_3288_, lean_object* v_b_3289_){
_start:
{
size_t v_sz_boxed_3290_; size_t v_i_boxed_3291_; lean_object* v_res_3292_; 
v_sz_boxed_3290_ = lean_unbox_usize(v_sz_3287_);
lean_dec(v_sz_3287_);
v_i_boxed_3291_ = lean_unbox_usize(v_i_3288_);
lean_dec(v_i_3288_);
v_res_3292_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f_spec__0(v_as_3286_, v_sz_boxed_3290_, v_i_boxed_3291_, v_b_3289_);
lean_dec_ref(v_b_3289_);
lean_dec_ref(v_as_3286_);
return v_res_3292_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f___boxed(lean_object* v_x_3293_){
_start:
{
lean_object* v_res_3294_; 
v_res_3294_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f(v_x_3293_);
lean_dec_ref(v_x_3293_);
return v_res_3294_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7___redArg(lean_object* v_a_3295_, lean_object* v_x_3296_){
_start:
{
if (lean_obj_tag(v_x_3296_) == 0)
{
lean_object* v___x_3297_; 
v___x_3297_ = lean_box(0);
return v___x_3297_;
}
else
{
lean_object* v_key_3298_; lean_object* v_value_3299_; lean_object* v_tail_3300_; uint8_t v___x_3301_; 
v_key_3298_ = lean_ctor_get(v_x_3296_, 0);
v_value_3299_ = lean_ctor_get(v_x_3296_, 1);
v_tail_3300_ = lean_ctor_get(v_x_3296_, 2);
v___x_3301_ = lean_nat_dec_eq(v_key_3298_, v_a_3295_);
if (v___x_3301_ == 0)
{
v_x_3296_ = v_tail_3300_;
goto _start;
}
else
{
lean_object* v___x_3303_; 
lean_inc(v_value_3299_);
v___x_3303_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3303_, 0, v_value_3299_);
return v___x_3303_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7___redArg___boxed(lean_object* v_a_3304_, lean_object* v_x_3305_){
_start:
{
lean_object* v_res_3306_; 
v_res_3306_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7___redArg(v_a_3304_, v_x_3305_);
lean_dec(v_x_3305_);
lean_dec(v_a_3304_);
return v_res_3306_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3___redArg(lean_object* v_m_3307_, lean_object* v_a_3308_){
_start:
{
lean_object* v_buckets_3309_; lean_object* v___x_3310_; uint64_t v___x_3311_; uint64_t v___x_3312_; uint64_t v___x_3313_; uint64_t v_fold_3314_; uint64_t v___x_3315_; uint64_t v___x_3316_; uint64_t v___x_3317_; size_t v___x_3318_; size_t v___x_3319_; size_t v___x_3320_; size_t v___x_3321_; size_t v___x_3322_; lean_object* v___x_3323_; lean_object* v___x_3324_; 
v_buckets_3309_ = lean_ctor_get(v_m_3307_, 1);
v___x_3310_ = lean_array_get_size(v_buckets_3309_);
v___x_3311_ = lean_uint64_of_nat(v_a_3308_);
v___x_3312_ = 32ULL;
v___x_3313_ = lean_uint64_shift_right(v___x_3311_, v___x_3312_);
v_fold_3314_ = lean_uint64_xor(v___x_3311_, v___x_3313_);
v___x_3315_ = 16ULL;
v___x_3316_ = lean_uint64_shift_right(v_fold_3314_, v___x_3315_);
v___x_3317_ = lean_uint64_xor(v_fold_3314_, v___x_3316_);
v___x_3318_ = lean_uint64_to_usize(v___x_3317_);
v___x_3319_ = lean_usize_of_nat(v___x_3310_);
v___x_3320_ = ((size_t)1ULL);
v___x_3321_ = lean_usize_sub(v___x_3319_, v___x_3320_);
v___x_3322_ = lean_usize_land(v___x_3318_, v___x_3321_);
v___x_3323_ = lean_array_uget_borrowed(v_buckets_3309_, v___x_3322_);
v___x_3324_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7___redArg(v_a_3308_, v___x_3323_);
return v___x_3324_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3___redArg___boxed(lean_object* v_m_3325_, lean_object* v_a_3326_){
_start:
{
lean_object* v_res_3327_; 
v_res_3327_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3___redArg(v_m_3325_, v_a_3326_);
lean_dec(v_a_3326_);
lean_dec_ref(v_m_3325_);
return v_res_3327_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__5(lean_object* v___x_3328_, lean_object* v_as_3329_, lean_object* v_j_3330_){
_start:
{
lean_object* v___x_3331_; uint8_t v___x_3332_; 
v___x_3331_ = lean_array_get_size(v_as_3329_);
v___x_3332_ = lean_nat_dec_lt(v_j_3330_, v___x_3331_);
if (v___x_3332_ == 0)
{
lean_object* v___x_3333_; 
lean_dec(v_j_3330_);
v___x_3333_ = lean_box(0);
return v___x_3333_;
}
else
{
lean_object* v___x_3334_; lean_object* v_name_3335_; uint8_t v___x_3336_; 
v___x_3334_ = lean_array_fget_borrowed(v_as_3329_, v_j_3330_);
v_name_3335_ = lean_ctor_get(v___x_3334_, 0);
v___x_3336_ = l_Lean_Name_isPrefixOf(v_name_3335_, v___x_3328_);
if (v___x_3336_ == 0)
{
lean_object* v___x_3337_; lean_object* v___x_3338_; 
v___x_3337_ = lean_unsigned_to_nat(1u);
v___x_3338_ = lean_nat_add(v_j_3330_, v___x_3337_);
lean_dec(v_j_3330_);
v_j_3330_ = v___x_3338_;
goto _start;
}
else
{
lean_object* v___x_3340_; 
v___x_3340_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3340_, 0, v_j_3330_);
return v___x_3340_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__5___boxed(lean_object* v___x_3341_, lean_object* v_as_3342_, lean_object* v_j_3343_){
_start:
{
lean_object* v_res_3344_; 
v_res_3344_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__5(v___x_3341_, v_as_3342_, v_j_3343_);
lean_dec_ref(v_as_3342_);
lean_dec(v___x_3341_);
return v_res_3344_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1_spec__2(lean_object* v_x_3345_, lean_object* v_x_3346_){
_start:
{
if (lean_obj_tag(v_x_3345_) == 0)
{
if (lean_obj_tag(v_x_3346_) == 0)
{
uint8_t v___x_3347_; 
v___x_3347_ = 1;
return v___x_3347_;
}
else
{
uint8_t v___x_3348_; 
v___x_3348_ = 0;
return v___x_3348_;
}
}
else
{
if (lean_obj_tag(v_x_3346_) == 0)
{
uint8_t v___x_3349_; 
v___x_3349_ = 0;
return v___x_3349_;
}
else
{
lean_object* v_val_3350_; lean_object* v_val_3351_; uint8_t v___x_3352_; 
v_val_3350_ = lean_ctor_get(v_x_3345_, 0);
v_val_3351_ = lean_ctor_get(v_x_3346_, 0);
v___x_3352_ = lean_nat_dec_eq(v_val_3350_, v_val_3351_);
return v___x_3352_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1_spec__2___boxed(lean_object* v_x_3353_, lean_object* v_x_3354_){
_start:
{
uint8_t v_res_3355_; lean_object* v_r_3356_; 
v_res_3355_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1_spec__2(v_x_3353_, v_x_3354_);
lean_dec(v_x_3354_);
lean_dec(v_x_3353_);
v_r_3356_ = lean_box(v_res_3355_);
return v_r_3356_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__5___redArg(lean_object* v_a_3357_, lean_object* v_b_3358_, lean_object* v_x_3359_){
_start:
{
if (lean_obj_tag(v_x_3359_) == 0)
{
lean_dec(v_b_3358_);
lean_dec_ref(v_a_3357_);
return v_x_3359_;
}
else
{
lean_object* v_key_3360_; lean_object* v_value_3361_; lean_object* v_tail_3362_; lean_object* v___x_3364_; uint8_t v_isShared_3365_; uint8_t v_isSharedCheck_3378_; 
v_key_3360_ = lean_ctor_get(v_x_3359_, 0);
v_value_3361_ = lean_ctor_get(v_x_3359_, 1);
v_tail_3362_ = lean_ctor_get(v_x_3359_, 2);
v_isSharedCheck_3378_ = !lean_is_exclusive(v_x_3359_);
if (v_isSharedCheck_3378_ == 0)
{
v___x_3364_ = v_x_3359_;
v_isShared_3365_ = v_isSharedCheck_3378_;
goto v_resetjp_3363_;
}
else
{
lean_inc(v_tail_3362_);
lean_inc(v_value_3361_);
lean_inc(v_key_3360_);
lean_dec(v_x_3359_);
v___x_3364_ = lean_box(0);
v_isShared_3365_ = v_isSharedCheck_3378_;
goto v_resetjp_3363_;
}
v_resetjp_3363_:
{
lean_object* v_fst_3371_; lean_object* v_snd_3372_; lean_object* v_fst_3373_; lean_object* v_snd_3374_; uint8_t v___x_3375_; 
v_fst_3371_ = lean_ctor_get(v_key_3360_, 0);
v_snd_3372_ = lean_ctor_get(v_key_3360_, 1);
v_fst_3373_ = lean_ctor_get(v_a_3357_, 0);
v_snd_3374_ = lean_ctor_get(v_a_3357_, 1);
v___x_3375_ = lean_nat_dec_eq(v_fst_3371_, v_fst_3373_);
if (v___x_3375_ == 0)
{
goto v___jp_3366_;
}
else
{
uint8_t v___x_3376_; 
v___x_3376_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1_spec__2(v_snd_3372_, v_snd_3374_);
if (v___x_3376_ == 0)
{
goto v___jp_3366_;
}
else
{
lean_object* v___x_3377_; 
lean_del_object(v___x_3364_);
lean_dec(v_value_3361_);
lean_dec(v_key_3360_);
v___x_3377_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3377_, 0, v_a_3357_);
lean_ctor_set(v___x_3377_, 1, v_b_3358_);
lean_ctor_set(v___x_3377_, 2, v_tail_3362_);
return v___x_3377_;
}
}
v___jp_3366_:
{
lean_object* v___x_3367_; lean_object* v___x_3369_; 
v___x_3367_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__5___redArg(v_a_3357_, v_b_3358_, v_tail_3362_);
if (v_isShared_3365_ == 0)
{
lean_ctor_set(v___x_3364_, 2, v___x_3367_);
v___x_3369_ = v___x_3364_;
goto v_reusejp_3368_;
}
else
{
lean_object* v_reuseFailAlloc_3370_; 
v_reuseFailAlloc_3370_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3370_, 0, v_key_3360_);
lean_ctor_set(v_reuseFailAlloc_3370_, 1, v_value_3361_);
lean_ctor_set(v_reuseFailAlloc_3370_, 2, v___x_3367_);
v___x_3369_ = v_reuseFailAlloc_3370_;
goto v_reusejp_3368_;
}
v_reusejp_3368_:
{
return v___x_3369_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6_spec__12___redArg(lean_object* v_x_3379_, lean_object* v_x_3380_){
_start:
{
if (lean_obj_tag(v_x_3380_) == 0)
{
return v_x_3379_;
}
else
{
lean_object* v_key_3381_; lean_object* v_value_3382_; lean_object* v_tail_3383_; lean_object* v___x_3385_; uint8_t v_isShared_3386_; uint8_t v_isSharedCheck_3416_; 
v_key_3381_ = lean_ctor_get(v_x_3380_, 0);
v_value_3382_ = lean_ctor_get(v_x_3380_, 1);
v_tail_3383_ = lean_ctor_get(v_x_3380_, 2);
v_isSharedCheck_3416_ = !lean_is_exclusive(v_x_3380_);
if (v_isSharedCheck_3416_ == 0)
{
v___x_3385_ = v_x_3380_;
v_isShared_3386_ = v_isSharedCheck_3416_;
goto v_resetjp_3384_;
}
else
{
lean_inc(v_tail_3383_);
lean_inc(v_value_3382_);
lean_inc(v_key_3381_);
lean_dec(v_x_3380_);
v___x_3385_ = lean_box(0);
v_isShared_3386_ = v_isSharedCheck_3416_;
goto v_resetjp_3384_;
}
v_resetjp_3384_:
{
lean_object* v_fst_3387_; lean_object* v_snd_3388_; lean_object* v___x_3389_; uint64_t v___x_3390_; uint64_t v___y_3392_; 
v_fst_3387_ = lean_ctor_get(v_key_3381_, 0);
v_snd_3388_ = lean_ctor_get(v_key_3381_, 1);
v___x_3389_ = lean_array_get_size(v_x_3379_);
v___x_3390_ = lean_uint64_of_nat(v_fst_3387_);
if (lean_obj_tag(v_snd_3388_) == 0)
{
uint64_t v___x_3411_; 
v___x_3411_ = 11ULL;
v___y_3392_ = v___x_3411_;
goto v___jp_3391_;
}
else
{
lean_object* v_val_3412_; uint64_t v___x_3413_; uint64_t v___x_3414_; uint64_t v___x_3415_; 
v_val_3412_ = lean_ctor_get(v_snd_3388_, 0);
v___x_3413_ = lean_uint64_of_nat(v_val_3412_);
v___x_3414_ = 13ULL;
v___x_3415_ = lean_uint64_mix_hash(v___x_3413_, v___x_3414_);
v___y_3392_ = v___x_3415_;
goto v___jp_3391_;
}
v___jp_3391_:
{
uint64_t v___x_3393_; uint64_t v___x_3394_; uint64_t v___x_3395_; uint64_t v_fold_3396_; uint64_t v___x_3397_; uint64_t v___x_3398_; uint64_t v___x_3399_; size_t v___x_3400_; size_t v___x_3401_; size_t v___x_3402_; size_t v___x_3403_; size_t v___x_3404_; lean_object* v___x_3405_; lean_object* v___x_3407_; 
v___x_3393_ = lean_uint64_mix_hash(v___x_3390_, v___y_3392_);
v___x_3394_ = 32ULL;
v___x_3395_ = lean_uint64_shift_right(v___x_3393_, v___x_3394_);
v_fold_3396_ = lean_uint64_xor(v___x_3393_, v___x_3395_);
v___x_3397_ = 16ULL;
v___x_3398_ = lean_uint64_shift_right(v_fold_3396_, v___x_3397_);
v___x_3399_ = lean_uint64_xor(v_fold_3396_, v___x_3398_);
v___x_3400_ = lean_uint64_to_usize(v___x_3399_);
v___x_3401_ = lean_usize_of_nat(v___x_3389_);
v___x_3402_ = ((size_t)1ULL);
v___x_3403_ = lean_usize_sub(v___x_3401_, v___x_3402_);
v___x_3404_ = lean_usize_land(v___x_3400_, v___x_3403_);
v___x_3405_ = lean_array_uget_borrowed(v_x_3379_, v___x_3404_);
lean_inc(v___x_3405_);
if (v_isShared_3386_ == 0)
{
lean_ctor_set(v___x_3385_, 2, v___x_3405_);
v___x_3407_ = v___x_3385_;
goto v_reusejp_3406_;
}
else
{
lean_object* v_reuseFailAlloc_3410_; 
v_reuseFailAlloc_3410_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3410_, 0, v_key_3381_);
lean_ctor_set(v_reuseFailAlloc_3410_, 1, v_value_3382_);
lean_ctor_set(v_reuseFailAlloc_3410_, 2, v___x_3405_);
v___x_3407_ = v_reuseFailAlloc_3410_;
goto v_reusejp_3406_;
}
v_reusejp_3406_:
{
lean_object* v___x_3408_; 
v___x_3408_ = lean_array_uset(v_x_3379_, v___x_3404_, v___x_3407_);
v_x_3379_ = v___x_3408_;
v_x_3380_ = v_tail_3383_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6___redArg(lean_object* v_i_3417_, lean_object* v_source_3418_, lean_object* v_target_3419_){
_start:
{
lean_object* v___x_3420_; uint8_t v___x_3421_; 
v___x_3420_ = lean_array_get_size(v_source_3418_);
v___x_3421_ = lean_nat_dec_lt(v_i_3417_, v___x_3420_);
if (v___x_3421_ == 0)
{
lean_dec_ref(v_source_3418_);
lean_dec(v_i_3417_);
return v_target_3419_;
}
else
{
lean_object* v_es_3422_; lean_object* v___x_3423_; lean_object* v_source_3424_; lean_object* v_target_3425_; lean_object* v___x_3426_; lean_object* v___x_3427_; 
v_es_3422_ = lean_array_fget(v_source_3418_, v_i_3417_);
v___x_3423_ = lean_box(0);
v_source_3424_ = lean_array_fset(v_source_3418_, v_i_3417_, v___x_3423_);
v_target_3425_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6_spec__12___redArg(v_target_3419_, v_es_3422_);
v___x_3426_ = lean_unsigned_to_nat(1u);
v___x_3427_ = lean_nat_add(v_i_3417_, v___x_3426_);
lean_dec(v_i_3417_);
v_i_3417_ = v___x_3427_;
v_source_3418_ = v_source_3424_;
v_target_3419_ = v_target_3425_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4___redArg(lean_object* v_data_3429_){
_start:
{
lean_object* v___x_3430_; lean_object* v___x_3431_; lean_object* v_nbuckets_3432_; lean_object* v___x_3433_; lean_object* v___x_3434_; lean_object* v___x_3435_; lean_object* v___x_3436_; lean_object* v___x_3437_; 
v___x_3430_ = lean_array_get_size(v_data_3429_);
v___x_3431_ = lean_unsigned_to_nat(2u);
v_nbuckets_3432_ = lean_nat_mul(v___x_3430_, v___x_3431_);
v___x_3433_ = lean_unsigned_to_nat(0u);
v___x_3434_ = lean_box(0);
v___x_3435_ = lean_mk_array(v_nbuckets_3432_, v___x_3434_);
v___x_3436_ = lean_array_propagate_mark(v_data_3429_, v___x_3435_);
v___x_3437_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6___redArg(v___x_3433_, v_data_3429_, v___x_3436_);
return v___x_3437_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3___redArg(lean_object* v_a_3438_, lean_object* v_x_3439_){
_start:
{
if (lean_obj_tag(v_x_3439_) == 0)
{
uint8_t v___x_3440_; 
v___x_3440_ = 0;
return v___x_3440_;
}
else
{
lean_object* v_key_3441_; lean_object* v_tail_3442_; lean_object* v_fst_3443_; lean_object* v_snd_3444_; lean_object* v_fst_3445_; lean_object* v_snd_3446_; uint8_t v___x_3447_; 
v_key_3441_ = lean_ctor_get(v_x_3439_, 0);
v_tail_3442_ = lean_ctor_get(v_x_3439_, 2);
v_fst_3443_ = lean_ctor_get(v_key_3441_, 0);
v_snd_3444_ = lean_ctor_get(v_key_3441_, 1);
v_fst_3445_ = lean_ctor_get(v_a_3438_, 0);
v_snd_3446_ = lean_ctor_get(v_a_3438_, 1);
v___x_3447_ = lean_nat_dec_eq(v_fst_3443_, v_fst_3445_);
if (v___x_3447_ == 0)
{
v_x_3439_ = v_tail_3442_;
goto _start;
}
else
{
uint8_t v___x_3449_; 
v___x_3449_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1_spec__2(v_snd_3444_, v_snd_3446_);
if (v___x_3449_ == 0)
{
v_x_3439_ = v_tail_3442_;
goto _start;
}
else
{
return v___x_3449_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3___redArg___boxed(lean_object* v_a_3451_, lean_object* v_x_3452_){
_start:
{
uint8_t v_res_3453_; lean_object* v_r_3454_; 
v_res_3453_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3___redArg(v_a_3451_, v_x_3452_);
lean_dec(v_x_3452_);
lean_dec_ref(v_a_3451_);
v_r_3454_ = lean_box(v_res_3453_);
return v_r_3454_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2___redArg(lean_object* v_m_3455_, lean_object* v_a_3456_, lean_object* v_b_3457_){
_start:
{
lean_object* v_size_3458_; lean_object* v_buckets_3459_; lean_object* v___x_3461_; uint8_t v_isShared_3462_; uint8_t v_isSharedCheck_3512_; 
v_size_3458_ = lean_ctor_get(v_m_3455_, 0);
v_buckets_3459_ = lean_ctor_get(v_m_3455_, 1);
v_isSharedCheck_3512_ = !lean_is_exclusive(v_m_3455_);
if (v_isSharedCheck_3512_ == 0)
{
v___x_3461_ = v_m_3455_;
v_isShared_3462_ = v_isSharedCheck_3512_;
goto v_resetjp_3460_;
}
else
{
lean_inc(v_buckets_3459_);
lean_inc(v_size_3458_);
lean_dec(v_m_3455_);
v___x_3461_ = lean_box(0);
v_isShared_3462_ = v_isSharedCheck_3512_;
goto v_resetjp_3460_;
}
v_resetjp_3460_:
{
lean_object* v_fst_3463_; lean_object* v_snd_3464_; lean_object* v___x_3465_; uint64_t v___x_3466_; uint64_t v___y_3468_; 
v_fst_3463_ = lean_ctor_get(v_a_3456_, 0);
v_snd_3464_ = lean_ctor_get(v_a_3456_, 1);
v___x_3465_ = lean_array_get_size(v_buckets_3459_);
v___x_3466_ = lean_uint64_of_nat(v_fst_3463_);
if (lean_obj_tag(v_snd_3464_) == 0)
{
uint64_t v___x_3507_; 
v___x_3507_ = 11ULL;
v___y_3468_ = v___x_3507_;
goto v___jp_3467_;
}
else
{
lean_object* v_val_3508_; uint64_t v___x_3509_; uint64_t v___x_3510_; uint64_t v___x_3511_; 
v_val_3508_ = lean_ctor_get(v_snd_3464_, 0);
v___x_3509_ = lean_uint64_of_nat(v_val_3508_);
v___x_3510_ = 13ULL;
v___x_3511_ = lean_uint64_mix_hash(v___x_3509_, v___x_3510_);
v___y_3468_ = v___x_3511_;
goto v___jp_3467_;
}
v___jp_3467_:
{
uint64_t v___x_3469_; uint64_t v___x_3470_; uint64_t v___x_3471_; uint64_t v_fold_3472_; uint64_t v___x_3473_; uint64_t v___x_3474_; uint64_t v___x_3475_; size_t v___x_3476_; size_t v___x_3477_; size_t v___x_3478_; size_t v___x_3479_; size_t v___x_3480_; lean_object* v_bkt_3481_; uint8_t v___x_3482_; 
v___x_3469_ = lean_uint64_mix_hash(v___x_3466_, v___y_3468_);
v___x_3470_ = 32ULL;
v___x_3471_ = lean_uint64_shift_right(v___x_3469_, v___x_3470_);
v_fold_3472_ = lean_uint64_xor(v___x_3469_, v___x_3471_);
v___x_3473_ = 16ULL;
v___x_3474_ = lean_uint64_shift_right(v_fold_3472_, v___x_3473_);
v___x_3475_ = lean_uint64_xor(v_fold_3472_, v___x_3474_);
v___x_3476_ = lean_uint64_to_usize(v___x_3475_);
v___x_3477_ = lean_usize_of_nat(v___x_3465_);
v___x_3478_ = ((size_t)1ULL);
v___x_3479_ = lean_usize_sub(v___x_3477_, v___x_3478_);
v___x_3480_ = lean_usize_land(v___x_3476_, v___x_3479_);
v_bkt_3481_ = lean_array_uget_borrowed(v_buckets_3459_, v___x_3480_);
v___x_3482_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3___redArg(v_a_3456_, v_bkt_3481_);
if (v___x_3482_ == 0)
{
lean_object* v___x_3483_; lean_object* v_size_x27_3484_; lean_object* v___x_3485_; lean_object* v_buckets_x27_3486_; lean_object* v___x_3487_; lean_object* v___x_3488_; lean_object* v___x_3489_; lean_object* v___x_3490_; lean_object* v___x_3491_; uint8_t v___x_3492_; 
v___x_3483_ = lean_unsigned_to_nat(1u);
v_size_x27_3484_ = lean_nat_add(v_size_3458_, v___x_3483_);
lean_dec(v_size_3458_);
lean_inc(v_bkt_3481_);
v___x_3485_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3485_, 0, v_a_3456_);
lean_ctor_set(v___x_3485_, 1, v_b_3457_);
lean_ctor_set(v___x_3485_, 2, v_bkt_3481_);
v_buckets_x27_3486_ = lean_array_uset(v_buckets_3459_, v___x_3480_, v___x_3485_);
v___x_3487_ = lean_unsigned_to_nat(4u);
v___x_3488_ = lean_nat_mul(v_size_x27_3484_, v___x_3487_);
v___x_3489_ = lean_unsigned_to_nat(3u);
v___x_3490_ = lean_nat_div(v___x_3488_, v___x_3489_);
lean_dec(v___x_3488_);
v___x_3491_ = lean_array_get_size(v_buckets_x27_3486_);
v___x_3492_ = lean_nat_dec_le(v___x_3490_, v___x_3491_);
lean_dec(v___x_3490_);
if (v___x_3492_ == 0)
{
lean_object* v_val_3493_; lean_object* v___x_3495_; 
v_val_3493_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4___redArg(v_buckets_x27_3486_);
if (v_isShared_3462_ == 0)
{
lean_ctor_set(v___x_3461_, 1, v_val_3493_);
lean_ctor_set(v___x_3461_, 0, v_size_x27_3484_);
v___x_3495_ = v___x_3461_;
goto v_reusejp_3494_;
}
else
{
lean_object* v_reuseFailAlloc_3496_; 
v_reuseFailAlloc_3496_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3496_, 0, v_size_x27_3484_);
lean_ctor_set(v_reuseFailAlloc_3496_, 1, v_val_3493_);
v___x_3495_ = v_reuseFailAlloc_3496_;
goto v_reusejp_3494_;
}
v_reusejp_3494_:
{
return v___x_3495_;
}
}
else
{
lean_object* v___x_3498_; 
if (v_isShared_3462_ == 0)
{
lean_ctor_set(v___x_3461_, 1, v_buckets_x27_3486_);
lean_ctor_set(v___x_3461_, 0, v_size_x27_3484_);
v___x_3498_ = v___x_3461_;
goto v_reusejp_3497_;
}
else
{
lean_object* v_reuseFailAlloc_3499_; 
v_reuseFailAlloc_3499_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3499_, 0, v_size_x27_3484_);
lean_ctor_set(v_reuseFailAlloc_3499_, 1, v_buckets_x27_3486_);
v___x_3498_ = v_reuseFailAlloc_3499_;
goto v_reusejp_3497_;
}
v_reusejp_3497_:
{
return v___x_3498_;
}
}
}
else
{
lean_object* v___x_3500_; lean_object* v_buckets_x27_3501_; lean_object* v___x_3502_; lean_object* v___x_3503_; lean_object* v___x_3505_; 
lean_inc(v_bkt_3481_);
v___x_3500_ = lean_box(0);
v_buckets_x27_3501_ = lean_array_uset(v_buckets_3459_, v___x_3480_, v___x_3500_);
v___x_3502_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__5___redArg(v_a_3456_, v_b_3457_, v_bkt_3481_);
v___x_3503_ = lean_array_uset(v_buckets_x27_3501_, v___x_3480_, v___x_3502_);
if (v_isShared_3462_ == 0)
{
lean_ctor_set(v___x_3461_, 1, v___x_3503_);
v___x_3505_ = v___x_3461_;
goto v_reusejp_3504_;
}
else
{
lean_object* v_reuseFailAlloc_3506_; 
v_reuseFailAlloc_3506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3506_, 0, v_size_3458_);
lean_ctor_set(v_reuseFailAlloc_3506_, 1, v___x_3503_);
v___x_3505_ = v_reuseFailAlloc_3506_;
goto v_reusejp_3504_;
}
v_reusejp_3504_:
{
return v___x_3505_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14___redArg(lean_object* v_a_3513_, lean_object* v_x_3514_){
_start:
{
if (lean_obj_tag(v_x_3514_) == 0)
{
lean_object* v___x_3515_; 
v___x_3515_ = lean_box(0);
return v___x_3515_;
}
else
{
lean_object* v_key_3516_; lean_object* v_value_3517_; lean_object* v_tail_3518_; uint8_t v___x_3519_; 
v_key_3516_ = lean_ctor_get(v_x_3514_, 0);
v_value_3517_ = lean_ctor_get(v_x_3514_, 1);
v_tail_3518_ = lean_ctor_get(v_x_3514_, 2);
v___x_3519_ = lean_string_dec_eq(v_key_3516_, v_a_3513_);
if (v___x_3519_ == 0)
{
v_x_3514_ = v_tail_3518_;
goto _start;
}
else
{
lean_object* v___x_3521_; 
lean_inc(v_value_3517_);
v___x_3521_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3521_, 0, v_value_3517_);
return v___x_3521_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14___redArg___boxed(lean_object* v_a_3522_, lean_object* v_x_3523_){
_start:
{
lean_object* v_res_3524_; 
v_res_3524_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14___redArg(v_a_3522_, v_x_3523_);
lean_dec(v_x_3523_);
lean_dec_ref(v_a_3522_);
return v_res_3524_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6___redArg(lean_object* v_m_3525_, lean_object* v_a_3526_){
_start:
{
lean_object* v_buckets_3527_; lean_object* v___x_3528_; uint64_t v___x_3529_; uint64_t v___x_3530_; uint64_t v___x_3531_; uint64_t v_fold_3532_; uint64_t v___x_3533_; uint64_t v___x_3534_; uint64_t v___x_3535_; size_t v___x_3536_; size_t v___x_3537_; size_t v___x_3538_; size_t v___x_3539_; size_t v___x_3540_; lean_object* v___x_3541_; lean_object* v___x_3542_; 
v_buckets_3527_ = lean_ctor_get(v_m_3525_, 1);
v___x_3528_ = lean_array_get_size(v_buckets_3527_);
v___x_3529_ = lean_string_hash(v_a_3526_);
v___x_3530_ = 32ULL;
v___x_3531_ = lean_uint64_shift_right(v___x_3529_, v___x_3530_);
v_fold_3532_ = lean_uint64_xor(v___x_3529_, v___x_3531_);
v___x_3533_ = 16ULL;
v___x_3534_ = lean_uint64_shift_right(v_fold_3532_, v___x_3533_);
v___x_3535_ = lean_uint64_xor(v_fold_3532_, v___x_3534_);
v___x_3536_ = lean_uint64_to_usize(v___x_3535_);
v___x_3537_ = lean_usize_of_nat(v___x_3528_);
v___x_3538_ = ((size_t)1ULL);
v___x_3539_ = lean_usize_sub(v___x_3537_, v___x_3538_);
v___x_3540_ = lean_usize_land(v___x_3536_, v___x_3539_);
v___x_3541_ = lean_array_uget_borrowed(v_buckets_3527_, v___x_3540_);
v___x_3542_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14___redArg(v_a_3526_, v___x_3541_);
return v___x_3542_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6___redArg___boxed(lean_object* v_m_3543_, lean_object* v_a_3544_){
_start:
{
lean_object* v_res_3545_; 
v_res_3545_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6___redArg(v_m_3543_, v_a_3544_);
lean_dec_ref(v_a_3544_);
lean_dec_ref(v_m_3543_);
return v_res_3545_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1___redArg(lean_object* v_a_3546_, lean_object* v_x_3547_){
_start:
{
if (lean_obj_tag(v_x_3547_) == 0)
{
lean_object* v___x_3548_; 
v___x_3548_ = lean_box(0);
return v___x_3548_;
}
else
{
lean_object* v_key_3549_; lean_object* v_value_3550_; lean_object* v_tail_3551_; lean_object* v_fst_3552_; lean_object* v_snd_3553_; lean_object* v_fst_3554_; lean_object* v_snd_3555_; uint8_t v___x_3556_; 
v_key_3549_ = lean_ctor_get(v_x_3547_, 0);
v_value_3550_ = lean_ctor_get(v_x_3547_, 1);
v_tail_3551_ = lean_ctor_get(v_x_3547_, 2);
v_fst_3552_ = lean_ctor_get(v_key_3549_, 0);
v_snd_3553_ = lean_ctor_get(v_key_3549_, 1);
v_fst_3554_ = lean_ctor_get(v_a_3546_, 0);
v_snd_3555_ = lean_ctor_get(v_a_3546_, 1);
v___x_3556_ = lean_nat_dec_eq(v_fst_3552_, v_fst_3554_);
if (v___x_3556_ == 0)
{
v_x_3547_ = v_tail_3551_;
goto _start;
}
else
{
uint8_t v___x_3558_; 
v___x_3558_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1_spec__2(v_snd_3553_, v_snd_3555_);
if (v___x_3558_ == 0)
{
v_x_3547_ = v_tail_3551_;
goto _start;
}
else
{
lean_object* v___x_3560_; 
lean_inc(v_value_3550_);
v___x_3560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3560_, 0, v_value_3550_);
return v___x_3560_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1___redArg___boxed(lean_object* v_a_3561_, lean_object* v_x_3562_){
_start:
{
lean_object* v_res_3563_; 
v_res_3563_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1___redArg(v_a_3561_, v_x_3562_);
lean_dec(v_x_3562_);
lean_dec_ref(v_a_3561_);
return v_res_3563_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1___redArg(lean_object* v_m_3564_, lean_object* v_a_3565_){
_start:
{
lean_object* v_buckets_3566_; lean_object* v_fst_3567_; lean_object* v_snd_3568_; lean_object* v___x_3569_; uint64_t v___x_3570_; uint64_t v___y_3572_; 
v_buckets_3566_ = lean_ctor_get(v_m_3564_, 1);
v_fst_3567_ = lean_ctor_get(v_a_3565_, 0);
v_snd_3568_ = lean_ctor_get(v_a_3565_, 1);
v___x_3569_ = lean_array_get_size(v_buckets_3566_);
v___x_3570_ = lean_uint64_of_nat(v_fst_3567_);
if (lean_obj_tag(v_snd_3568_) == 0)
{
uint64_t v___x_3587_; 
v___x_3587_ = 11ULL;
v___y_3572_ = v___x_3587_;
goto v___jp_3571_;
}
else
{
lean_object* v_val_3588_; uint64_t v___x_3589_; uint64_t v___x_3590_; uint64_t v___x_3591_; 
v_val_3588_ = lean_ctor_get(v_snd_3568_, 0);
v___x_3589_ = lean_uint64_of_nat(v_val_3588_);
v___x_3590_ = 13ULL;
v___x_3591_ = lean_uint64_mix_hash(v___x_3589_, v___x_3590_);
v___y_3572_ = v___x_3591_;
goto v___jp_3571_;
}
v___jp_3571_:
{
uint64_t v___x_3573_; uint64_t v___x_3574_; uint64_t v___x_3575_; uint64_t v_fold_3576_; uint64_t v___x_3577_; uint64_t v___x_3578_; uint64_t v___x_3579_; size_t v___x_3580_; size_t v___x_3581_; size_t v___x_3582_; size_t v___x_3583_; size_t v___x_3584_; lean_object* v___x_3585_; lean_object* v___x_3586_; 
v___x_3573_ = lean_uint64_mix_hash(v___x_3570_, v___y_3572_);
v___x_3574_ = 32ULL;
v___x_3575_ = lean_uint64_shift_right(v___x_3573_, v___x_3574_);
v_fold_3576_ = lean_uint64_xor(v___x_3573_, v___x_3575_);
v___x_3577_ = 16ULL;
v___x_3578_ = lean_uint64_shift_right(v_fold_3576_, v___x_3577_);
v___x_3579_ = lean_uint64_xor(v_fold_3576_, v___x_3578_);
v___x_3580_ = lean_uint64_to_usize(v___x_3579_);
v___x_3581_ = lean_usize_of_nat(v___x_3569_);
v___x_3582_ = ((size_t)1ULL);
v___x_3583_ = lean_usize_sub(v___x_3581_, v___x_3582_);
v___x_3584_ = lean_usize_land(v___x_3580_, v___x_3583_);
v___x_3585_ = lean_array_uget_borrowed(v_buckets_3566_, v___x_3584_);
v___x_3586_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1___redArg(v_a_3565_, v___x_3585_);
return v___x_3586_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1___redArg___boxed(lean_object* v_m_3592_, lean_object* v_a_3593_){
_start:
{
lean_object* v_res_3594_; 
v_res_3594_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1___redArg(v_m_3592_, v_a_3593_);
lean_dec_ref(v_a_3593_);
lean_dec_ref(v_m_3592_);
return v_res_3594_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16___redArg(lean_object* v_a_3595_, lean_object* v_x_3596_){
_start:
{
if (lean_obj_tag(v_x_3596_) == 0)
{
uint8_t v___x_3597_; 
v___x_3597_ = 0;
return v___x_3597_;
}
else
{
lean_object* v_key_3598_; lean_object* v_tail_3599_; uint8_t v___x_3600_; 
v_key_3598_ = lean_ctor_get(v_x_3596_, 0);
v_tail_3599_ = lean_ctor_get(v_x_3596_, 2);
v___x_3600_ = lean_string_dec_eq(v_key_3598_, v_a_3595_);
if (v___x_3600_ == 0)
{
v_x_3596_ = v_tail_3599_;
goto _start;
}
else
{
return v___x_3600_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16___redArg___boxed(lean_object* v_a_3602_, lean_object* v_x_3603_){
_start:
{
uint8_t v_res_3604_; lean_object* v_r_3605_; 
v_res_3604_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16___redArg(v_a_3602_, v_x_3603_);
lean_dec(v_x_3603_);
lean_dec_ref(v_a_3602_);
v_r_3605_ = lean_box(v_res_3604_);
return v_r_3605_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__18___redArg(lean_object* v_a_3606_, lean_object* v_b_3607_, lean_object* v_x_3608_){
_start:
{
if (lean_obj_tag(v_x_3608_) == 0)
{
lean_dec(v_b_3607_);
lean_dec_ref(v_a_3606_);
return v_x_3608_;
}
else
{
lean_object* v_key_3609_; lean_object* v_value_3610_; lean_object* v_tail_3611_; lean_object* v___x_3613_; uint8_t v_isShared_3614_; uint8_t v_isSharedCheck_3623_; 
v_key_3609_ = lean_ctor_get(v_x_3608_, 0);
v_value_3610_ = lean_ctor_get(v_x_3608_, 1);
v_tail_3611_ = lean_ctor_get(v_x_3608_, 2);
v_isSharedCheck_3623_ = !lean_is_exclusive(v_x_3608_);
if (v_isSharedCheck_3623_ == 0)
{
v___x_3613_ = v_x_3608_;
v_isShared_3614_ = v_isSharedCheck_3623_;
goto v_resetjp_3612_;
}
else
{
lean_inc(v_tail_3611_);
lean_inc(v_value_3610_);
lean_inc(v_key_3609_);
lean_dec(v_x_3608_);
v___x_3613_ = lean_box(0);
v_isShared_3614_ = v_isSharedCheck_3623_;
goto v_resetjp_3612_;
}
v_resetjp_3612_:
{
uint8_t v___x_3615_; 
v___x_3615_ = lean_string_dec_eq(v_key_3609_, v_a_3606_);
if (v___x_3615_ == 0)
{
lean_object* v___x_3616_; lean_object* v___x_3618_; 
v___x_3616_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__18___redArg(v_a_3606_, v_b_3607_, v_tail_3611_);
if (v_isShared_3614_ == 0)
{
lean_ctor_set(v___x_3613_, 2, v___x_3616_);
v___x_3618_ = v___x_3613_;
goto v_reusejp_3617_;
}
else
{
lean_object* v_reuseFailAlloc_3619_; 
v_reuseFailAlloc_3619_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3619_, 0, v_key_3609_);
lean_ctor_set(v_reuseFailAlloc_3619_, 1, v_value_3610_);
lean_ctor_set(v_reuseFailAlloc_3619_, 2, v___x_3616_);
v___x_3618_ = v_reuseFailAlloc_3619_;
goto v_reusejp_3617_;
}
v_reusejp_3617_:
{
return v___x_3618_;
}
}
else
{
lean_object* v___x_3621_; 
lean_dec(v_value_3610_);
lean_dec(v_key_3609_);
if (v_isShared_3614_ == 0)
{
lean_ctor_set(v___x_3613_, 1, v_b_3607_);
lean_ctor_set(v___x_3613_, 0, v_a_3606_);
v___x_3621_ = v___x_3613_;
goto v_reusejp_3620_;
}
else
{
lean_object* v_reuseFailAlloc_3622_; 
v_reuseFailAlloc_3622_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3622_, 0, v_a_3606_);
lean_ctor_set(v_reuseFailAlloc_3622_, 1, v_b_3607_);
lean_ctor_set(v_reuseFailAlloc_3622_, 2, v_tail_3611_);
v___x_3621_ = v_reuseFailAlloc_3622_;
goto v_reusejp_3620_;
}
v_reusejp_3620_:
{
return v___x_3621_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21_spec__24___redArg(lean_object* v_x_3624_, lean_object* v_x_3625_){
_start:
{
if (lean_obj_tag(v_x_3625_) == 0)
{
return v_x_3624_;
}
else
{
lean_object* v_key_3626_; lean_object* v_value_3627_; lean_object* v_tail_3628_; lean_object* v___x_3630_; uint8_t v_isShared_3631_; uint8_t v_isSharedCheck_3651_; 
v_key_3626_ = lean_ctor_get(v_x_3625_, 0);
v_value_3627_ = lean_ctor_get(v_x_3625_, 1);
v_tail_3628_ = lean_ctor_get(v_x_3625_, 2);
v_isSharedCheck_3651_ = !lean_is_exclusive(v_x_3625_);
if (v_isSharedCheck_3651_ == 0)
{
v___x_3630_ = v_x_3625_;
v_isShared_3631_ = v_isSharedCheck_3651_;
goto v_resetjp_3629_;
}
else
{
lean_inc(v_tail_3628_);
lean_inc(v_value_3627_);
lean_inc(v_key_3626_);
lean_dec(v_x_3625_);
v___x_3630_ = lean_box(0);
v_isShared_3631_ = v_isSharedCheck_3651_;
goto v_resetjp_3629_;
}
v_resetjp_3629_:
{
lean_object* v___x_3632_; uint64_t v___x_3633_; uint64_t v___x_3634_; uint64_t v___x_3635_; uint64_t v_fold_3636_; uint64_t v___x_3637_; uint64_t v___x_3638_; uint64_t v___x_3639_; size_t v___x_3640_; size_t v___x_3641_; size_t v___x_3642_; size_t v___x_3643_; size_t v___x_3644_; lean_object* v___x_3645_; lean_object* v___x_3647_; 
v___x_3632_ = lean_array_get_size(v_x_3624_);
v___x_3633_ = lean_string_hash(v_key_3626_);
v___x_3634_ = 32ULL;
v___x_3635_ = lean_uint64_shift_right(v___x_3633_, v___x_3634_);
v_fold_3636_ = lean_uint64_xor(v___x_3633_, v___x_3635_);
v___x_3637_ = 16ULL;
v___x_3638_ = lean_uint64_shift_right(v_fold_3636_, v___x_3637_);
v___x_3639_ = lean_uint64_xor(v_fold_3636_, v___x_3638_);
v___x_3640_ = lean_uint64_to_usize(v___x_3639_);
v___x_3641_ = lean_usize_of_nat(v___x_3632_);
v___x_3642_ = ((size_t)1ULL);
v___x_3643_ = lean_usize_sub(v___x_3641_, v___x_3642_);
v___x_3644_ = lean_usize_land(v___x_3640_, v___x_3643_);
v___x_3645_ = lean_array_uget_borrowed(v_x_3624_, v___x_3644_);
lean_inc(v___x_3645_);
if (v_isShared_3631_ == 0)
{
lean_ctor_set(v___x_3630_, 2, v___x_3645_);
v___x_3647_ = v___x_3630_;
goto v_reusejp_3646_;
}
else
{
lean_object* v_reuseFailAlloc_3650_; 
v_reuseFailAlloc_3650_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3650_, 0, v_key_3626_);
lean_ctor_set(v_reuseFailAlloc_3650_, 1, v_value_3627_);
lean_ctor_set(v_reuseFailAlloc_3650_, 2, v___x_3645_);
v___x_3647_ = v_reuseFailAlloc_3650_;
goto v_reusejp_3646_;
}
v_reusejp_3646_:
{
lean_object* v___x_3648_; 
v___x_3648_ = lean_array_uset(v_x_3624_, v___x_3644_, v___x_3647_);
v_x_3624_ = v___x_3648_;
v_x_3625_ = v_tail_3628_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21___redArg(lean_object* v_i_3652_, lean_object* v_source_3653_, lean_object* v_target_3654_){
_start:
{
lean_object* v___x_3655_; uint8_t v___x_3656_; 
v___x_3655_ = lean_array_get_size(v_source_3653_);
v___x_3656_ = lean_nat_dec_lt(v_i_3652_, v___x_3655_);
if (v___x_3656_ == 0)
{
lean_dec_ref(v_source_3653_);
lean_dec(v_i_3652_);
return v_target_3654_;
}
else
{
lean_object* v_es_3657_; lean_object* v___x_3658_; lean_object* v_source_3659_; lean_object* v_target_3660_; lean_object* v___x_3661_; lean_object* v___x_3662_; 
v_es_3657_ = lean_array_fget(v_source_3653_, v_i_3652_);
v___x_3658_ = lean_box(0);
v_source_3659_ = lean_array_fset(v_source_3653_, v_i_3652_, v___x_3658_);
v_target_3660_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21_spec__24___redArg(v_target_3654_, v_es_3657_);
v___x_3661_ = lean_unsigned_to_nat(1u);
v___x_3662_ = lean_nat_add(v_i_3652_, v___x_3661_);
lean_dec(v_i_3652_);
v_i_3652_ = v___x_3662_;
v_source_3653_ = v_source_3659_;
v_target_3654_ = v_target_3660_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17___redArg(lean_object* v_data_3664_){
_start:
{
lean_object* v___x_3665_; lean_object* v___x_3666_; lean_object* v_nbuckets_3667_; lean_object* v___x_3668_; lean_object* v___x_3669_; lean_object* v___x_3670_; lean_object* v___x_3671_; lean_object* v___x_3672_; 
v___x_3665_ = lean_array_get_size(v_data_3664_);
v___x_3666_ = lean_unsigned_to_nat(2u);
v_nbuckets_3667_ = lean_nat_mul(v___x_3665_, v___x_3666_);
v___x_3668_ = lean_unsigned_to_nat(0u);
v___x_3669_ = lean_box(0);
v___x_3670_ = lean_mk_array(v_nbuckets_3667_, v___x_3669_);
v___x_3671_ = lean_array_propagate_mark(v_data_3664_, v___x_3670_);
v___x_3672_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21___redArg(v___x_3668_, v_data_3664_, v___x_3671_);
return v___x_3672_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7___redArg(lean_object* v_m_3673_, lean_object* v_a_3674_, lean_object* v_b_3675_){
_start:
{
lean_object* v_size_3676_; lean_object* v_buckets_3677_; lean_object* v___x_3679_; uint8_t v_isShared_3680_; uint8_t v_isSharedCheck_3720_; 
v_size_3676_ = lean_ctor_get(v_m_3673_, 0);
v_buckets_3677_ = lean_ctor_get(v_m_3673_, 1);
v_isSharedCheck_3720_ = !lean_is_exclusive(v_m_3673_);
if (v_isSharedCheck_3720_ == 0)
{
v___x_3679_ = v_m_3673_;
v_isShared_3680_ = v_isSharedCheck_3720_;
goto v_resetjp_3678_;
}
else
{
lean_inc(v_buckets_3677_);
lean_inc(v_size_3676_);
lean_dec(v_m_3673_);
v___x_3679_ = lean_box(0);
v_isShared_3680_ = v_isSharedCheck_3720_;
goto v_resetjp_3678_;
}
v_resetjp_3678_:
{
lean_object* v___x_3681_; uint64_t v___x_3682_; uint64_t v___x_3683_; uint64_t v___x_3684_; uint64_t v_fold_3685_; uint64_t v___x_3686_; uint64_t v___x_3687_; uint64_t v___x_3688_; size_t v___x_3689_; size_t v___x_3690_; size_t v___x_3691_; size_t v___x_3692_; size_t v___x_3693_; lean_object* v_bkt_3694_; uint8_t v___x_3695_; 
v___x_3681_ = lean_array_get_size(v_buckets_3677_);
v___x_3682_ = lean_string_hash(v_a_3674_);
v___x_3683_ = 32ULL;
v___x_3684_ = lean_uint64_shift_right(v___x_3682_, v___x_3683_);
v_fold_3685_ = lean_uint64_xor(v___x_3682_, v___x_3684_);
v___x_3686_ = 16ULL;
v___x_3687_ = lean_uint64_shift_right(v_fold_3685_, v___x_3686_);
v___x_3688_ = lean_uint64_xor(v_fold_3685_, v___x_3687_);
v___x_3689_ = lean_uint64_to_usize(v___x_3688_);
v___x_3690_ = lean_usize_of_nat(v___x_3681_);
v___x_3691_ = ((size_t)1ULL);
v___x_3692_ = lean_usize_sub(v___x_3690_, v___x_3691_);
v___x_3693_ = lean_usize_land(v___x_3689_, v___x_3692_);
v_bkt_3694_ = lean_array_uget_borrowed(v_buckets_3677_, v___x_3693_);
v___x_3695_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16___redArg(v_a_3674_, v_bkt_3694_);
if (v___x_3695_ == 0)
{
lean_object* v___x_3696_; lean_object* v_size_x27_3697_; lean_object* v___x_3698_; lean_object* v_buckets_x27_3699_; lean_object* v___x_3700_; lean_object* v___x_3701_; lean_object* v___x_3702_; lean_object* v___x_3703_; lean_object* v___x_3704_; uint8_t v___x_3705_; 
v___x_3696_ = lean_unsigned_to_nat(1u);
v_size_x27_3697_ = lean_nat_add(v_size_3676_, v___x_3696_);
lean_dec(v_size_3676_);
lean_inc(v_bkt_3694_);
v___x_3698_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3698_, 0, v_a_3674_);
lean_ctor_set(v___x_3698_, 1, v_b_3675_);
lean_ctor_set(v___x_3698_, 2, v_bkt_3694_);
v_buckets_x27_3699_ = lean_array_uset(v_buckets_3677_, v___x_3693_, v___x_3698_);
v___x_3700_ = lean_unsigned_to_nat(4u);
v___x_3701_ = lean_nat_mul(v_size_x27_3697_, v___x_3700_);
v___x_3702_ = lean_unsigned_to_nat(3u);
v___x_3703_ = lean_nat_div(v___x_3701_, v___x_3702_);
lean_dec(v___x_3701_);
v___x_3704_ = lean_array_get_size(v_buckets_x27_3699_);
v___x_3705_ = lean_nat_dec_le(v___x_3703_, v___x_3704_);
lean_dec(v___x_3703_);
if (v___x_3705_ == 0)
{
lean_object* v_val_3706_; lean_object* v___x_3708_; 
v_val_3706_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17___redArg(v_buckets_x27_3699_);
if (v_isShared_3680_ == 0)
{
lean_ctor_set(v___x_3679_, 1, v_val_3706_);
lean_ctor_set(v___x_3679_, 0, v_size_x27_3697_);
v___x_3708_ = v___x_3679_;
goto v_reusejp_3707_;
}
else
{
lean_object* v_reuseFailAlloc_3709_; 
v_reuseFailAlloc_3709_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3709_, 0, v_size_x27_3697_);
lean_ctor_set(v_reuseFailAlloc_3709_, 1, v_val_3706_);
v___x_3708_ = v_reuseFailAlloc_3709_;
goto v_reusejp_3707_;
}
v_reusejp_3707_:
{
return v___x_3708_;
}
}
else
{
lean_object* v___x_3711_; 
if (v_isShared_3680_ == 0)
{
lean_ctor_set(v___x_3679_, 1, v_buckets_x27_3699_);
lean_ctor_set(v___x_3679_, 0, v_size_x27_3697_);
v___x_3711_ = v___x_3679_;
goto v_reusejp_3710_;
}
else
{
lean_object* v_reuseFailAlloc_3712_; 
v_reuseFailAlloc_3712_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3712_, 0, v_size_x27_3697_);
lean_ctor_set(v_reuseFailAlloc_3712_, 1, v_buckets_x27_3699_);
v___x_3711_ = v_reuseFailAlloc_3712_;
goto v_reusejp_3710_;
}
v_reusejp_3710_:
{
return v___x_3711_;
}
}
}
else
{
lean_object* v___x_3713_; lean_object* v_buckets_x27_3714_; lean_object* v___x_3715_; lean_object* v___x_3716_; lean_object* v___x_3718_; 
lean_inc(v_bkt_3694_);
v___x_3713_ = lean_box(0);
v_buckets_x27_3714_ = lean_array_uset(v_buckets_3677_, v___x_3693_, v___x_3713_);
v___x_3715_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__18___redArg(v_a_3674_, v_b_3675_, v_bkt_3694_);
v___x_3716_ = lean_array_uset(v_buckets_x27_3714_, v___x_3693_, v___x_3715_);
if (v_isShared_3680_ == 0)
{
lean_ctor_set(v___x_3679_, 1, v___x_3716_);
v___x_3718_ = v___x_3679_;
goto v_reusejp_3717_;
}
else
{
lean_object* v_reuseFailAlloc_3719_; 
v_reuseFailAlloc_3719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3719_, 0, v_size_3676_);
lean_ctor_set(v_reuseFailAlloc_3719_, 1, v___x_3716_);
v___x_3718_ = v_reuseFailAlloc_3719_;
goto v_reusejp_3717_;
}
v_reusejp_3717_:
{
return v___x_3718_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13_spec__18___redArg(lean_object* v_x_3721_, lean_object* v_x_3722_){
_start:
{
if (lean_obj_tag(v_x_3722_) == 0)
{
return v_x_3721_;
}
else
{
lean_object* v_key_3723_; lean_object* v_value_3724_; lean_object* v_tail_3725_; lean_object* v___x_3727_; uint8_t v_isShared_3728_; uint8_t v_isSharedCheck_3748_; 
v_key_3723_ = lean_ctor_get(v_x_3722_, 0);
v_value_3724_ = lean_ctor_get(v_x_3722_, 1);
v_tail_3725_ = lean_ctor_get(v_x_3722_, 2);
v_isSharedCheck_3748_ = !lean_is_exclusive(v_x_3722_);
if (v_isSharedCheck_3748_ == 0)
{
v___x_3727_ = v_x_3722_;
v_isShared_3728_ = v_isSharedCheck_3748_;
goto v_resetjp_3726_;
}
else
{
lean_inc(v_tail_3725_);
lean_inc(v_value_3724_);
lean_inc(v_key_3723_);
lean_dec(v_x_3722_);
v___x_3727_ = lean_box(0);
v_isShared_3728_ = v_isSharedCheck_3748_;
goto v_resetjp_3726_;
}
v_resetjp_3726_:
{
lean_object* v___x_3729_; uint64_t v___x_3730_; uint64_t v___x_3731_; uint64_t v___x_3732_; uint64_t v_fold_3733_; uint64_t v___x_3734_; uint64_t v___x_3735_; uint64_t v___x_3736_; size_t v___x_3737_; size_t v___x_3738_; size_t v___x_3739_; size_t v___x_3740_; size_t v___x_3741_; lean_object* v___x_3742_; lean_object* v___x_3744_; 
v___x_3729_ = lean_array_get_size(v_x_3721_);
v___x_3730_ = lean_uint64_of_nat(v_key_3723_);
v___x_3731_ = 32ULL;
v___x_3732_ = lean_uint64_shift_right(v___x_3730_, v___x_3731_);
v_fold_3733_ = lean_uint64_xor(v___x_3730_, v___x_3732_);
v___x_3734_ = 16ULL;
v___x_3735_ = lean_uint64_shift_right(v_fold_3733_, v___x_3734_);
v___x_3736_ = lean_uint64_xor(v_fold_3733_, v___x_3735_);
v___x_3737_ = lean_uint64_to_usize(v___x_3736_);
v___x_3738_ = lean_usize_of_nat(v___x_3729_);
v___x_3739_ = ((size_t)1ULL);
v___x_3740_ = lean_usize_sub(v___x_3738_, v___x_3739_);
v___x_3741_ = lean_usize_land(v___x_3737_, v___x_3740_);
v___x_3742_ = lean_array_uget_borrowed(v_x_3721_, v___x_3741_);
lean_inc(v___x_3742_);
if (v_isShared_3728_ == 0)
{
lean_ctor_set(v___x_3727_, 2, v___x_3742_);
v___x_3744_ = v___x_3727_;
goto v_reusejp_3743_;
}
else
{
lean_object* v_reuseFailAlloc_3747_; 
v_reuseFailAlloc_3747_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3747_, 0, v_key_3723_);
lean_ctor_set(v_reuseFailAlloc_3747_, 1, v_value_3724_);
lean_ctor_set(v_reuseFailAlloc_3747_, 2, v___x_3742_);
v___x_3744_ = v_reuseFailAlloc_3747_;
goto v_reusejp_3743_;
}
v_reusejp_3743_:
{
lean_object* v___x_3745_; 
v___x_3745_ = lean_array_uset(v_x_3721_, v___x_3741_, v___x_3744_);
v_x_3721_ = v___x_3745_;
v_x_3722_ = v_tail_3725_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13___redArg(lean_object* v_i_3749_, lean_object* v_source_3750_, lean_object* v_target_3751_){
_start:
{
lean_object* v___x_3752_; uint8_t v___x_3753_; 
v___x_3752_ = lean_array_get_size(v_source_3750_);
v___x_3753_ = lean_nat_dec_lt(v_i_3749_, v___x_3752_);
if (v___x_3753_ == 0)
{
lean_dec_ref(v_source_3750_);
lean_dec(v_i_3749_);
return v_target_3751_;
}
else
{
lean_object* v_es_3754_; lean_object* v___x_3755_; lean_object* v_source_3756_; lean_object* v_target_3757_; lean_object* v___x_3758_; lean_object* v___x_3759_; 
v_es_3754_ = lean_array_fget(v_source_3750_, v_i_3749_);
v___x_3755_ = lean_box(0);
v_source_3756_ = lean_array_fset(v_source_3750_, v_i_3749_, v___x_3755_);
v_target_3757_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13_spec__18___redArg(v_target_3751_, v_es_3754_);
v___x_3758_ = lean_unsigned_to_nat(1u);
v___x_3759_ = lean_nat_add(v_i_3749_, v___x_3758_);
lean_dec(v_i_3749_);
v_i_3749_ = v___x_3759_;
v_source_3750_ = v_source_3756_;
v_target_3751_ = v_target_3757_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10___redArg(lean_object* v_data_3761_){
_start:
{
lean_object* v___x_3762_; lean_object* v___x_3763_; lean_object* v_nbuckets_3764_; lean_object* v___x_3765_; lean_object* v___x_3766_; lean_object* v___x_3767_; lean_object* v___x_3768_; lean_object* v___x_3769_; 
v___x_3762_ = lean_array_get_size(v_data_3761_);
v___x_3763_ = lean_unsigned_to_nat(2u);
v_nbuckets_3764_ = lean_nat_mul(v___x_3762_, v___x_3763_);
v___x_3765_ = lean_unsigned_to_nat(0u);
v___x_3766_ = lean_box(0);
v___x_3767_ = lean_mk_array(v_nbuckets_3764_, v___x_3766_);
v___x_3768_ = lean_array_propagate_mark(v_data_3761_, v___x_3767_);
v___x_3769_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13___redArg(v___x_3765_, v_data_3761_, v___x_3768_);
return v___x_3769_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9___redArg(lean_object* v_a_3770_, lean_object* v_x_3771_){
_start:
{
if (lean_obj_tag(v_x_3771_) == 0)
{
uint8_t v___x_3772_; 
v___x_3772_ = 0;
return v___x_3772_;
}
else
{
lean_object* v_key_3773_; lean_object* v_tail_3774_; uint8_t v___x_3775_; 
v_key_3773_ = lean_ctor_get(v_x_3771_, 0);
v_tail_3774_ = lean_ctor_get(v_x_3771_, 2);
v___x_3775_ = lean_nat_dec_eq(v_key_3773_, v_a_3770_);
if (v___x_3775_ == 0)
{
v_x_3771_ = v_tail_3774_;
goto _start;
}
else
{
return v___x_3775_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9___redArg___boxed(lean_object* v_a_3777_, lean_object* v_x_3778_){
_start:
{
uint8_t v_res_3779_; lean_object* v_r_3780_; 
v_res_3779_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9___redArg(v_a_3777_, v_x_3778_);
lean_dec(v_x_3778_);
lean_dec(v_a_3777_);
v_r_3780_ = lean_box(v_res_3779_);
return v_r_3780_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__11___redArg(lean_object* v_a_3781_, lean_object* v_b_3782_, lean_object* v_x_3783_){
_start:
{
if (lean_obj_tag(v_x_3783_) == 0)
{
lean_dec(v_b_3782_);
lean_dec(v_a_3781_);
return v_x_3783_;
}
else
{
lean_object* v_key_3784_; lean_object* v_value_3785_; lean_object* v_tail_3786_; lean_object* v___x_3788_; uint8_t v_isShared_3789_; uint8_t v_isSharedCheck_3798_; 
v_key_3784_ = lean_ctor_get(v_x_3783_, 0);
v_value_3785_ = lean_ctor_get(v_x_3783_, 1);
v_tail_3786_ = lean_ctor_get(v_x_3783_, 2);
v_isSharedCheck_3798_ = !lean_is_exclusive(v_x_3783_);
if (v_isSharedCheck_3798_ == 0)
{
v___x_3788_ = v_x_3783_;
v_isShared_3789_ = v_isSharedCheck_3798_;
goto v_resetjp_3787_;
}
else
{
lean_inc(v_tail_3786_);
lean_inc(v_value_3785_);
lean_inc(v_key_3784_);
lean_dec(v_x_3783_);
v___x_3788_ = lean_box(0);
v_isShared_3789_ = v_isSharedCheck_3798_;
goto v_resetjp_3787_;
}
v_resetjp_3787_:
{
uint8_t v___x_3790_; 
v___x_3790_ = lean_nat_dec_eq(v_key_3784_, v_a_3781_);
if (v___x_3790_ == 0)
{
lean_object* v___x_3791_; lean_object* v___x_3793_; 
v___x_3791_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__11___redArg(v_a_3781_, v_b_3782_, v_tail_3786_);
if (v_isShared_3789_ == 0)
{
lean_ctor_set(v___x_3788_, 2, v___x_3791_);
v___x_3793_ = v___x_3788_;
goto v_reusejp_3792_;
}
else
{
lean_object* v_reuseFailAlloc_3794_; 
v_reuseFailAlloc_3794_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3794_, 0, v_key_3784_);
lean_ctor_set(v_reuseFailAlloc_3794_, 1, v_value_3785_);
lean_ctor_set(v_reuseFailAlloc_3794_, 2, v___x_3791_);
v___x_3793_ = v_reuseFailAlloc_3794_;
goto v_reusejp_3792_;
}
v_reusejp_3792_:
{
return v___x_3793_;
}
}
else
{
lean_object* v___x_3796_; 
lean_dec(v_value_3785_);
lean_dec(v_key_3784_);
if (v_isShared_3789_ == 0)
{
lean_ctor_set(v___x_3788_, 1, v_b_3782_);
lean_ctor_set(v___x_3788_, 0, v_a_3781_);
v___x_3796_ = v___x_3788_;
goto v_reusejp_3795_;
}
else
{
lean_object* v_reuseFailAlloc_3797_; 
v_reuseFailAlloc_3797_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3797_, 0, v_a_3781_);
lean_ctor_set(v_reuseFailAlloc_3797_, 1, v_b_3782_);
lean_ctor_set(v_reuseFailAlloc_3797_, 2, v_tail_3786_);
v___x_3796_ = v_reuseFailAlloc_3797_;
goto v_reusejp_3795_;
}
v_reusejp_3795_:
{
return v___x_3796_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4___redArg(lean_object* v_m_3799_, lean_object* v_a_3800_, lean_object* v_b_3801_){
_start:
{
lean_object* v_size_3802_; lean_object* v_buckets_3803_; lean_object* v___x_3805_; uint8_t v_isShared_3806_; uint8_t v_isSharedCheck_3846_; 
v_size_3802_ = lean_ctor_get(v_m_3799_, 0);
v_buckets_3803_ = lean_ctor_get(v_m_3799_, 1);
v_isSharedCheck_3846_ = !lean_is_exclusive(v_m_3799_);
if (v_isSharedCheck_3846_ == 0)
{
v___x_3805_ = v_m_3799_;
v_isShared_3806_ = v_isSharedCheck_3846_;
goto v_resetjp_3804_;
}
else
{
lean_inc(v_buckets_3803_);
lean_inc(v_size_3802_);
lean_dec(v_m_3799_);
v___x_3805_ = lean_box(0);
v_isShared_3806_ = v_isSharedCheck_3846_;
goto v_resetjp_3804_;
}
v_resetjp_3804_:
{
lean_object* v___x_3807_; uint64_t v___x_3808_; uint64_t v___x_3809_; uint64_t v___x_3810_; uint64_t v_fold_3811_; uint64_t v___x_3812_; uint64_t v___x_3813_; uint64_t v___x_3814_; size_t v___x_3815_; size_t v___x_3816_; size_t v___x_3817_; size_t v___x_3818_; size_t v___x_3819_; lean_object* v_bkt_3820_; uint8_t v___x_3821_; 
v___x_3807_ = lean_array_get_size(v_buckets_3803_);
v___x_3808_ = lean_uint64_of_nat(v_a_3800_);
v___x_3809_ = 32ULL;
v___x_3810_ = lean_uint64_shift_right(v___x_3808_, v___x_3809_);
v_fold_3811_ = lean_uint64_xor(v___x_3808_, v___x_3810_);
v___x_3812_ = 16ULL;
v___x_3813_ = lean_uint64_shift_right(v_fold_3811_, v___x_3812_);
v___x_3814_ = lean_uint64_xor(v_fold_3811_, v___x_3813_);
v___x_3815_ = lean_uint64_to_usize(v___x_3814_);
v___x_3816_ = lean_usize_of_nat(v___x_3807_);
v___x_3817_ = ((size_t)1ULL);
v___x_3818_ = lean_usize_sub(v___x_3816_, v___x_3817_);
v___x_3819_ = lean_usize_land(v___x_3815_, v___x_3818_);
v_bkt_3820_ = lean_array_uget_borrowed(v_buckets_3803_, v___x_3819_);
v___x_3821_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9___redArg(v_a_3800_, v_bkt_3820_);
if (v___x_3821_ == 0)
{
lean_object* v___x_3822_; lean_object* v_size_x27_3823_; lean_object* v___x_3824_; lean_object* v_buckets_x27_3825_; lean_object* v___x_3826_; lean_object* v___x_3827_; lean_object* v___x_3828_; lean_object* v___x_3829_; lean_object* v___x_3830_; uint8_t v___x_3831_; 
v___x_3822_ = lean_unsigned_to_nat(1u);
v_size_x27_3823_ = lean_nat_add(v_size_3802_, v___x_3822_);
lean_dec(v_size_3802_);
lean_inc(v_bkt_3820_);
v___x_3824_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3824_, 0, v_a_3800_);
lean_ctor_set(v___x_3824_, 1, v_b_3801_);
lean_ctor_set(v___x_3824_, 2, v_bkt_3820_);
v_buckets_x27_3825_ = lean_array_uset(v_buckets_3803_, v___x_3819_, v___x_3824_);
v___x_3826_ = lean_unsigned_to_nat(4u);
v___x_3827_ = lean_nat_mul(v_size_x27_3823_, v___x_3826_);
v___x_3828_ = lean_unsigned_to_nat(3u);
v___x_3829_ = lean_nat_div(v___x_3827_, v___x_3828_);
lean_dec(v___x_3827_);
v___x_3830_ = lean_array_get_size(v_buckets_x27_3825_);
v___x_3831_ = lean_nat_dec_le(v___x_3829_, v___x_3830_);
lean_dec(v___x_3829_);
if (v___x_3831_ == 0)
{
lean_object* v_val_3832_; lean_object* v___x_3834_; 
v_val_3832_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10___redArg(v_buckets_x27_3825_);
if (v_isShared_3806_ == 0)
{
lean_ctor_set(v___x_3805_, 1, v_val_3832_);
lean_ctor_set(v___x_3805_, 0, v_size_x27_3823_);
v___x_3834_ = v___x_3805_;
goto v_reusejp_3833_;
}
else
{
lean_object* v_reuseFailAlloc_3835_; 
v_reuseFailAlloc_3835_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3835_, 0, v_size_x27_3823_);
lean_ctor_set(v_reuseFailAlloc_3835_, 1, v_val_3832_);
v___x_3834_ = v_reuseFailAlloc_3835_;
goto v_reusejp_3833_;
}
v_reusejp_3833_:
{
return v___x_3834_;
}
}
else
{
lean_object* v___x_3837_; 
if (v_isShared_3806_ == 0)
{
lean_ctor_set(v___x_3805_, 1, v_buckets_x27_3825_);
lean_ctor_set(v___x_3805_, 0, v_size_x27_3823_);
v___x_3837_ = v___x_3805_;
goto v_reusejp_3836_;
}
else
{
lean_object* v_reuseFailAlloc_3838_; 
v_reuseFailAlloc_3838_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3838_, 0, v_size_x27_3823_);
lean_ctor_set(v_reuseFailAlloc_3838_, 1, v_buckets_x27_3825_);
v___x_3837_ = v_reuseFailAlloc_3838_;
goto v_reusejp_3836_;
}
v_reusejp_3836_:
{
return v___x_3837_;
}
}
}
else
{
lean_object* v___x_3839_; lean_object* v_buckets_x27_3840_; lean_object* v___x_3841_; lean_object* v___x_3842_; lean_object* v___x_3844_; 
lean_inc(v_bkt_3820_);
v___x_3839_ = lean_box(0);
v_buckets_x27_3840_ = lean_array_uset(v_buckets_3803_, v___x_3819_, v___x_3839_);
v___x_3841_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__11___redArg(v_a_3800_, v_b_3801_, v_bkt_3820_);
v___x_3842_ = lean_array_uset(v_buckets_x27_3840_, v___x_3819_, v___x_3841_);
if (v_isShared_3806_ == 0)
{
lean_ctor_set(v___x_3805_, 1, v___x_3842_);
v___x_3844_ = v___x_3805_;
goto v_reusejp_3843_;
}
else
{
lean_object* v_reuseFailAlloc_3845_; 
v_reuseFailAlloc_3845_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3845_, 0, v_size_3802_);
lean_ctor_set(v_reuseFailAlloc_3845_, 1, v___x_3842_);
v___x_3844_ = v_reuseFailAlloc_3845_;
goto v_reusejp_3843_;
}
v_reusejp_3843_:
{
return v___x_3844_;
}
}
}
}
}
static double _init_l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__0(void){
_start:
{
lean_object* v___x_3848_; uint8_t v___x_3849_; lean_object* v___x_3850_; double v___x_3851_; 
v___x_3848_ = lean_unsigned_to_nat(1u);
v___x_3849_ = 1;
v___x_3850_ = lean_unsigned_to_nat(0u);
v___x_3851_ = l_Float_ofScientific(v___x_3850_, v___x_3849_, v___x_3848_);
return v___x_3851_;
}
}
static lean_object* _init_l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___boxed__const__1(void){
_start:
{
double v___x_3852_; lean_object* v___x_3853_; 
v___x_3852_ = lean_float_once(&l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__0, &l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__0_once, _init_l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__0);
v___x_3853_ = lean_box_float(v___x_3852_);
return v___x_3853_;
}
}
static lean_object* _init_l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__1(void){
_start:
{
lean_object* v___x_3854_; lean_object* v___x_3855_; 
v___x_3854_ = lean_unsigned_to_nat(1u);
v___x_3855_ = lean_nat_to_int(v___x_3854_);
return v___x_3855_;
}
}
static lean_object* _init_l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__2(void){
_start:
{
lean_object* v___x_3856_; lean_object* v___x_3857_; 
v___x_3856_ = lean_obj_once(&l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__1, &l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__1_once, _init_l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__1);
v___x_3857_ = lean_int_neg(v___x_3856_);
return v___x_3857_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go(uint8_t v_pp_3860_, lean_object* v_parentStackIdx_x3f_3861_, lean_object* v_ctx_x3f_3862_, lean_object* v_a_3863_, lean_object* v_a_3864_){
_start:
{
switch(lean_obj_tag(v_a_3863_))
{
case 3:
{
lean_object* v_a_3866_; lean_object* v_a_3867_; lean_object* v___x_3868_; 
lean_dec(v_ctx_x3f_3862_);
v_a_3866_ = lean_ctor_get(v_a_3863_, 0);
lean_inc_ref(v_a_3866_);
v_a_3867_ = lean_ctor_get(v_a_3863_, 1);
lean_inc_ref(v_a_3867_);
lean_dec_ref_known(v_a_3863_, 2);
v___x_3868_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3868_, 0, v_a_3866_);
v_ctx_x3f_3862_ = v___x_3868_;
v_a_3863_ = v_a_3867_;
goto _start;
}
case 9:
{
lean_object* v_data_3870_; lean_object* v_msg_3871_; lean_object* v_children_3872_; lean_object* v_cls_3873_; double v_startTime_3874_; double v_stopTime_3875_; lean_object* v_tag_3876_; lean_object* v___x_3877_; double v___x_3878_; uint8_t v___x_3879_; 
v_data_3870_ = lean_ctor_get(v_a_3863_, 0);
lean_inc_ref(v_data_3870_);
v_msg_3871_ = lean_ctor_get(v_a_3863_, 1);
lean_inc_ref(v_msg_3871_);
v_children_3872_ = lean_ctor_get(v_a_3863_, 2);
lean_inc_ref(v_children_3872_);
lean_dec_ref_known(v_a_3863_, 3);
v_cls_3873_ = lean_ctor_get(v_data_3870_, 0);
lean_inc(v_cls_3873_);
v_startTime_3874_ = lean_ctor_get_float(v_data_3870_, sizeof(void*)*3);
v_stopTime_3875_ = lean_ctor_get_float(v_data_3870_, sizeof(void*)*3 + 8);
v_tag_3876_ = lean_ctor_get(v_data_3870_, 2);
lean_inc_ref(v_tag_3876_);
lean_dec_ref(v_data_3870_);
v___x_3877_ = lean_unsigned_to_nat(0u);
v___x_3878_ = lean_float_once(&l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f___closed__0, &l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f___closed__0_once, _init_l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f___closed__0);
v___x_3879_ = lean_float_beq(v_startTime_3874_, v___x_3878_);
if (v___x_3879_ == 0)
{
uint8_t v___x_3880_; lean_object* v_fst_3882_; lean_object* v_toThread_3883_; lean_object* v_stringMap_3884_; lean_object* v_funcMap_3885_; lean_object* v_stackMap_3886_; lean_object* v___y_3979_; lean_object* v_fst_3980_; lean_object* v_toThread_3981_; lean_object* v_stringMap_3982_; lean_object* v_funcMap_3983_; lean_object* v_stackMap_3984_; double v_lastTime_3985_; lean_object* v___y_4029_; lean_object* v___y_4030_; lean_object* v___y_4031_; lean_object* v_fst_4088_; lean_object* v_snd_4089_; lean_object* v_funcName_4094_; lean_object* v___y_4095_; lean_object* v_funcName_4136_; lean_object* v___y_4137_; lean_object* v_funcName_4144_; lean_object* v___x_4145_; uint8_t v___x_4146_; 
v___x_3880_ = 1;
lean_inc(v_cls_3873_);
v_funcName_4144_ = l_Lean_Name_toString(v_cls_3873_, v___x_3880_);
v___x_4145_ = lean_string_utf8_byte_size(v_tag_3876_);
v___x_4146_ = lean_nat_dec_eq(v___x_4145_, v___x_3877_);
if (v___x_4146_ == 0)
{
lean_object* v___x_4147_; lean_object* v___x_4148_; lean_object* v_funcName_4149_; 
v___x_4147_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_4148_ = lean_string_append(v_funcName_4144_, v___x_4147_);
v_funcName_4149_ = lean_string_append(v___x_4148_, v_tag_3876_);
lean_dec_ref(v_tag_3876_);
v_funcName_4136_ = v_funcName_4149_;
v___y_4137_ = v_a_3864_;
goto v___jp_4135_;
}
else
{
lean_dec_ref(v_tag_3876_);
v_funcName_4136_ = v_funcName_4144_;
v___y_4137_ = v_a_3864_;
goto v___jp_4135_;
}
v___jp_3881_:
{
lean_object* v___x_3887_; lean_object* v___x_3888_; size_t v_sz_3889_; size_t v___x_3890_; lean_object* v___x_3891_; 
v___x_3887_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v___x_3887_, 0, v_toThread_3883_);
lean_ctor_set(v___x_3887_, 1, v_stringMap_3884_);
lean_ctor_set(v___x_3887_, 2, v_funcMap_3885_);
lean_ctor_set(v___x_3887_, 3, v_stackMap_3886_);
lean_ctor_set_float(v___x_3887_, sizeof(void*)*4, v_startTime_3874_);
v___x_3888_ = lean_box(0);
v_sz_3889_ = lean_array_size(v_children_3872_);
v___x_3890_ = ((size_t)0ULL);
lean_inc(v_fst_3882_);
v___x_3891_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0(v_fst_3882_, v_pp_3860_, v_ctx_x3f_3862_, v_children_3872_, v_sz_3889_, v___x_3890_, v___x_3888_, v___x_3887_);
lean_dec_ref(v_children_3872_);
if (lean_obj_tag(v___x_3891_) == 0)
{
lean_object* v_a_3892_; lean_object* v___x_3894_; uint8_t v_isShared_3895_; uint8_t v_isSharedCheck_3977_; 
v_a_3892_ = lean_ctor_get(v___x_3891_, 0);
v_isSharedCheck_3977_ = !lean_is_exclusive(v___x_3891_);
if (v_isSharedCheck_3977_ == 0)
{
v___x_3894_ = v___x_3891_;
v_isShared_3895_ = v_isSharedCheck_3977_;
goto v_resetjp_3893_;
}
else
{
lean_inc(v_a_3892_);
lean_dec(v___x_3891_);
v___x_3894_ = lean_box(0);
v_isShared_3895_ = v_isSharedCheck_3977_;
goto v_resetjp_3893_;
}
v_resetjp_3893_:
{
lean_object* v_snd_3896_; lean_object* v___x_3898_; uint8_t v_isShared_3899_; uint8_t v_isSharedCheck_3975_; 
v_snd_3896_ = lean_ctor_get(v_a_3892_, 1);
v_isSharedCheck_3975_ = !lean_is_exclusive(v_a_3892_);
if (v_isSharedCheck_3975_ == 0)
{
lean_object* v_unused_3976_; 
v_unused_3976_ = lean_ctor_get(v_a_3892_, 0);
lean_dec(v_unused_3976_);
v___x_3898_ = v_a_3892_;
v_isShared_3899_ = v_isSharedCheck_3975_;
goto v_resetjp_3897_;
}
else
{
lean_inc(v_snd_3896_);
lean_dec(v_a_3892_);
v___x_3898_ = lean_box(0);
v_isShared_3899_ = v_isSharedCheck_3975_;
goto v_resetjp_3897_;
}
v_resetjp_3897_:
{
lean_object* v_toThread_3900_; lean_object* v_samples_3901_; lean_object* v_stringMap_3902_; lean_object* v_funcMap_3903_; lean_object* v_stackMap_3904_; double v_lastTime_3905_; lean_object* v___x_3907_; uint8_t v_isShared_3908_; uint8_t v_isSharedCheck_3973_; 
v_toThread_3900_ = lean_ctor_get(v_snd_3896_, 0);
lean_inc_ref(v_toThread_3900_);
v_samples_3901_ = lean_ctor_get(v_toThread_3900_, 2);
lean_inc_ref(v_samples_3901_);
v_stringMap_3902_ = lean_ctor_get(v_snd_3896_, 1);
v_funcMap_3903_ = lean_ctor_get(v_snd_3896_, 2);
v_stackMap_3904_ = lean_ctor_get(v_snd_3896_, 3);
v_lastTime_3905_ = lean_ctor_get_float(v_snd_3896_, sizeof(void*)*4);
v_isSharedCheck_3973_ = !lean_is_exclusive(v_snd_3896_);
if (v_isSharedCheck_3973_ == 0)
{
lean_object* v_unused_3974_; 
v_unused_3974_ = lean_ctor_get(v_snd_3896_, 0);
lean_dec(v_unused_3974_);
v___x_3907_ = v_snd_3896_;
v_isShared_3908_ = v_isSharedCheck_3973_;
goto v_resetjp_3906_;
}
else
{
lean_inc(v_stackMap_3904_);
lean_inc(v_funcMap_3903_);
lean_inc(v_stringMap_3902_);
lean_dec(v_snd_3896_);
v___x_3907_ = lean_box(0);
v_isShared_3908_ = v_isSharedCheck_3973_;
goto v_resetjp_3906_;
}
v_resetjp_3906_:
{
lean_object* v_name_3909_; lean_object* v_processType_3910_; uint8_t v_isMainThread_3911_; lean_object* v_markers_3912_; lean_object* v_stackTable_3913_; lean_object* v_frameTable_3914_; lean_object* v_resourceTable_3915_; lean_object* v_nativeSymbols_3916_; lean_object* v_stringArray_3917_; lean_object* v_funcTable_3918_; lean_object* v___x_3920_; uint8_t v_isShared_3921_; uint8_t v_isSharedCheck_3971_; 
v_name_3909_ = lean_ctor_get(v_toThread_3900_, 0);
v_processType_3910_ = lean_ctor_get(v_toThread_3900_, 1);
v_isMainThread_3911_ = lean_ctor_get_uint8(v_toThread_3900_, sizeof(void*)*10);
v_markers_3912_ = lean_ctor_get(v_toThread_3900_, 3);
v_stackTable_3913_ = lean_ctor_get(v_toThread_3900_, 4);
v_frameTable_3914_ = lean_ctor_get(v_toThread_3900_, 5);
v_resourceTable_3915_ = lean_ctor_get(v_toThread_3900_, 6);
v_nativeSymbols_3916_ = lean_ctor_get(v_toThread_3900_, 7);
v_stringArray_3917_ = lean_ctor_get(v_toThread_3900_, 8);
v_funcTable_3918_ = lean_ctor_get(v_toThread_3900_, 9);
v_isSharedCheck_3971_ = !lean_is_exclusive(v_toThread_3900_);
if (v_isSharedCheck_3971_ == 0)
{
lean_object* v_unused_3972_; 
v_unused_3972_ = lean_ctor_get(v_toThread_3900_, 2);
lean_dec(v_unused_3972_);
v___x_3920_ = v_toThread_3900_;
v_isShared_3921_ = v_isSharedCheck_3971_;
goto v_resetjp_3919_;
}
else
{
lean_inc(v_funcTable_3918_);
lean_inc(v_stringArray_3917_);
lean_inc(v_nativeSymbols_3916_);
lean_inc(v_resourceTable_3915_);
lean_inc(v_frameTable_3914_);
lean_inc(v_stackTable_3913_);
lean_inc(v_markers_3912_);
lean_inc(v_processType_3910_);
lean_inc(v_name_3909_);
lean_dec(v_toThread_3900_);
v___x_3920_ = lean_box(0);
v_isShared_3921_ = v_isSharedCheck_3971_;
goto v_resetjp_3919_;
}
v_resetjp_3919_:
{
lean_object* v_stack_3922_; lean_object* v_time_3923_; lean_object* v_weight_3924_; lean_object* v_threadCPUDelta_3925_; lean_object* v_length_3926_; lean_object* v___x_3928_; uint8_t v_isShared_3929_; uint8_t v_isSharedCheck_3969_; 
v_stack_3922_ = lean_ctor_get(v_samples_3901_, 0);
v_time_3923_ = lean_ctor_get(v_samples_3901_, 1);
v_weight_3924_ = lean_ctor_get(v_samples_3901_, 2);
v_threadCPUDelta_3925_ = lean_ctor_get(v_samples_3901_, 4);
v_length_3926_ = lean_ctor_get(v_samples_3901_, 5);
v_isSharedCheck_3969_ = !lean_is_exclusive(v_samples_3901_);
if (v_isSharedCheck_3969_ == 0)
{
lean_object* v_unused_3970_; 
v_unused_3970_ = lean_ctor_get(v_samples_3901_, 3);
lean_dec(v_unused_3970_);
v___x_3928_ = v_samples_3901_;
v_isShared_3929_ = v_isSharedCheck_3969_;
goto v_resetjp_3927_;
}
else
{
lean_inc(v_length_3926_);
lean_inc(v_threadCPUDelta_3925_);
lean_inc(v_weight_3924_);
lean_inc(v_time_3923_);
lean_inc(v_stack_3922_);
lean_dec(v_samples_3901_);
v___x_3928_ = lean_box(0);
v_isShared_3929_ = v_isSharedCheck_3969_;
goto v_resetjp_3927_;
}
v_resetjp_3927_:
{
lean_object* v___x_3930_; lean_object* v___x_3931_; double v___x_3932_; double v___x_3933_; lean_object* v___x_3934_; lean_object* v___x_3935_; double v___x_3936_; lean_object* v___x_3937_; lean_object* v___x_3938_; lean_object* v___x_3939_; lean_object* v___x_3940_; double v___x_3941_; double v___x_3942_; lean_object* v___x_3943_; lean_object* v___x_3944_; lean_object* v___x_3945_; lean_object* v___x_3946_; lean_object* v___x_3947_; double v___x_3948_; double v___x_3949_; lean_object* v___x_3950_; lean_object* v___x_3951_; lean_object* v___x_3952_; lean_object* v___x_3953_; lean_object* v___x_3955_; 
lean_inc(v_fst_3882_);
v___x_3930_ = lean_array_push(v_stack_3922_, v_fst_3882_);
v___x_3931_ = lean_array_push(v___x_3930_, v_fst_3882_);
v___x_3932_ = lean_float_once(&l_Lean_Firefox_instCoeFloatMilliseconds___lam__0___closed__0, &l_Lean_Firefox_instCoeFloatMilliseconds___lam__0___closed__0_once, _init_l_Lean_Firefox_instCoeFloatMilliseconds___lam__0___closed__0);
v___x_3933_ = lean_float_mul(v_lastTime_3905_, v___x_3932_);
v___x_3934_ = lean_box_float(v___x_3933_);
v___x_3935_ = lean_array_push(v_time_3923_, v___x_3934_);
v___x_3936_ = lean_float_mul(v_stopTime_3875_, v___x_3932_);
v___x_3937_ = lean_box_float(v___x_3936_);
v___x_3938_ = lean_array_push(v___x_3935_, v___x_3937_);
v___x_3939_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___boxed__const__1;
v___x_3940_ = lean_array_push(v_weight_3924_, v___x_3939_);
v___x_3941_ = lean_float_sub(v_stopTime_3875_, v_lastTime_3905_);
v___x_3942_ = lean_float_mul(v___x_3941_, v___x_3932_);
v___x_3943_ = lean_box_float(v___x_3942_);
v___x_3944_ = lean_array_push(v___x_3940_, v___x_3943_);
v___x_3945_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___closed__0));
v___x_3946_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___boxed__const__1;
v___x_3947_ = lean_array_push(v_threadCPUDelta_3925_, v___x_3946_);
v___x_3948_ = lean_float_once(&l_Lean_Firefox_instCoeFloatMicroseconds___lam__0___closed__0, &l_Lean_Firefox_instCoeFloatMicroseconds___lam__0___closed__0_once, _init_l_Lean_Firefox_instCoeFloatMicroseconds___lam__0___closed__0);
v___x_3949_ = lean_float_mul(v___x_3941_, v___x_3948_);
v___x_3950_ = lean_box_float(v___x_3949_);
v___x_3951_ = lean_array_push(v___x_3947_, v___x_3950_);
v___x_3952_ = lean_unsigned_to_nat(2u);
v___x_3953_ = lean_nat_add(v_length_3926_, v___x_3952_);
lean_dec(v_length_3926_);
if (v_isShared_3929_ == 0)
{
lean_ctor_set(v___x_3928_, 5, v___x_3953_);
lean_ctor_set(v___x_3928_, 4, v___x_3951_);
lean_ctor_set(v___x_3928_, 3, v___x_3945_);
lean_ctor_set(v___x_3928_, 2, v___x_3944_);
lean_ctor_set(v___x_3928_, 1, v___x_3938_);
lean_ctor_set(v___x_3928_, 0, v___x_3931_);
v___x_3955_ = v___x_3928_;
goto v_reusejp_3954_;
}
else
{
lean_object* v_reuseFailAlloc_3968_; 
v_reuseFailAlloc_3968_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3968_, 0, v___x_3931_);
lean_ctor_set(v_reuseFailAlloc_3968_, 1, v___x_3938_);
lean_ctor_set(v_reuseFailAlloc_3968_, 2, v___x_3944_);
lean_ctor_set(v_reuseFailAlloc_3968_, 3, v___x_3945_);
lean_ctor_set(v_reuseFailAlloc_3968_, 4, v___x_3951_);
lean_ctor_set(v_reuseFailAlloc_3968_, 5, v___x_3953_);
v___x_3955_ = v_reuseFailAlloc_3968_;
goto v_reusejp_3954_;
}
v_reusejp_3954_:
{
lean_object* v___x_3957_; 
if (v_isShared_3921_ == 0)
{
lean_ctor_set(v___x_3920_, 2, v___x_3955_);
v___x_3957_ = v___x_3920_;
goto v_reusejp_3956_;
}
else
{
lean_object* v_reuseFailAlloc_3967_; 
v_reuseFailAlloc_3967_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_3967_, 0, v_name_3909_);
lean_ctor_set(v_reuseFailAlloc_3967_, 1, v_processType_3910_);
lean_ctor_set(v_reuseFailAlloc_3967_, 2, v___x_3955_);
lean_ctor_set(v_reuseFailAlloc_3967_, 3, v_markers_3912_);
lean_ctor_set(v_reuseFailAlloc_3967_, 4, v_stackTable_3913_);
lean_ctor_set(v_reuseFailAlloc_3967_, 5, v_frameTable_3914_);
lean_ctor_set(v_reuseFailAlloc_3967_, 6, v_resourceTable_3915_);
lean_ctor_set(v_reuseFailAlloc_3967_, 7, v_nativeSymbols_3916_);
lean_ctor_set(v_reuseFailAlloc_3967_, 8, v_stringArray_3917_);
lean_ctor_set(v_reuseFailAlloc_3967_, 9, v_funcTable_3918_);
lean_ctor_set_uint8(v_reuseFailAlloc_3967_, sizeof(void*)*10, v_isMainThread_3911_);
v___x_3957_ = v_reuseFailAlloc_3967_;
goto v_reusejp_3956_;
}
v_reusejp_3956_:
{
lean_object* v___x_3959_; 
if (v_isShared_3908_ == 0)
{
lean_ctor_set(v___x_3907_, 0, v___x_3957_);
v___x_3959_ = v___x_3907_;
goto v_reusejp_3958_;
}
else
{
lean_object* v_reuseFailAlloc_3966_; 
v_reuseFailAlloc_3966_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v_reuseFailAlloc_3966_, 0, v___x_3957_);
lean_ctor_set(v_reuseFailAlloc_3966_, 1, v_stringMap_3902_);
lean_ctor_set(v_reuseFailAlloc_3966_, 2, v_funcMap_3903_);
lean_ctor_set(v_reuseFailAlloc_3966_, 3, v_stackMap_3904_);
v___x_3959_ = v_reuseFailAlloc_3966_;
goto v_reusejp_3958_;
}
v_reusejp_3958_:
{
lean_object* v___x_3961_; 
lean_ctor_set_float(v___x_3959_, sizeof(void*)*4, v_stopTime_3875_);
if (v_isShared_3899_ == 0)
{
lean_ctor_set(v___x_3898_, 1, v___x_3959_);
lean_ctor_set(v___x_3898_, 0, v___x_3888_);
v___x_3961_ = v___x_3898_;
goto v_reusejp_3960_;
}
else
{
lean_object* v_reuseFailAlloc_3965_; 
v_reuseFailAlloc_3965_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3965_, 0, v___x_3888_);
lean_ctor_set(v_reuseFailAlloc_3965_, 1, v___x_3959_);
v___x_3961_ = v_reuseFailAlloc_3965_;
goto v_reusejp_3960_;
}
v_reusejp_3960_:
{
lean_object* v___x_3963_; 
if (v_isShared_3895_ == 0)
{
lean_ctor_set(v___x_3894_, 0, v___x_3961_);
v___x_3963_ = v___x_3894_;
goto v_reusejp_3962_;
}
else
{
lean_object* v_reuseFailAlloc_3964_; 
v_reuseFailAlloc_3964_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3964_, 0, v___x_3961_);
v___x_3963_ = v_reuseFailAlloc_3964_;
goto v_reusejp_3962_;
}
v_reusejp_3962_:
{
return v___x_3963_;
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
lean_dec(v_fst_3882_);
return v___x_3891_;
}
}
v___jp_3978_:
{
lean_object* v___x_3986_; lean_object* v___x_3987_; 
lean_inc(v_parentStackIdx_x3f_3861_);
lean_inc(v_fst_3980_);
v___x_3986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3986_, 0, v_fst_3980_);
lean_ctor_set(v___x_3986_, 1, v_parentStackIdx_x3f_3861_);
v___x_3987_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1___redArg(v_stackMap_3984_, v___x_3986_);
if (lean_obj_tag(v___x_3987_) == 0)
{
lean_object* v_stackTable_3988_; lean_object* v_size_3989_; lean_object* v_name_3990_; lean_object* v_processType_3991_; uint8_t v_isMainThread_3992_; lean_object* v_samples_3993_; lean_object* v_markers_3994_; lean_object* v_frameTable_3995_; lean_object* v_resourceTable_3996_; lean_object* v_nativeSymbols_3997_; lean_object* v_stringArray_3998_; lean_object* v_funcTable_3999_; lean_object* v___x_4001_; uint8_t v_isShared_4002_; uint8_t v_isSharedCheck_4025_; 
v_stackTable_3988_ = lean_ctor_get(v_toThread_3981_, 4);
lean_inc_ref(v_stackTable_3988_);
v_size_3989_ = lean_ctor_get(v_stackMap_3984_, 0);
lean_inc(v_size_3989_);
v_name_3990_ = lean_ctor_get(v_toThread_3981_, 0);
v_processType_3991_ = lean_ctor_get(v_toThread_3981_, 1);
v_isMainThread_3992_ = lean_ctor_get_uint8(v_toThread_3981_, sizeof(void*)*10);
v_samples_3993_ = lean_ctor_get(v_toThread_3981_, 2);
v_markers_3994_ = lean_ctor_get(v_toThread_3981_, 3);
v_frameTable_3995_ = lean_ctor_get(v_toThread_3981_, 5);
v_resourceTable_3996_ = lean_ctor_get(v_toThread_3981_, 6);
v_nativeSymbols_3997_ = lean_ctor_get(v_toThread_3981_, 7);
v_stringArray_3998_ = lean_ctor_get(v_toThread_3981_, 8);
v_funcTable_3999_ = lean_ctor_get(v_toThread_3981_, 9);
v_isSharedCheck_4025_ = !lean_is_exclusive(v_toThread_3981_);
if (v_isSharedCheck_4025_ == 0)
{
lean_object* v_unused_4026_; 
v_unused_4026_ = lean_ctor_get(v_toThread_3981_, 4);
lean_dec(v_unused_4026_);
v___x_4001_ = v_toThread_3981_;
v_isShared_4002_ = v_isSharedCheck_4025_;
goto v_resetjp_4000_;
}
else
{
lean_inc(v_funcTable_3999_);
lean_inc(v_stringArray_3998_);
lean_inc(v_nativeSymbols_3997_);
lean_inc(v_resourceTable_3996_);
lean_inc(v_frameTable_3995_);
lean_inc(v_markers_3994_);
lean_inc(v_samples_3993_);
lean_inc(v_processType_3991_);
lean_inc(v_name_3990_);
lean_dec(v_toThread_3981_);
v___x_4001_ = lean_box(0);
v_isShared_4002_ = v_isSharedCheck_4025_;
goto v_resetjp_4000_;
}
v_resetjp_4000_:
{
lean_object* v_frame_4003_; lean_object* v_category_4004_; lean_object* v_subcategory_4005_; lean_object* v_prefix_4006_; lean_object* v_length_4007_; lean_object* v___x_4009_; uint8_t v_isShared_4010_; uint8_t v_isSharedCheck_4024_; 
v_frame_4003_ = lean_ctor_get(v_stackTable_3988_, 0);
v_category_4004_ = lean_ctor_get(v_stackTable_3988_, 1);
v_subcategory_4005_ = lean_ctor_get(v_stackTable_3988_, 2);
v_prefix_4006_ = lean_ctor_get(v_stackTable_3988_, 3);
v_length_4007_ = lean_ctor_get(v_stackTable_3988_, 4);
v_isSharedCheck_4024_ = !lean_is_exclusive(v_stackTable_3988_);
if (v_isSharedCheck_4024_ == 0)
{
v___x_4009_ = v_stackTable_3988_;
v_isShared_4010_ = v_isSharedCheck_4024_;
goto v_resetjp_4008_;
}
else
{
lean_inc(v_length_4007_);
lean_inc(v_prefix_4006_);
lean_inc(v_subcategory_4005_);
lean_inc(v_category_4004_);
lean_inc(v_frame_4003_);
lean_dec(v_stackTable_3988_);
v___x_4009_ = lean_box(0);
v_isShared_4010_ = v_isSharedCheck_4024_;
goto v_resetjp_4008_;
}
v_resetjp_4008_:
{
lean_object* v___x_4011_; lean_object* v___x_4012_; lean_object* v___x_4013_; lean_object* v___x_4014_; lean_object* v___x_4015_; lean_object* v___x_4016_; lean_object* v___x_4018_; 
v___x_4011_ = lean_array_push(v_frame_4003_, v_fst_3980_);
v___x_4012_ = lean_array_push(v_category_4004_, v___y_3979_);
v___x_4013_ = lean_array_push(v_subcategory_4005_, v___x_3877_);
v___x_4014_ = lean_array_push(v_prefix_4006_, v_parentStackIdx_x3f_3861_);
v___x_4015_ = lean_unsigned_to_nat(1u);
v___x_4016_ = lean_nat_add(v_length_4007_, v___x_4015_);
lean_dec(v_length_4007_);
if (v_isShared_4010_ == 0)
{
lean_ctor_set(v___x_4009_, 4, v___x_4016_);
lean_ctor_set(v___x_4009_, 3, v___x_4014_);
lean_ctor_set(v___x_4009_, 2, v___x_4013_);
lean_ctor_set(v___x_4009_, 1, v___x_4012_);
lean_ctor_set(v___x_4009_, 0, v___x_4011_);
v___x_4018_ = v___x_4009_;
goto v_reusejp_4017_;
}
else
{
lean_object* v_reuseFailAlloc_4023_; 
v_reuseFailAlloc_4023_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4023_, 0, v___x_4011_);
lean_ctor_set(v_reuseFailAlloc_4023_, 1, v___x_4012_);
lean_ctor_set(v_reuseFailAlloc_4023_, 2, v___x_4013_);
lean_ctor_set(v_reuseFailAlloc_4023_, 3, v___x_4014_);
lean_ctor_set(v_reuseFailAlloc_4023_, 4, v___x_4016_);
v___x_4018_ = v_reuseFailAlloc_4023_;
goto v_reusejp_4017_;
}
v_reusejp_4017_:
{
lean_object* v___x_4020_; 
if (v_isShared_4002_ == 0)
{
lean_ctor_set(v___x_4001_, 4, v___x_4018_);
v___x_4020_ = v___x_4001_;
goto v_reusejp_4019_;
}
else
{
lean_object* v_reuseFailAlloc_4022_; 
v_reuseFailAlloc_4022_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_4022_, 0, v_name_3990_);
lean_ctor_set(v_reuseFailAlloc_4022_, 1, v_processType_3991_);
lean_ctor_set(v_reuseFailAlloc_4022_, 2, v_samples_3993_);
lean_ctor_set(v_reuseFailAlloc_4022_, 3, v_markers_3994_);
lean_ctor_set(v_reuseFailAlloc_4022_, 4, v___x_4018_);
lean_ctor_set(v_reuseFailAlloc_4022_, 5, v_frameTable_3995_);
lean_ctor_set(v_reuseFailAlloc_4022_, 6, v_resourceTable_3996_);
lean_ctor_set(v_reuseFailAlloc_4022_, 7, v_nativeSymbols_3997_);
lean_ctor_set(v_reuseFailAlloc_4022_, 8, v_stringArray_3998_);
lean_ctor_set(v_reuseFailAlloc_4022_, 9, v_funcTable_3999_);
lean_ctor_set_uint8(v_reuseFailAlloc_4022_, sizeof(void*)*10, v_isMainThread_3992_);
v___x_4020_ = v_reuseFailAlloc_4022_;
goto v_reusejp_4019_;
}
v_reusejp_4019_:
{
lean_object* v___x_4021_; 
lean_inc(v_size_3989_);
v___x_4021_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2___redArg(v_stackMap_3984_, v___x_3986_, v_size_3989_);
v_fst_3882_ = v_size_3989_;
v_toThread_3883_ = v___x_4020_;
v_stringMap_3884_ = v_stringMap_3982_;
v_funcMap_3885_ = v_funcMap_3983_;
v_stackMap_3886_ = v___x_4021_;
goto v___jp_3881_;
}
}
}
}
}
else
{
lean_object* v_val_4027_; 
lean_dec_ref_known(v___x_3986_, 2);
lean_dec(v_fst_3980_);
lean_dec(v___y_3979_);
lean_dec(v_parentStackIdx_x3f_3861_);
v_val_4027_ = lean_ctor_get(v___x_3987_, 0);
lean_inc(v_val_4027_);
lean_dec_ref_known(v___x_3987_, 1);
v_fst_3882_ = v_val_4027_;
v_toThread_3883_ = v_toThread_3981_;
v_stringMap_3884_ = v_stringMap_3982_;
v_funcMap_3885_ = v_funcMap_3983_;
v_stackMap_3886_ = v_stackMap_3984_;
goto v___jp_3881_;
}
}
v___jp_4028_:
{
lean_object* v_toThread_4032_; lean_object* v_stringMap_4033_; lean_object* v_funcMap_4034_; lean_object* v_stackMap_4035_; double v_lastTime_4036_; lean_object* v___x_4037_; 
v_toThread_4032_ = lean_ctor_get(v___y_4030_, 0);
lean_inc_ref(v_toThread_4032_);
v_stringMap_4033_ = lean_ctor_get(v___y_4030_, 1);
lean_inc_ref(v_stringMap_4033_);
v_funcMap_4034_ = lean_ctor_get(v___y_4030_, 2);
lean_inc_ref(v_funcMap_4034_);
v_stackMap_4035_ = lean_ctor_get(v___y_4030_, 3);
lean_inc_ref(v_stackMap_4035_);
v_lastTime_4036_ = lean_ctor_get_float(v___y_4030_, sizeof(void*)*4);
lean_dec_ref(v___y_4030_);
v___x_4037_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3___redArg(v_funcMap_4034_, v___y_4029_);
if (lean_obj_tag(v___x_4037_) == 0)
{
lean_object* v_size_4038_; lean_object* v_name_4039_; lean_object* v_processType_4040_; uint8_t v_isMainThread_4041_; lean_object* v_samples_4042_; lean_object* v_markers_4043_; lean_object* v_stackTable_4044_; lean_object* v_frameTable_4045_; lean_object* v_resourceTable_4046_; lean_object* v_nativeSymbols_4047_; lean_object* v_stringArray_4048_; lean_object* v_funcTable_4049_; lean_object* v___x_4051_; uint8_t v_isShared_4052_; uint8_t v_isSharedCheck_4085_; 
v_size_4038_ = lean_ctor_get(v_funcMap_4034_, 0);
lean_inc(v_size_4038_);
v_name_4039_ = lean_ctor_get(v_toThread_4032_, 0);
v_processType_4040_ = lean_ctor_get(v_toThread_4032_, 1);
v_isMainThread_4041_ = lean_ctor_get_uint8(v_toThread_4032_, sizeof(void*)*10);
v_samples_4042_ = lean_ctor_get(v_toThread_4032_, 2);
v_markers_4043_ = lean_ctor_get(v_toThread_4032_, 3);
v_stackTable_4044_ = lean_ctor_get(v_toThread_4032_, 4);
v_frameTable_4045_ = lean_ctor_get(v_toThread_4032_, 5);
v_resourceTable_4046_ = lean_ctor_get(v_toThread_4032_, 6);
v_nativeSymbols_4047_ = lean_ctor_get(v_toThread_4032_, 7);
v_stringArray_4048_ = lean_ctor_get(v_toThread_4032_, 8);
v_funcTable_4049_ = lean_ctor_get(v_toThread_4032_, 9);
v_isSharedCheck_4085_ = !lean_is_exclusive(v_toThread_4032_);
if (v_isSharedCheck_4085_ == 0)
{
v___x_4051_ = v_toThread_4032_;
v_isShared_4052_ = v_isSharedCheck_4085_;
goto v_resetjp_4050_;
}
else
{
lean_inc(v_funcTable_4049_);
lean_inc(v_stringArray_4048_);
lean_inc(v_nativeSymbols_4047_);
lean_inc(v_resourceTable_4046_);
lean_inc(v_frameTable_4045_);
lean_inc(v_stackTable_4044_);
lean_inc(v_markers_4043_);
lean_inc(v_samples_4042_);
lean_inc(v_processType_4040_);
lean_inc(v_name_4039_);
lean_dec(v_toThread_4032_);
v___x_4051_ = lean_box(0);
v_isShared_4052_ = v_isSharedCheck_4085_;
goto v_resetjp_4050_;
}
v_resetjp_4050_:
{
lean_object* v___x_4053_; lean_object* v___x_4054_; lean_object* v___x_4055_; lean_object* v___x_4056_; lean_object* v___x_4057_; lean_object* v_name_4058_; lean_object* v_resource_4059_; lean_object* v_fileName_4060_; lean_object* v_lineNumber_4061_; lean_object* v_columnNumber_4062_; lean_object* v_length_4063_; lean_object* v___x_4065_; uint8_t v_isShared_4066_; uint8_t v_isSharedCheck_4082_; 
v___x_4053_ = lean_unsigned_to_nat(1u);
v___x_4054_ = lean_obj_once(&l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__2, &l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__2_once, _init_l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__2);
lean_inc(v___y_4031_);
v___x_4055_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4055_, 0, v___y_4031_);
v___x_4056_ = lean_box(0);
lean_inc(v_size_4038_);
v___x_4057_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_4057_, 0, v___x_4054_);
lean_ctor_set(v___x_4057_, 1, v___x_3877_);
lean_ctor_set(v___x_4057_, 2, v___x_4055_);
lean_ctor_set(v___x_4057_, 3, v___x_4037_);
lean_ctor_set(v___x_4057_, 4, v_size_4038_);
lean_ctor_set(v___x_4057_, 5, v___x_4056_);
lean_ctor_set(v___x_4057_, 6, v___x_4056_);
lean_ctor_set(v___x_4057_, 7, v___x_4056_);
lean_ctor_set(v___x_4057_, 8, v___x_4037_);
lean_ctor_set(v___x_4057_, 9, v___x_4037_);
v_name_4058_ = lean_ctor_get(v_funcTable_4049_, 0);
v_resource_4059_ = lean_ctor_get(v_funcTable_4049_, 3);
v_fileName_4060_ = lean_ctor_get(v_funcTable_4049_, 4);
v_lineNumber_4061_ = lean_ctor_get(v_funcTable_4049_, 5);
v_columnNumber_4062_ = lean_ctor_get(v_funcTable_4049_, 6);
v_length_4063_ = lean_ctor_get(v_funcTable_4049_, 7);
v_isSharedCheck_4082_ = !lean_is_exclusive(v_funcTable_4049_);
if (v_isSharedCheck_4082_ == 0)
{
lean_object* v_unused_4083_; lean_object* v_unused_4084_; 
v_unused_4083_ = lean_ctor_get(v_funcTable_4049_, 2);
lean_dec(v_unused_4083_);
v_unused_4084_ = lean_ctor_get(v_funcTable_4049_, 1);
lean_dec(v_unused_4084_);
v___x_4065_ = v_funcTable_4049_;
v_isShared_4066_ = v_isSharedCheck_4082_;
goto v_resetjp_4064_;
}
else
{
lean_inc(v_length_4063_);
lean_inc(v_columnNumber_4062_);
lean_inc(v_lineNumber_4061_);
lean_inc(v_fileName_4060_);
lean_inc(v_resource_4059_);
lean_inc(v_name_4058_);
lean_dec(v_funcTable_4049_);
v___x_4065_ = lean_box(0);
v_isShared_4066_ = v_isSharedCheck_4082_;
goto v_resetjp_4064_;
}
v_resetjp_4064_:
{
lean_object* v___x_4067_; lean_object* v___x_4068_; lean_object* v___x_4069_; lean_object* v___x_4070_; lean_object* v___x_4071_; lean_object* v___x_4072_; lean_object* v___x_4073_; lean_object* v___x_4074_; lean_object* v___x_4076_; 
v___x_4067_ = l_Lean_Firefox_FrameTable_push(v_frameTable_4045_, v___x_4057_);
lean_inc(v___y_4029_);
v___x_4068_ = lean_array_push(v_name_4058_, v___y_4029_);
v___x_4069_ = ((lean_object*)(l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__3));
v___x_4070_ = lean_array_push(v_resource_4059_, v___x_4054_);
v___x_4071_ = lean_array_push(v_fileName_4060_, v___x_4037_);
v___x_4072_ = lean_array_push(v_lineNumber_4061_, v___x_4037_);
v___x_4073_ = lean_array_push(v_columnNumber_4062_, v___x_4037_);
v___x_4074_ = lean_nat_add(v_length_4063_, v___x_4053_);
lean_dec(v_length_4063_);
if (v_isShared_4066_ == 0)
{
lean_ctor_set(v___x_4065_, 7, v___x_4074_);
lean_ctor_set(v___x_4065_, 6, v___x_4073_);
lean_ctor_set(v___x_4065_, 5, v___x_4072_);
lean_ctor_set(v___x_4065_, 4, v___x_4071_);
lean_ctor_set(v___x_4065_, 3, v___x_4070_);
lean_ctor_set(v___x_4065_, 2, v___x_4069_);
lean_ctor_set(v___x_4065_, 1, v___x_4069_);
lean_ctor_set(v___x_4065_, 0, v___x_4068_);
v___x_4076_ = v___x_4065_;
goto v_reusejp_4075_;
}
else
{
lean_object* v_reuseFailAlloc_4081_; 
v_reuseFailAlloc_4081_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_4081_, 0, v___x_4068_);
lean_ctor_set(v_reuseFailAlloc_4081_, 1, v___x_4069_);
lean_ctor_set(v_reuseFailAlloc_4081_, 2, v___x_4069_);
lean_ctor_set(v_reuseFailAlloc_4081_, 3, v___x_4070_);
lean_ctor_set(v_reuseFailAlloc_4081_, 4, v___x_4071_);
lean_ctor_set(v_reuseFailAlloc_4081_, 5, v___x_4072_);
lean_ctor_set(v_reuseFailAlloc_4081_, 6, v___x_4073_);
lean_ctor_set(v_reuseFailAlloc_4081_, 7, v___x_4074_);
v___x_4076_ = v_reuseFailAlloc_4081_;
goto v_reusejp_4075_;
}
v_reusejp_4075_:
{
lean_object* v___x_4078_; 
if (v_isShared_4052_ == 0)
{
lean_ctor_set(v___x_4051_, 9, v___x_4076_);
lean_ctor_set(v___x_4051_, 5, v___x_4067_);
v___x_4078_ = v___x_4051_;
goto v_reusejp_4077_;
}
else
{
lean_object* v_reuseFailAlloc_4080_; 
v_reuseFailAlloc_4080_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_4080_, 0, v_name_4039_);
lean_ctor_set(v_reuseFailAlloc_4080_, 1, v_processType_4040_);
lean_ctor_set(v_reuseFailAlloc_4080_, 2, v_samples_4042_);
lean_ctor_set(v_reuseFailAlloc_4080_, 3, v_markers_4043_);
lean_ctor_set(v_reuseFailAlloc_4080_, 4, v_stackTable_4044_);
lean_ctor_set(v_reuseFailAlloc_4080_, 5, v___x_4067_);
lean_ctor_set(v_reuseFailAlloc_4080_, 6, v_resourceTable_4046_);
lean_ctor_set(v_reuseFailAlloc_4080_, 7, v_nativeSymbols_4047_);
lean_ctor_set(v_reuseFailAlloc_4080_, 8, v_stringArray_4048_);
lean_ctor_set(v_reuseFailAlloc_4080_, 9, v___x_4076_);
lean_ctor_set_uint8(v_reuseFailAlloc_4080_, sizeof(void*)*10, v_isMainThread_4041_);
v___x_4078_ = v_reuseFailAlloc_4080_;
goto v_reusejp_4077_;
}
v_reusejp_4077_:
{
lean_object* v___x_4079_; 
lean_inc(v_size_4038_);
v___x_4079_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4___redArg(v_funcMap_4034_, v___y_4029_, v_size_4038_);
v___y_3979_ = v___y_4031_;
v_fst_3980_ = v_size_4038_;
v_toThread_3981_ = v___x_4078_;
v_stringMap_3982_ = v_stringMap_4033_;
v_funcMap_3983_ = v___x_4079_;
v_stackMap_3984_ = v_stackMap_4035_;
v_lastTime_3985_ = v_lastTime_4036_;
goto v___jp_3978_;
}
}
}
}
}
else
{
lean_object* v_val_4086_; 
lean_dec(v___y_4029_);
v_val_4086_ = lean_ctor_get(v___x_4037_, 0);
lean_inc(v_val_4086_);
lean_dec_ref_known(v___x_4037_, 1);
v___y_3979_ = v___y_4031_;
v_fst_3980_ = v_val_4086_;
v_toThread_3981_ = v_toThread_4032_;
v_stringMap_3982_ = v_stringMap_4033_;
v_funcMap_3983_ = v_funcMap_4034_;
v_stackMap_3984_ = v_stackMap_4035_;
v_lastTime_3985_ = v_lastTime_4036_;
goto v___jp_3978_;
}
}
v___jp_4087_:
{
lean_object* v___x_4090_; lean_object* v___x_4091_; 
v___x_4090_ = ((lean_object*)(l_Lean_Firefox_categories));
v___x_4091_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__5(v_cls_3873_, v___x_4090_, v___x_3877_);
lean_dec(v_cls_3873_);
if (lean_obj_tag(v___x_4091_) == 0)
{
v___y_4029_ = v_fst_4088_;
v___y_4030_ = v_snd_4089_;
v___y_4031_ = v___x_3877_;
goto v___jp_4028_;
}
else
{
lean_object* v_val_4092_; 
v_val_4092_ = lean_ctor_get(v___x_4091_, 0);
lean_inc(v_val_4092_);
lean_dec_ref_known(v___x_4091_, 1);
v___y_4029_ = v_fst_4088_;
v___y_4030_ = v_snd_4089_;
v___y_4031_ = v_val_4092_;
goto v___jp_4028_;
}
}
v___jp_4093_:
{
lean_object* v_toThread_4096_; lean_object* v_stringMap_4097_; lean_object* v_funcMap_4098_; lean_object* v_stackMap_4099_; double v_lastTime_4100_; lean_object* v___x_4101_; 
v_toThread_4096_ = lean_ctor_get(v___y_4095_, 0);
lean_inc_ref(v_toThread_4096_);
v_stringMap_4097_ = lean_ctor_get(v___y_4095_, 1);
v_funcMap_4098_ = lean_ctor_get(v___y_4095_, 2);
v_stackMap_4099_ = lean_ctor_get(v___y_4095_, 3);
v_lastTime_4100_ = lean_ctor_get_float(v___y_4095_, sizeof(void*)*4);
v___x_4101_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6___redArg(v_stringMap_4097_, v_funcName_4094_);
if (lean_obj_tag(v___x_4101_) == 0)
{
lean_object* v___x_4103_; uint8_t v_isShared_4104_; uint8_t v_isSharedCheck_4129_; 
lean_inc_ref(v_stackMap_4099_);
lean_inc_ref(v_funcMap_4098_);
lean_inc_ref(v_stringMap_4097_);
v_isSharedCheck_4129_ = !lean_is_exclusive(v___y_4095_);
if (v_isSharedCheck_4129_ == 0)
{
lean_object* v_unused_4130_; lean_object* v_unused_4131_; lean_object* v_unused_4132_; lean_object* v_unused_4133_; 
v_unused_4130_ = lean_ctor_get(v___y_4095_, 3);
lean_dec(v_unused_4130_);
v_unused_4131_ = lean_ctor_get(v___y_4095_, 2);
lean_dec(v_unused_4131_);
v_unused_4132_ = lean_ctor_get(v___y_4095_, 1);
lean_dec(v_unused_4132_);
v_unused_4133_ = lean_ctor_get(v___y_4095_, 0);
lean_dec(v_unused_4133_);
v___x_4103_ = v___y_4095_;
v_isShared_4104_ = v_isSharedCheck_4129_;
goto v_resetjp_4102_;
}
else
{
lean_dec(v___y_4095_);
v___x_4103_ = lean_box(0);
v_isShared_4104_ = v_isSharedCheck_4129_;
goto v_resetjp_4102_;
}
v_resetjp_4102_:
{
lean_object* v_size_4105_; lean_object* v_name_4106_; lean_object* v_processType_4107_; uint8_t v_isMainThread_4108_; lean_object* v_samples_4109_; lean_object* v_markers_4110_; lean_object* v_stackTable_4111_; lean_object* v_frameTable_4112_; lean_object* v_resourceTable_4113_; lean_object* v_nativeSymbols_4114_; lean_object* v_stringArray_4115_; lean_object* v_funcTable_4116_; lean_object* v___x_4118_; uint8_t v_isShared_4119_; uint8_t v_isSharedCheck_4128_; 
v_size_4105_ = lean_ctor_get(v_stringMap_4097_, 0);
lean_inc(v_size_4105_);
v_name_4106_ = lean_ctor_get(v_toThread_4096_, 0);
v_processType_4107_ = lean_ctor_get(v_toThread_4096_, 1);
v_isMainThread_4108_ = lean_ctor_get_uint8(v_toThread_4096_, sizeof(void*)*10);
v_samples_4109_ = lean_ctor_get(v_toThread_4096_, 2);
v_markers_4110_ = lean_ctor_get(v_toThread_4096_, 3);
v_stackTable_4111_ = lean_ctor_get(v_toThread_4096_, 4);
v_frameTable_4112_ = lean_ctor_get(v_toThread_4096_, 5);
v_resourceTable_4113_ = lean_ctor_get(v_toThread_4096_, 6);
v_nativeSymbols_4114_ = lean_ctor_get(v_toThread_4096_, 7);
v_stringArray_4115_ = lean_ctor_get(v_toThread_4096_, 8);
v_funcTable_4116_ = lean_ctor_get(v_toThread_4096_, 9);
v_isSharedCheck_4128_ = !lean_is_exclusive(v_toThread_4096_);
if (v_isSharedCheck_4128_ == 0)
{
v___x_4118_ = v_toThread_4096_;
v_isShared_4119_ = v_isSharedCheck_4128_;
goto v_resetjp_4117_;
}
else
{
lean_inc(v_funcTable_4116_);
lean_inc(v_stringArray_4115_);
lean_inc(v_nativeSymbols_4114_);
lean_inc(v_resourceTable_4113_);
lean_inc(v_frameTable_4112_);
lean_inc(v_stackTable_4111_);
lean_inc(v_markers_4110_);
lean_inc(v_samples_4109_);
lean_inc(v_processType_4107_);
lean_inc(v_name_4106_);
lean_dec(v_toThread_4096_);
v___x_4118_ = lean_box(0);
v_isShared_4119_ = v_isSharedCheck_4128_;
goto v_resetjp_4117_;
}
v_resetjp_4117_:
{
lean_object* v___x_4120_; lean_object* v___x_4122_; 
lean_inc_ref(v_funcName_4094_);
v___x_4120_ = lean_array_push(v_stringArray_4115_, v_funcName_4094_);
if (v_isShared_4119_ == 0)
{
lean_ctor_set(v___x_4118_, 8, v___x_4120_);
v___x_4122_ = v___x_4118_;
goto v_reusejp_4121_;
}
else
{
lean_object* v_reuseFailAlloc_4127_; 
v_reuseFailAlloc_4127_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_4127_, 0, v_name_4106_);
lean_ctor_set(v_reuseFailAlloc_4127_, 1, v_processType_4107_);
lean_ctor_set(v_reuseFailAlloc_4127_, 2, v_samples_4109_);
lean_ctor_set(v_reuseFailAlloc_4127_, 3, v_markers_4110_);
lean_ctor_set(v_reuseFailAlloc_4127_, 4, v_stackTable_4111_);
lean_ctor_set(v_reuseFailAlloc_4127_, 5, v_frameTable_4112_);
lean_ctor_set(v_reuseFailAlloc_4127_, 6, v_resourceTable_4113_);
lean_ctor_set(v_reuseFailAlloc_4127_, 7, v_nativeSymbols_4114_);
lean_ctor_set(v_reuseFailAlloc_4127_, 8, v___x_4120_);
lean_ctor_set(v_reuseFailAlloc_4127_, 9, v_funcTable_4116_);
lean_ctor_set_uint8(v_reuseFailAlloc_4127_, sizeof(void*)*10, v_isMainThread_4108_);
v___x_4122_ = v_reuseFailAlloc_4127_;
goto v_reusejp_4121_;
}
v_reusejp_4121_:
{
lean_object* v___x_4123_; lean_object* v___x_4125_; 
lean_inc(v_size_4105_);
v___x_4123_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7___redArg(v_stringMap_4097_, v_funcName_4094_, v_size_4105_);
if (v_isShared_4104_ == 0)
{
lean_ctor_set(v___x_4103_, 1, v___x_4123_);
lean_ctor_set(v___x_4103_, 0, v___x_4122_);
v___x_4125_ = v___x_4103_;
goto v_reusejp_4124_;
}
else
{
lean_object* v_reuseFailAlloc_4126_; 
v_reuseFailAlloc_4126_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v_reuseFailAlloc_4126_, 0, v___x_4122_);
lean_ctor_set(v_reuseFailAlloc_4126_, 1, v___x_4123_);
lean_ctor_set(v_reuseFailAlloc_4126_, 2, v_funcMap_4098_);
lean_ctor_set(v_reuseFailAlloc_4126_, 3, v_stackMap_4099_);
lean_ctor_set_float(v_reuseFailAlloc_4126_, sizeof(void*)*4, v_lastTime_4100_);
v___x_4125_ = v_reuseFailAlloc_4126_;
goto v_reusejp_4124_;
}
v_reusejp_4124_:
{
v_fst_4088_ = v_size_4105_;
v_snd_4089_ = v___x_4125_;
goto v___jp_4087_;
}
}
}
}
}
else
{
lean_object* v_val_4134_; 
lean_dec_ref(v_toThread_4096_);
lean_dec_ref(v_funcName_4094_);
v_val_4134_ = lean_ctor_get(v___x_4101_, 0);
lean_inc(v_val_4134_);
lean_dec_ref_known(v___x_4101_, 1);
v_fst_4088_ = v_val_4134_;
v_snd_4089_ = v___y_4095_;
goto v___jp_4087_;
}
}
v___jp_4135_:
{
if (v_pp_3860_ == 0)
{
lean_dec_ref(v_msg_3871_);
v_funcName_4094_ = v_funcName_4136_;
v___y_4095_ = v___y_4137_;
goto v___jp_4093_;
}
else
{
lean_object* v___x_4138_; lean_object* v___x_4139_; lean_object* v___x_4140_; lean_object* v___x_4141_; lean_object* v___x_4142_; lean_object* v___x_4143_; 
lean_inc(v_ctx_x3f_3862_);
v___x_4138_ = l_Lean_MessageData_format(v_msg_3871_, v_ctx_x3f_3862_);
v___x_4139_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_4140_ = lean_string_append(v_funcName_4136_, v___x_4139_);
v___x_4141_ = l_Std_Format_defWidth;
v___x_4142_ = l_Std_Format_pretty(v___x_4138_, v___x_4141_, v___x_3877_, v___x_3877_);
v___x_4143_ = lean_string_append(v___x_4140_, v___x_4142_);
lean_dec_ref(v___x_4142_);
v_funcName_4094_ = v___x_4143_;
v___y_4095_ = v___y_4137_;
goto v___jp_4093_;
}
}
}
else
{
lean_object* v___x_4150_; lean_object* v___x_4151_; lean_object* v___x_4152_; 
lean_dec_ref(v_tag_3876_);
lean_dec(v_cls_3873_);
lean_dec_ref(v_children_3872_);
lean_dec_ref(v_msg_3871_);
lean_dec(v_ctx_x3f_3862_);
lean_dec(v_parentStackIdx_x3f_3861_);
v___x_4150_ = lean_box(0);
v___x_4151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4151_, 0, v___x_4150_);
lean_ctor_set(v___x_4151_, 1, v_a_3864_);
v___x_4152_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4152_, 0, v___x_4151_);
return v___x_4152_;
}
}
default: 
{
lean_object* v___x_4153_; lean_object* v___x_4154_; lean_object* v___x_4155_; 
lean_dec_ref(v_a_3863_);
lean_dec(v_ctx_x3f_3862_);
lean_dec(v_parentStackIdx_x3f_3861_);
v___x_4153_ = lean_box(0);
v___x_4154_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4154_, 0, v___x_4153_);
lean_ctor_set(v___x_4154_, 1, v_a_3864_);
v___x_4155_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4155_, 0, v___x_4154_);
return v___x_4155_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0(lean_object* v_fst_4156_, uint8_t v_pp_4157_, lean_object* v_ctx_x3f_4158_, lean_object* v_as_4159_, size_t v_sz_4160_, size_t v_i_4161_, lean_object* v_b_4162_, lean_object* v___y_4163_){
_start:
{
lean_object* v_a_4166_; lean_object* v_snd_4167_; uint8_t v___x_4171_; 
v___x_4171_ = lean_usize_dec_lt(v_i_4161_, v_sz_4160_);
if (v___x_4171_ == 0)
{
lean_object* v___x_4172_; lean_object* v___x_4173_; 
lean_dec(v_ctx_x3f_4158_);
lean_dec(v_fst_4156_);
v___x_4172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4172_, 0, v_b_4162_);
lean_ctor_set(v___x_4172_, 1, v___y_4163_);
v___x_4173_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4173_, 0, v___x_4172_);
return v___x_4173_;
}
else
{
lean_object* v___x_4174_; lean_object* v_a_4175_; lean_object* v___x_4176_; 
v___x_4174_ = lean_box(0);
v_a_4175_ = lean_array_uget_borrowed(v_as_4159_, v_i_4161_);
v___x_4176_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f(v_a_4175_);
if (lean_obj_tag(v___x_4176_) == 0)
{
v_a_4166_ = v___x_4174_;
v_snd_4167_ = v___y_4163_;
goto v___jp_4165_;
}
else
{
lean_object* v_toThread_4177_; lean_object* v_samples_4178_; lean_object* v_val_4179_; lean_object* v___x_4181_; uint8_t v_isShared_4182_; uint8_t v_isSharedCheck_4261_; 
v_toThread_4177_ = lean_ctor_get(v___y_4163_, 0);
lean_inc_ref(v_toThread_4177_);
v_samples_4178_ = lean_ctor_get(v_toThread_4177_, 2);
lean_inc_ref(v_samples_4178_);
v_val_4179_ = lean_ctor_get(v___x_4176_, 0);
v_isSharedCheck_4261_ = !lean_is_exclusive(v___x_4176_);
if (v_isSharedCheck_4261_ == 0)
{
v___x_4181_ = v___x_4176_;
v_isShared_4182_ = v_isSharedCheck_4261_;
goto v_resetjp_4180_;
}
else
{
lean_inc(v_val_4179_);
lean_dec(v___x_4176_);
v___x_4181_ = lean_box(0);
v_isShared_4182_ = v_isSharedCheck_4261_;
goto v_resetjp_4180_;
}
v_resetjp_4180_:
{
lean_object* v_stringMap_4183_; lean_object* v_funcMap_4184_; lean_object* v_stackMap_4185_; double v_lastTime_4186_; lean_object* v___x_4188_; uint8_t v_isShared_4189_; uint8_t v_isSharedCheck_4259_; 
v_stringMap_4183_ = lean_ctor_get(v___y_4163_, 1);
v_funcMap_4184_ = lean_ctor_get(v___y_4163_, 2);
v_stackMap_4185_ = lean_ctor_get(v___y_4163_, 3);
v_lastTime_4186_ = lean_ctor_get_float(v___y_4163_, sizeof(void*)*4);
v_isSharedCheck_4259_ = !lean_is_exclusive(v___y_4163_);
if (v_isSharedCheck_4259_ == 0)
{
lean_object* v_unused_4260_; 
v_unused_4260_ = lean_ctor_get(v___y_4163_, 0);
lean_dec(v_unused_4260_);
v___x_4188_ = v___y_4163_;
v_isShared_4189_ = v_isSharedCheck_4259_;
goto v_resetjp_4187_;
}
else
{
lean_inc(v_stackMap_4185_);
lean_inc(v_funcMap_4184_);
lean_inc(v_stringMap_4183_);
lean_dec(v___y_4163_);
v___x_4188_ = lean_box(0);
v_isShared_4189_ = v_isSharedCheck_4259_;
goto v_resetjp_4187_;
}
v_resetjp_4187_:
{
lean_object* v_name_4190_; lean_object* v_processType_4191_; uint8_t v_isMainThread_4192_; lean_object* v_markers_4193_; lean_object* v_stackTable_4194_; lean_object* v_frameTable_4195_; lean_object* v_resourceTable_4196_; lean_object* v_nativeSymbols_4197_; lean_object* v_stringArray_4198_; lean_object* v_funcTable_4199_; lean_object* v___x_4201_; uint8_t v_isShared_4202_; uint8_t v_isSharedCheck_4257_; 
v_name_4190_ = lean_ctor_get(v_toThread_4177_, 0);
v_processType_4191_ = lean_ctor_get(v_toThread_4177_, 1);
v_isMainThread_4192_ = lean_ctor_get_uint8(v_toThread_4177_, sizeof(void*)*10);
v_markers_4193_ = lean_ctor_get(v_toThread_4177_, 3);
v_stackTable_4194_ = lean_ctor_get(v_toThread_4177_, 4);
v_frameTable_4195_ = lean_ctor_get(v_toThread_4177_, 5);
v_resourceTable_4196_ = lean_ctor_get(v_toThread_4177_, 6);
v_nativeSymbols_4197_ = lean_ctor_get(v_toThread_4177_, 7);
v_stringArray_4198_ = lean_ctor_get(v_toThread_4177_, 8);
v_funcTable_4199_ = lean_ctor_get(v_toThread_4177_, 9);
v_isSharedCheck_4257_ = !lean_is_exclusive(v_toThread_4177_);
if (v_isSharedCheck_4257_ == 0)
{
lean_object* v_unused_4258_; 
v_unused_4258_ = lean_ctor_get(v_toThread_4177_, 2);
lean_dec(v_unused_4258_);
v___x_4201_ = v_toThread_4177_;
v_isShared_4202_ = v_isSharedCheck_4257_;
goto v_resetjp_4200_;
}
else
{
lean_inc(v_funcTable_4199_);
lean_inc(v_stringArray_4198_);
lean_inc(v_nativeSymbols_4197_);
lean_inc(v_resourceTable_4196_);
lean_inc(v_frameTable_4195_);
lean_inc(v_stackTable_4194_);
lean_inc(v_markers_4193_);
lean_inc(v_processType_4191_);
lean_inc(v_name_4190_);
lean_dec(v_toThread_4177_);
v___x_4201_ = lean_box(0);
v_isShared_4202_ = v_isSharedCheck_4257_;
goto v_resetjp_4200_;
}
v_resetjp_4200_:
{
lean_object* v_stack_4203_; lean_object* v_time_4204_; lean_object* v_weight_4205_; lean_object* v_threadCPUDelta_4206_; lean_object* v_length_4207_; lean_object* v___x_4209_; uint8_t v_isShared_4210_; uint8_t v_isSharedCheck_4255_; 
v_stack_4203_ = lean_ctor_get(v_samples_4178_, 0);
v_time_4204_ = lean_ctor_get(v_samples_4178_, 1);
v_weight_4205_ = lean_ctor_get(v_samples_4178_, 2);
v_threadCPUDelta_4206_ = lean_ctor_get(v_samples_4178_, 4);
v_length_4207_ = lean_ctor_get(v_samples_4178_, 5);
v_isSharedCheck_4255_ = !lean_is_exclusive(v_samples_4178_);
if (v_isSharedCheck_4255_ == 0)
{
lean_object* v_unused_4256_; 
v_unused_4256_ = lean_ctor_get(v_samples_4178_, 3);
lean_dec(v_unused_4256_);
v___x_4209_ = v_samples_4178_;
v_isShared_4210_ = v_isSharedCheck_4255_;
goto v_resetjp_4208_;
}
else
{
lean_inc(v_length_4207_);
lean_inc(v_threadCPUDelta_4206_);
lean_inc(v_weight_4205_);
lean_inc(v_time_4204_);
lean_inc(v_stack_4203_);
lean_dec(v_samples_4178_);
v___x_4209_ = lean_box(0);
v_isShared_4210_ = v_isSharedCheck_4255_;
goto v_resetjp_4208_;
}
v_resetjp_4208_:
{
lean_object* v___x_4211_; lean_object* v___x_4212_; lean_object* v___x_4213_; double v___x_4214_; double v___x_4215_; lean_object* v___x_4216_; lean_object* v___x_4217_; double v___x_4218_; double v___x_4219_; lean_object* v___x_4220_; lean_object* v___x_4221_; lean_object* v___x_4222_; double v___x_4223_; lean_object* v___x_4224_; lean_object* v___x_4225_; double v___x_4226_; double v___x_4227_; double v___x_4228_; lean_object* v___x_4229_; lean_object* v___x_4230_; lean_object* v___x_4231_; lean_object* v___x_4232_; lean_object* v___x_4233_; double v___x_4234_; double v___x_4235_; lean_object* v___x_4236_; lean_object* v___x_4237_; lean_object* v___x_4238_; lean_object* v___x_4239_; lean_object* v___x_4241_; 
v___x_4211_ = lean_unsigned_to_nat(0u);
lean_inc_n(v_fst_4156_, 2);
v___x_4212_ = lean_array_push(v_stack_4203_, v_fst_4156_);
v___x_4213_ = lean_array_push(v___x_4212_, v_fst_4156_);
v___x_4214_ = lean_float_once(&l_Lean_Firefox_instCoeFloatMilliseconds___lam__0___closed__0, &l_Lean_Firefox_instCoeFloatMilliseconds___lam__0___closed__0_once, _init_l_Lean_Firefox_instCoeFloatMilliseconds___lam__0___closed__0);
v___x_4215_ = lean_float_mul(v_lastTime_4186_, v___x_4214_);
v___x_4216_ = lean_box_float(v___x_4215_);
v___x_4217_ = lean_array_push(v_time_4204_, v___x_4216_);
v___x_4218_ = lean_unbox_float(v_val_4179_);
v___x_4219_ = lean_float_mul(v___x_4218_, v___x_4214_);
v___x_4220_ = lean_box_float(v___x_4219_);
v___x_4221_ = lean_array_push(v___x_4217_, v___x_4220_);
v___x_4222_ = lean_unsigned_to_nat(1u);
v___x_4223_ = l_Float_ofScientific(v___x_4211_, v___x_4171_, v___x_4222_);
v___x_4224_ = lean_box_float(v___x_4223_);
v___x_4225_ = lean_array_push(v_weight_4205_, v___x_4224_);
v___x_4226_ = lean_unbox_float(v_val_4179_);
lean_dec(v_val_4179_);
v___x_4227_ = lean_float_sub(v___x_4226_, v_lastTime_4186_);
v___x_4228_ = lean_float_mul(v___x_4227_, v___x_4214_);
v___x_4229_ = lean_box_float(v___x_4228_);
v___x_4230_ = lean_array_push(v___x_4225_, v___x_4229_);
v___x_4231_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___closed__0));
v___x_4232_ = lean_box_float(v___x_4223_);
v___x_4233_ = lean_array_push(v_threadCPUDelta_4206_, v___x_4232_);
v___x_4234_ = lean_float_once(&l_Lean_Firefox_instCoeFloatMicroseconds___lam__0___closed__0, &l_Lean_Firefox_instCoeFloatMicroseconds___lam__0___closed__0_once, _init_l_Lean_Firefox_instCoeFloatMicroseconds___lam__0___closed__0);
v___x_4235_ = lean_float_mul(v___x_4227_, v___x_4234_);
v___x_4236_ = lean_box_float(v___x_4235_);
v___x_4237_ = lean_array_push(v___x_4233_, v___x_4236_);
v___x_4238_ = lean_unsigned_to_nat(2u);
v___x_4239_ = lean_nat_add(v_length_4207_, v___x_4238_);
lean_dec(v_length_4207_);
if (v_isShared_4210_ == 0)
{
lean_ctor_set(v___x_4209_, 5, v___x_4239_);
lean_ctor_set(v___x_4209_, 4, v___x_4237_);
lean_ctor_set(v___x_4209_, 3, v___x_4231_);
lean_ctor_set(v___x_4209_, 2, v___x_4230_);
lean_ctor_set(v___x_4209_, 1, v___x_4221_);
lean_ctor_set(v___x_4209_, 0, v___x_4213_);
v___x_4241_ = v___x_4209_;
goto v_reusejp_4240_;
}
else
{
lean_object* v_reuseFailAlloc_4254_; 
v_reuseFailAlloc_4254_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_4254_, 0, v___x_4213_);
lean_ctor_set(v_reuseFailAlloc_4254_, 1, v___x_4221_);
lean_ctor_set(v_reuseFailAlloc_4254_, 2, v___x_4230_);
lean_ctor_set(v_reuseFailAlloc_4254_, 3, v___x_4231_);
lean_ctor_set(v_reuseFailAlloc_4254_, 4, v___x_4237_);
lean_ctor_set(v_reuseFailAlloc_4254_, 5, v___x_4239_);
v___x_4241_ = v_reuseFailAlloc_4254_;
goto v_reusejp_4240_;
}
v_reusejp_4240_:
{
lean_object* v___x_4243_; 
if (v_isShared_4202_ == 0)
{
lean_ctor_set(v___x_4201_, 2, v___x_4241_);
v___x_4243_ = v___x_4201_;
goto v_reusejp_4242_;
}
else
{
lean_object* v_reuseFailAlloc_4253_; 
v_reuseFailAlloc_4253_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_4253_, 0, v_name_4190_);
lean_ctor_set(v_reuseFailAlloc_4253_, 1, v_processType_4191_);
lean_ctor_set(v_reuseFailAlloc_4253_, 2, v___x_4241_);
lean_ctor_set(v_reuseFailAlloc_4253_, 3, v_markers_4193_);
lean_ctor_set(v_reuseFailAlloc_4253_, 4, v_stackTable_4194_);
lean_ctor_set(v_reuseFailAlloc_4253_, 5, v_frameTable_4195_);
lean_ctor_set(v_reuseFailAlloc_4253_, 6, v_resourceTable_4196_);
lean_ctor_set(v_reuseFailAlloc_4253_, 7, v_nativeSymbols_4197_);
lean_ctor_set(v_reuseFailAlloc_4253_, 8, v_stringArray_4198_);
lean_ctor_set(v_reuseFailAlloc_4253_, 9, v_funcTable_4199_);
lean_ctor_set_uint8(v_reuseFailAlloc_4253_, sizeof(void*)*10, v_isMainThread_4192_);
v___x_4243_ = v_reuseFailAlloc_4253_;
goto v_reusejp_4242_;
}
v_reusejp_4242_:
{
lean_object* v___x_4245_; 
if (v_isShared_4189_ == 0)
{
lean_ctor_set(v___x_4188_, 0, v___x_4243_);
v___x_4245_ = v___x_4188_;
goto v_reusejp_4244_;
}
else
{
lean_object* v_reuseFailAlloc_4252_; 
v_reuseFailAlloc_4252_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v_reuseFailAlloc_4252_, 0, v___x_4243_);
lean_ctor_set(v_reuseFailAlloc_4252_, 1, v_stringMap_4183_);
lean_ctor_set(v_reuseFailAlloc_4252_, 2, v_funcMap_4184_);
lean_ctor_set(v_reuseFailAlloc_4252_, 3, v_stackMap_4185_);
lean_ctor_set_float(v_reuseFailAlloc_4252_, sizeof(void*)*4, v_lastTime_4186_);
v___x_4245_ = v_reuseFailAlloc_4252_;
goto v_reusejp_4244_;
}
v_reusejp_4244_:
{
lean_object* v___x_4247_; 
lean_inc(v_fst_4156_);
if (v_isShared_4182_ == 0)
{
lean_ctor_set(v___x_4181_, 0, v_fst_4156_);
v___x_4247_ = v___x_4181_;
goto v_reusejp_4246_;
}
else
{
lean_object* v_reuseFailAlloc_4251_; 
v_reuseFailAlloc_4251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4251_, 0, v_fst_4156_);
v___x_4247_ = v_reuseFailAlloc_4251_;
goto v_reusejp_4246_;
}
v_reusejp_4246_:
{
lean_object* v___x_4248_; 
lean_inc(v_a_4175_);
lean_inc(v_ctx_x3f_4158_);
v___x_4248_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go(v_pp_4157_, v___x_4247_, v_ctx_x3f_4158_, v_a_4175_, v___x_4245_);
if (lean_obj_tag(v___x_4248_) == 0)
{
lean_object* v_a_4249_; lean_object* v_snd_4250_; 
v_a_4249_ = lean_ctor_get(v___x_4248_, 0);
lean_inc(v_a_4249_);
lean_dec_ref_known(v___x_4248_, 1);
v_snd_4250_ = lean_ctor_get(v_a_4249_, 1);
lean_inc(v_snd_4250_);
lean_dec(v_a_4249_);
v_a_4166_ = v___x_4174_;
v_snd_4167_ = v_snd_4250_;
goto v___jp_4165_;
}
else
{
lean_dec(v_ctx_x3f_4158_);
lean_dec(v_fst_4156_);
return v___x_4248_;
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
v___jp_4165_:
{
size_t v___x_4168_; size_t v___x_4169_; 
v___x_4168_ = ((size_t)1ULL);
v___x_4169_ = lean_usize_add(v_i_4161_, v___x_4168_);
v_i_4161_ = v___x_4169_;
v_b_4162_ = v_a_4166_;
v___y_4163_ = v_snd_4167_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___boxed(lean_object* v_fst_4262_, lean_object* v_pp_4263_, lean_object* v_ctx_x3f_4264_, lean_object* v_as_4265_, lean_object* v_sz_4266_, lean_object* v_i_4267_, lean_object* v_b_4268_, lean_object* v___y_4269_, lean_object* v___y_4270_){
_start:
{
uint8_t v_pp_boxed_4271_; size_t v_sz_boxed_4272_; size_t v_i_boxed_4273_; lean_object* v_res_4274_; 
v_pp_boxed_4271_ = lean_unbox(v_pp_4263_);
v_sz_boxed_4272_ = lean_unbox_usize(v_sz_4266_);
lean_dec(v_sz_4266_);
v_i_boxed_4273_ = lean_unbox_usize(v_i_4267_);
lean_dec(v_i_4267_);
v_res_4274_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0(v_fst_4262_, v_pp_boxed_4271_, v_ctx_x3f_4264_, v_as_4265_, v_sz_boxed_4272_, v_i_boxed_4273_, v_b_4268_, v___y_4269_);
lean_dec_ref(v_as_4265_);
return v_res_4274_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___boxed(lean_object* v_pp_4275_, lean_object* v_parentStackIdx_x3f_4276_, lean_object* v_ctx_x3f_4277_, lean_object* v_a_4278_, lean_object* v_a_4279_, lean_object* v_a_4280_){
_start:
{
uint8_t v_pp_boxed_4281_; lean_object* v_res_4282_; 
v_pp_boxed_4281_ = lean_unbox(v_pp_4275_);
v_res_4282_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go(v_pp_boxed_4281_, v_parentStackIdx_x3f_4276_, v_ctx_x3f_4277_, v_a_4278_, v_a_4279_);
return v_res_4282_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1(lean_object* v_00_u03b2_4283_, lean_object* v_m_4284_, lean_object* v_a_4285_){
_start:
{
lean_object* v___x_4286_; 
v___x_4286_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1___redArg(v_m_4284_, v_a_4285_);
return v___x_4286_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1___boxed(lean_object* v_00_u03b2_4287_, lean_object* v_m_4288_, lean_object* v_a_4289_){
_start:
{
lean_object* v_res_4290_; 
v_res_4290_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1(v_00_u03b2_4287_, v_m_4288_, v_a_4289_);
lean_dec_ref(v_a_4289_);
lean_dec_ref(v_m_4288_);
return v_res_4290_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2(lean_object* v_00_u03b2_4291_, lean_object* v_m_4292_, lean_object* v_a_4293_, lean_object* v_b_4294_){
_start:
{
lean_object* v___x_4295_; 
v___x_4295_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2___redArg(v_m_4292_, v_a_4293_, v_b_4294_);
return v___x_4295_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3(lean_object* v_00_u03b2_4296_, lean_object* v_m_4297_, lean_object* v_a_4298_){
_start:
{
lean_object* v___x_4299_; 
v___x_4299_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3___redArg(v_m_4297_, v_a_4298_);
return v___x_4299_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3___boxed(lean_object* v_00_u03b2_4300_, lean_object* v_m_4301_, lean_object* v_a_4302_){
_start:
{
lean_object* v_res_4303_; 
v_res_4303_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3(v_00_u03b2_4300_, v_m_4301_, v_a_4302_);
lean_dec(v_a_4302_);
lean_dec_ref(v_m_4301_);
return v_res_4303_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4(lean_object* v_00_u03b2_4304_, lean_object* v_m_4305_, lean_object* v_a_4306_, lean_object* v_b_4307_){
_start:
{
lean_object* v___x_4308_; 
v___x_4308_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4___redArg(v_m_4305_, v_a_4306_, v_b_4307_);
return v___x_4308_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6(lean_object* v_00_u03b2_4309_, lean_object* v_m_4310_, lean_object* v_a_4311_){
_start:
{
lean_object* v___x_4312_; 
v___x_4312_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6___redArg(v_m_4310_, v_a_4311_);
return v___x_4312_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6___boxed(lean_object* v_00_u03b2_4313_, lean_object* v_m_4314_, lean_object* v_a_4315_){
_start:
{
lean_object* v_res_4316_; 
v_res_4316_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6(v_00_u03b2_4313_, v_m_4314_, v_a_4315_);
lean_dec_ref(v_a_4315_);
lean_dec_ref(v_m_4314_);
return v_res_4316_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7(lean_object* v_00_u03b2_4317_, lean_object* v_m_4318_, lean_object* v_a_4319_, lean_object* v_b_4320_){
_start:
{
lean_object* v___x_4321_; 
v___x_4321_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7___redArg(v_m_4318_, v_a_4319_, v_b_4320_);
return v___x_4321_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1(lean_object* v_00_u03b2_4322_, lean_object* v_a_4323_, lean_object* v_x_4324_){
_start:
{
lean_object* v___x_4325_; 
v___x_4325_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1___redArg(v_a_4323_, v_x_4324_);
return v___x_4325_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1___boxed(lean_object* v_00_u03b2_4326_, lean_object* v_a_4327_, lean_object* v_x_4328_){
_start:
{
lean_object* v_res_4329_; 
v_res_4329_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1(v_00_u03b2_4326_, v_a_4327_, v_x_4328_);
lean_dec(v_x_4328_);
lean_dec_ref(v_a_4327_);
return v_res_4329_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3(lean_object* v_00_u03b2_4330_, lean_object* v_a_4331_, lean_object* v_x_4332_){
_start:
{
uint8_t v___x_4333_; 
v___x_4333_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3___redArg(v_a_4331_, v_x_4332_);
return v___x_4333_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3___boxed(lean_object* v_00_u03b2_4334_, lean_object* v_a_4335_, lean_object* v_x_4336_){
_start:
{
uint8_t v_res_4337_; lean_object* v_r_4338_; 
v_res_4337_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3(v_00_u03b2_4334_, v_a_4335_, v_x_4336_);
lean_dec(v_x_4336_);
lean_dec_ref(v_a_4335_);
v_r_4338_ = lean_box(v_res_4337_);
return v_r_4338_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4(lean_object* v_00_u03b2_4339_, lean_object* v_data_4340_){
_start:
{
lean_object* v___x_4341_; 
v___x_4341_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4___redArg(v_data_4340_);
return v___x_4341_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__5(lean_object* v_00_u03b2_4342_, lean_object* v_a_4343_, lean_object* v_b_4344_, lean_object* v_x_4345_){
_start:
{
lean_object* v___x_4346_; 
v___x_4346_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__5___redArg(v_a_4343_, v_b_4344_, v_x_4345_);
return v___x_4346_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7(lean_object* v_00_u03b2_4347_, lean_object* v_a_4348_, lean_object* v_x_4349_){
_start:
{
lean_object* v___x_4350_; 
v___x_4350_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7___redArg(v_a_4348_, v_x_4349_);
return v___x_4350_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7___boxed(lean_object* v_00_u03b2_4351_, lean_object* v_a_4352_, lean_object* v_x_4353_){
_start:
{
lean_object* v_res_4354_; 
v_res_4354_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7(v_00_u03b2_4351_, v_a_4352_, v_x_4353_);
lean_dec(v_x_4353_);
lean_dec(v_a_4352_);
return v_res_4354_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9(lean_object* v_00_u03b2_4355_, lean_object* v_a_4356_, lean_object* v_x_4357_){
_start:
{
uint8_t v___x_4358_; 
v___x_4358_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9___redArg(v_a_4356_, v_x_4357_);
return v___x_4358_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9___boxed(lean_object* v_00_u03b2_4359_, lean_object* v_a_4360_, lean_object* v_x_4361_){
_start:
{
uint8_t v_res_4362_; lean_object* v_r_4363_; 
v_res_4362_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9(v_00_u03b2_4359_, v_a_4360_, v_x_4361_);
lean_dec(v_x_4361_);
lean_dec(v_a_4360_);
v_r_4363_ = lean_box(v_res_4362_);
return v_r_4363_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10(lean_object* v_00_u03b2_4364_, lean_object* v_data_4365_){
_start:
{
lean_object* v___x_4366_; 
v___x_4366_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10___redArg(v_data_4365_);
return v___x_4366_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__11(lean_object* v_00_u03b2_4367_, lean_object* v_a_4368_, lean_object* v_b_4369_, lean_object* v_x_4370_){
_start:
{
lean_object* v___x_4371_; 
v___x_4371_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__11___redArg(v_a_4368_, v_b_4369_, v_x_4370_);
return v___x_4371_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14(lean_object* v_00_u03b2_4372_, lean_object* v_a_4373_, lean_object* v_x_4374_){
_start:
{
lean_object* v___x_4375_; 
v___x_4375_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14___redArg(v_a_4373_, v_x_4374_);
return v___x_4375_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14___boxed(lean_object* v_00_u03b2_4376_, lean_object* v_a_4377_, lean_object* v_x_4378_){
_start:
{
lean_object* v_res_4379_; 
v_res_4379_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14(v_00_u03b2_4376_, v_a_4377_, v_x_4378_);
lean_dec(v_x_4378_);
lean_dec_ref(v_a_4377_);
return v_res_4379_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16(lean_object* v_00_u03b2_4380_, lean_object* v_a_4381_, lean_object* v_x_4382_){
_start:
{
uint8_t v___x_4383_; 
v___x_4383_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16___redArg(v_a_4381_, v_x_4382_);
return v___x_4383_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16___boxed(lean_object* v_00_u03b2_4384_, lean_object* v_a_4385_, lean_object* v_x_4386_){
_start:
{
uint8_t v_res_4387_; lean_object* v_r_4388_; 
v_res_4387_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16(v_00_u03b2_4384_, v_a_4385_, v_x_4386_);
lean_dec(v_x_4386_);
lean_dec_ref(v_a_4385_);
v_r_4388_ = lean_box(v_res_4387_);
return v_r_4388_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17(lean_object* v_00_u03b2_4389_, lean_object* v_data_4390_){
_start:
{
lean_object* v___x_4391_; 
v___x_4391_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17___redArg(v_data_4390_);
return v___x_4391_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__18(lean_object* v_00_u03b2_4392_, lean_object* v_a_4393_, lean_object* v_b_4394_, lean_object* v_x_4395_){
_start:
{
lean_object* v___x_4396_; 
v___x_4396_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__18___redArg(v_a_4393_, v_b_4394_, v_x_4395_);
return v___x_4396_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6(lean_object* v_00_u03b2_4397_, lean_object* v_i_4398_, lean_object* v_source_4399_, lean_object* v_target_4400_){
_start:
{
lean_object* v___x_4401_; 
v___x_4401_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6___redArg(v_i_4398_, v_source_4399_, v_target_4400_);
return v___x_4401_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13(lean_object* v_00_u03b2_4402_, lean_object* v_i_4403_, lean_object* v_source_4404_, lean_object* v_target_4405_){
_start:
{
lean_object* v___x_4406_; 
v___x_4406_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13___redArg(v_i_4403_, v_source_4404_, v_target_4405_);
return v___x_4406_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21(lean_object* v_00_u03b2_4407_, lean_object* v_i_4408_, lean_object* v_source_4409_, lean_object* v_target_4410_){
_start:
{
lean_object* v___x_4411_; 
v___x_4411_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21___redArg(v_i_4408_, v_source_4409_, v_target_4410_);
return v___x_4411_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6_spec__12(lean_object* v_00_u03b2_4412_, lean_object* v_x_4413_, lean_object* v_x_4414_){
_start:
{
lean_object* v___x_4415_; 
v___x_4415_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6_spec__12___redArg(v_x_4413_, v_x_4414_);
return v___x_4415_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13_spec__18(lean_object* v_00_u03b2_4416_, lean_object* v_x_4417_, lean_object* v_x_4418_){
_start:
{
lean_object* v___x_4419_; 
v___x_4419_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13_spec__18___redArg(v_x_4417_, v_x_4418_);
return v___x_4419_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21_spec__24(lean_object* v_00_u03b2_4420_, lean_object* v_x_4421_, lean_object* v_x_4422_){
_start:
{
lean_object* v___x_4423_; 
v___x_4423_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21_spec__24___redArg(v_x_4421_, v_x_4422_);
return v___x_4423_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace(uint8_t v_pp_4424_, lean_object* v_thread_4425_, lean_object* v_trace_4426_){
_start:
{
lean_object* v___x_4428_; lean_object* v___x_4429_; 
v___x_4428_ = lean_box(0);
v___x_4429_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go(v_pp_4424_, v___x_4428_, v___x_4428_, v_trace_4426_, v_thread_4425_);
if (lean_obj_tag(v___x_4429_) == 0)
{
lean_object* v_a_4430_; lean_object* v___x_4432_; uint8_t v_isShared_4433_; uint8_t v_isSharedCheck_4438_; 
v_a_4430_ = lean_ctor_get(v___x_4429_, 0);
v_isSharedCheck_4438_ = !lean_is_exclusive(v___x_4429_);
if (v_isSharedCheck_4438_ == 0)
{
v___x_4432_ = v___x_4429_;
v_isShared_4433_ = v_isSharedCheck_4438_;
goto v_resetjp_4431_;
}
else
{
lean_inc(v_a_4430_);
lean_dec(v___x_4429_);
v___x_4432_ = lean_box(0);
v_isShared_4433_ = v_isSharedCheck_4438_;
goto v_resetjp_4431_;
}
v_resetjp_4431_:
{
lean_object* v_snd_4434_; lean_object* v___x_4436_; 
v_snd_4434_ = lean_ctor_get(v_a_4430_, 1);
lean_inc(v_snd_4434_);
lean_dec(v_a_4430_);
if (v_isShared_4433_ == 0)
{
lean_ctor_set(v___x_4432_, 0, v_snd_4434_);
v___x_4436_ = v___x_4432_;
goto v_reusejp_4435_;
}
else
{
lean_object* v_reuseFailAlloc_4437_; 
v_reuseFailAlloc_4437_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4437_, 0, v_snd_4434_);
v___x_4436_ = v_reuseFailAlloc_4437_;
goto v_reusejp_4435_;
}
v_reusejp_4435_:
{
return v___x_4436_;
}
}
}
else
{
lean_object* v_a_4439_; lean_object* v___x_4441_; uint8_t v_isShared_4442_; uint8_t v_isSharedCheck_4446_; 
v_a_4439_ = lean_ctor_get(v___x_4429_, 0);
v_isSharedCheck_4446_ = !lean_is_exclusive(v___x_4429_);
if (v_isSharedCheck_4446_ == 0)
{
v___x_4441_ = v___x_4429_;
v_isShared_4442_ = v_isSharedCheck_4446_;
goto v_resetjp_4440_;
}
else
{
lean_inc(v_a_4439_);
lean_dec(v___x_4429_);
v___x_4441_ = lean_box(0);
v_isShared_4442_ = v_isSharedCheck_4446_;
goto v_resetjp_4440_;
}
v_resetjp_4440_:
{
lean_object* v___x_4444_; 
if (v_isShared_4442_ == 0)
{
v___x_4444_ = v___x_4441_;
goto v_reusejp_4443_;
}
else
{
lean_object* v_reuseFailAlloc_4445_; 
v_reuseFailAlloc_4445_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4445_, 0, v_a_4439_);
v___x_4444_ = v_reuseFailAlloc_4445_;
goto v_reusejp_4443_;
}
v_reusejp_4443_:
{
return v___x_4444_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace___boxed(lean_object* v_pp_4447_, lean_object* v_thread_4448_, lean_object* v_trace_4449_, lean_object* v_a_4450_){
_start:
{
uint8_t v_pp_boxed_4451_; lean_object* v_res_4452_; 
v_pp_boxed_4451_ = lean_unbox(v_pp_4447_);
v_res_4452_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace(v_pp_boxed_4451_, v_thread_4448_, v_trace_4449_);
return v_res_4452_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_Thread_new(lean_object* v_name_4472_){
_start:
{
lean_object* v___x_4473_; uint8_t v___x_4474_; lean_object* v___x_4475_; lean_object* v___x_4476_; lean_object* v___x_4477_; lean_object* v___x_4478_; lean_object* v___x_4479_; lean_object* v___x_4480_; lean_object* v___x_4481_; lean_object* v___x_4482_; 
v___x_4473_ = ((lean_object*)(l_Lean_Firefox_Thread_new___closed__0));
v___x_4474_ = 1;
v___x_4475_ = ((lean_object*)(l_Lean_Firefox_Thread_new___closed__1));
v___x_4476_ = ((lean_object*)(l_Lean_Firefox_Thread_new___closed__2));
v___x_4477_ = ((lean_object*)(l_Lean_Firefox_Thread_new___closed__3));
v___x_4478_ = ((lean_object*)(l_Lean_Firefox_Thread_new___closed__4));
v___x_4479_ = ((lean_object*)(l_Lean_Firefox_instInhabitedFrameTable_default));
v___x_4480_ = ((lean_object*)(l_Lean_Firefox_Thread_new___closed__5));
v___x_4481_ = ((lean_object*)(l_Lean_Firefox_Thread_new___closed__6));
v___x_4482_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v___x_4482_, 0, v_name_4472_);
lean_ctor_set(v___x_4482_, 1, v___x_4473_);
lean_ctor_set(v___x_4482_, 2, v___x_4476_);
lean_ctor_set(v___x_4482_, 3, v___x_4477_);
lean_ctor_set(v___x_4482_, 4, v___x_4478_);
lean_ctor_set(v___x_4482_, 5, v___x_4479_);
lean_ctor_set(v___x_4482_, 6, v___x_4480_);
lean_ctor_set(v___x_4482_, 7, v___x_4480_);
lean_ctor_set(v___x_4482_, 8, v___x_4475_);
lean_ctor_set(v___x_4482_, 9, v___x_4481_);
lean_ctor_set_uint8(v___x_4482_, sizeof(void*)*10, v___x_4474_);
return v___x_4482_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Firefox_Profile_export_spec__2(lean_object* v_opts_4483_, lean_object* v_opt_4484_){
_start:
{
lean_object* v_name_4485_; lean_object* v_defValue_4486_; lean_object* v_map_4487_; lean_object* v___x_4488_; 
v_name_4485_ = lean_ctor_get(v_opt_4484_, 0);
v_defValue_4486_ = lean_ctor_get(v_opt_4484_, 1);
v_map_4487_ = lean_ctor_get(v_opts_4483_, 0);
v___x_4488_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_4487_, v_name_4485_);
if (lean_obj_tag(v___x_4488_) == 0)
{
uint8_t v___x_4489_; 
v___x_4489_ = lean_unbox(v_defValue_4486_);
return v___x_4489_;
}
else
{
lean_object* v_val_4490_; 
v_val_4490_ = lean_ctor_get(v___x_4488_, 0);
lean_inc(v_val_4490_);
lean_dec_ref_known(v___x_4488_, 1);
if (lean_obj_tag(v_val_4490_) == 1)
{
uint8_t v_v_4491_; 
v_v_4491_ = lean_ctor_get_uint8(v_val_4490_, 0);
lean_dec_ref_known(v_val_4490_, 0);
return v_v_4491_;
}
else
{
uint8_t v___x_4492_; 
lean_dec(v_val_4490_);
v___x_4492_ = lean_unbox(v_defValue_4486_);
return v___x_4492_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Firefox_Profile_export_spec__2___boxed(lean_object* v_opts_4493_, lean_object* v_opt_4494_){
_start:
{
uint8_t v_res_4495_; lean_object* v_r_4496_; 
v_res_4495_ = l_Lean_Option_get___at___00Lean_Firefox_Profile_export_spec__2(v_opts_4493_, v_opt_4494_);
lean_dec_ref(v_opt_4494_);
lean_dec_ref(v_opts_4493_);
v_r_4496_ = lean_box(v_res_4495_);
return v_r_4496_;
}
}
LEAN_EXPORT uint64_t l_Lean_Firefox_Profile_export___lam__0(lean_object* v_x_4497_){
_start:
{
uint64_t v_tid_4498_; 
v_tid_4498_ = lean_ctor_get_uint64(v_x_4497_, sizeof(void*)*1);
return v_tid_4498_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_Profile_export___lam__0___boxed(lean_object* v_x_4499_){
_start:
{
uint64_t v_res_4500_; lean_object* v_r_4501_; 
v_res_4500_ = l_Lean_Firefox_Profile_export___lam__0(v_x_4499_);
lean_dec_ref(v_x_4499_);
v_r_4501_ = lean_box_uint64(v_res_4500_);
return v_r_4501_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__1(size_t v_sz_4502_, size_t v_i_4503_, lean_object* v_bs_4504_){
_start:
{
uint8_t v___x_4505_; 
v___x_4505_ = lean_usize_dec_lt(v_i_4503_, v_sz_4502_);
if (v___x_4505_ == 0)
{
return v_bs_4504_;
}
else
{
lean_object* v_v_4506_; lean_object* v_traces_4507_; lean_object* v___x_4508_; lean_object* v_bs_x27_4509_; lean_object* v___x_4510_; size_t v___x_4511_; size_t v___x_4512_; lean_object* v___x_4513_; 
v_v_4506_ = lean_array_uget_borrowed(v_bs_4504_, v_i_4503_);
v_traces_4507_ = lean_ctor_get(v_v_4506_, 0);
lean_inc_ref(v_traces_4507_);
v___x_4508_ = lean_unsigned_to_nat(0u);
v_bs_x27_4509_ = lean_array_uset(v_bs_4504_, v_i_4503_, v___x_4508_);
v___x_4510_ = l_Lean_PersistentArray_toArray___redArg(v_traces_4507_);
lean_dec_ref(v_traces_4507_);
v___x_4511_ = ((size_t)1ULL);
v___x_4512_ = lean_usize_add(v_i_4503_, v___x_4511_);
v___x_4513_ = lean_array_uset(v_bs_x27_4509_, v_i_4503_, v___x_4510_);
v_i_4503_ = v___x_4512_;
v_bs_4504_ = v___x_4513_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__1___boxed(lean_object* v_sz_4515_, lean_object* v_i_4516_, lean_object* v_bs_4517_){
_start:
{
size_t v_sz_boxed_4518_; size_t v_i_boxed_4519_; lean_object* v_res_4520_; 
v_sz_boxed_4518_ = lean_unbox_usize(v_sz_4515_);
lean_dec(v_sz_4515_);
v_i_boxed_4519_ = lean_unbox_usize(v_i_4516_);
lean_dec(v_i_4516_);
v_res_4520_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__1(v_sz_boxed_4518_, v_i_boxed_4519_, v_bs_4517_);
return v_res_4520_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__4(size_t v_sz_4521_, size_t v_i_4522_, lean_object* v_bs_4523_){
_start:
{
uint8_t v___x_4524_; 
v___x_4524_ = lean_usize_dec_lt(v_i_4522_, v_sz_4521_);
if (v___x_4524_ == 0)
{
return v_bs_4523_;
}
else
{
lean_object* v_v_4525_; lean_object* v_msg_4526_; lean_object* v___x_4527_; lean_object* v_bs_x27_4528_; size_t v___x_4529_; size_t v___x_4530_; lean_object* v___x_4531_; 
v_v_4525_ = lean_array_uget_borrowed(v_bs_4523_, v_i_4522_);
v_msg_4526_ = lean_ctor_get(v_v_4525_, 1);
lean_inc_ref(v_msg_4526_);
v___x_4527_ = lean_unsigned_to_nat(0u);
v_bs_x27_4528_ = lean_array_uset(v_bs_4523_, v_i_4522_, v___x_4527_);
v___x_4529_ = ((size_t)1ULL);
v___x_4530_ = lean_usize_add(v_i_4522_, v___x_4529_);
v___x_4531_ = lean_array_uset(v_bs_x27_4528_, v_i_4522_, v_msg_4526_);
v_i_4522_ = v___x_4530_;
v_bs_4523_ = v___x_4531_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__4___boxed(lean_object* v_sz_4533_, lean_object* v_i_4534_, lean_object* v_bs_4535_){
_start:
{
size_t v_sz_boxed_4536_; size_t v_i_boxed_4537_; lean_object* v_res_4538_; 
v_sz_boxed_4536_ = lean_unbox_usize(v_sz_4533_);
lean_dec(v_sz_4533_);
v_i_boxed_4537_ = lean_unbox_usize(v_i_4534_);
lean_dec(v_i_4534_);
v_res_4538_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__4(v_sz_boxed_4536_, v_i_boxed_4537_, v_bs_4535_);
return v_res_4538_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__5(lean_object* v_as_4539_, size_t v_i_4540_, size_t v_stop_4541_, lean_object* v_b_4542_){
_start:
{
uint8_t v___x_4543_; 
v___x_4543_ = lean_usize_dec_eq(v_i_4540_, v_stop_4541_);
if (v___x_4543_ == 0)
{
lean_object* v___x_4544_; lean_object* v___x_4545_; size_t v___x_4546_; size_t v___x_4547_; 
v___x_4544_ = lean_array_uget_borrowed(v_as_4539_, v_i_4540_);
v___x_4545_ = l_Array_append___redArg(v_b_4542_, v___x_4544_);
v___x_4546_ = ((size_t)1ULL);
v___x_4547_ = lean_usize_add(v_i_4540_, v___x_4546_);
v_i_4540_ = v___x_4547_;
v_b_4542_ = v___x_4545_;
goto _start;
}
else
{
return v_b_4542_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__5___boxed(lean_object* v_as_4549_, lean_object* v_i_4550_, lean_object* v_stop_4551_, lean_object* v_b_4552_){
_start:
{
size_t v_i_boxed_4553_; size_t v_stop_boxed_4554_; lean_object* v_res_4555_; 
v_i_boxed_4553_ = lean_unbox_usize(v_i_4550_);
lean_dec(v_i_4550_);
v_stop_boxed_4554_ = lean_unbox_usize(v_stop_4551_);
lean_dec(v_stop_4551_);
v_res_4555_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__5(v_as_4549_, v_i_boxed_4553_, v_stop_boxed_4554_, v_b_4552_);
lean_dec_ref(v_as_4549_);
return v_res_4555_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__1(lean_object* v___f_4556_, lean_object* v_tr1_4557_, lean_object* v_tr2_4558_){
_start:
{
lean_object* v___x_4559_; lean_object* v___x_4560_; double v___x_4561_; double v___x_4562_; uint8_t v___x_4563_; 
lean_inc_ref(v___f_4556_);
v___x_4559_ = lean_apply_1(v___f_4556_, v_tr1_4557_);
v___x_4560_ = lean_apply_1(v___f_4556_, v_tr2_4558_);
v___x_4561_ = lean_unbox_float(v___x_4559_);
lean_dec_ref(v___x_4559_);
v___x_4562_ = lean_unbox_float(v___x_4560_);
lean_dec_ref(v___x_4560_);
v___x_4563_ = lean_float_decLt(v___x_4561_, v___x_4562_);
return v___x_4563_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__1___boxed(lean_object* v___f_4564_, lean_object* v_tr1_4565_, lean_object* v_tr2_4566_){
_start:
{
uint8_t v_res_4567_; lean_object* v_r_4568_; 
v_res_4567_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__1(v___f_4564_, v_tr1_4565_, v_tr2_4566_);
v_r_4568_ = lean_box(v_res_4567_);
return v_r_4568_;
}
}
LEAN_EXPORT double l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__0(lean_object* v___x_4569_, double v___x_4570_, lean_object* v_tr_4571_){
_start:
{
lean_object* v___x_4572_; uint8_t v___x_4573_; 
v___x_4572_ = lean_array_get_size(v_tr_4571_);
v___x_4573_ = lean_nat_dec_lt(v___x_4569_, v___x_4572_);
if (v___x_4573_ == 0)
{
return v___x_4570_;
}
else
{
lean_object* v___x_4574_; lean_object* v_msg_4575_; lean_object* v___x_4576_; 
v___x_4574_ = lean_array_fget_borrowed(v_tr_4571_, v___x_4569_);
v_msg_4575_ = lean_ctor_get(v___x_4574_, 1);
v___x_4576_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f(v_msg_4575_);
if (lean_obj_tag(v___x_4576_) == 0)
{
return v___x_4570_;
}
else
{
lean_object* v_val_4577_; double v___x_4578_; 
v_val_4577_ = lean_ctor_get(v___x_4576_, 0);
lean_inc(v_val_4577_);
lean_dec_ref_known(v___x_4576_, 1);
v___x_4578_ = lean_unbox_float(v_val_4577_);
lean_dec(v_val_4577_);
return v___x_4578_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__0___boxed(lean_object* v___x_4579_, lean_object* v___x_4580_, lean_object* v_tr_4581_){
_start:
{
double v___x_4340__boxed_4582_; double v_res_4583_; lean_object* v_r_4584_; 
v___x_4340__boxed_4582_ = lean_unbox_float(v___x_4580_);
lean_dec_ref(v___x_4580_);
v_res_4583_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__0(v___x_4579_, v___x_4340__boxed_4582_, v_tr_4581_);
lean_dec_ref(v_tr_4581_);
lean_dec(v___x_4579_);
v_r_4584_ = lean_box_float(v_res_4583_);
return v_r_4584_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6_spec__8___redArg(lean_object* v_hi_4585_, lean_object* v_pivot_4586_, lean_object* v_as_4587_, lean_object* v_i_4588_, lean_object* v_k_4589_){
_start:
{
uint8_t v___x_4590_; 
v___x_4590_ = lean_nat_dec_lt(v_k_4589_, v_hi_4585_);
if (v___x_4590_ == 0)
{
lean_object* v___x_4591_; lean_object* v___x_4592_; 
lean_dec(v_k_4589_);
v___x_4591_ = lean_array_fswap(v_as_4587_, v_i_4588_, v_hi_4585_);
v___x_4592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4592_, 0, v_i_4588_);
lean_ctor_set(v___x_4592_, 1, v___x_4591_);
return v___x_4592_;
}
else
{
lean_object* v___x_4593_; double v___x_4594_; lean_object* v___x_4595_; double v___x_4596_; double v___x_4597_; uint8_t v___x_4598_; 
v___x_4593_ = lean_unsigned_to_nat(0u);
v___x_4594_ = lean_float_once(&l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f___closed__0, &l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f___closed__0_once, _init_l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f___closed__0);
v___x_4595_ = lean_array_fget_borrowed(v_as_4587_, v_k_4589_);
v___x_4596_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__0(v___x_4593_, v___x_4594_, v___x_4595_);
v___x_4597_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__0(v___x_4593_, v___x_4594_, v_pivot_4586_);
v___x_4598_ = lean_float_decLt(v___x_4596_, v___x_4597_);
if (v___x_4598_ == 0)
{
lean_object* v___x_4599_; lean_object* v___x_4600_; 
v___x_4599_ = lean_unsigned_to_nat(1u);
v___x_4600_ = lean_nat_add(v_k_4589_, v___x_4599_);
lean_dec(v_k_4589_);
v_k_4589_ = v___x_4600_;
goto _start;
}
else
{
lean_object* v___x_4602_; lean_object* v___x_4603_; lean_object* v___x_4604_; lean_object* v___x_4605_; 
v___x_4602_ = lean_array_fswap(v_as_4587_, v_i_4588_, v_k_4589_);
v___x_4603_ = lean_unsigned_to_nat(1u);
v___x_4604_ = lean_nat_add(v_i_4588_, v___x_4603_);
lean_dec(v_i_4588_);
v___x_4605_ = lean_nat_add(v_k_4589_, v___x_4603_);
lean_dec(v_k_4589_);
v_as_4587_ = v___x_4602_;
v_i_4588_ = v___x_4604_;
v_k_4589_ = v___x_4605_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6_spec__8___redArg___boxed(lean_object* v_hi_4607_, lean_object* v_pivot_4608_, lean_object* v_as_4609_, lean_object* v_i_4610_, lean_object* v_k_4611_){
_start:
{
lean_object* v_res_4612_; 
v_res_4612_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6_spec__8___redArg(v_hi_4607_, v_pivot_4608_, v_as_4609_, v_i_4610_, v_k_4611_);
lean_dec_ref(v_pivot_4608_);
lean_dec(v_hi_4607_);
return v_res_4612_;
}
}
static lean_object* _init_l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___closed__0___boxed__const__1(void){
_start:
{
double v___x_4613_; lean_object* v___x_4614_; 
v___x_4613_ = lean_float_once(&l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f___closed__0, &l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f___closed__0_once, _init_l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f___closed__0);
v___x_4614_ = lean_box_float(v___x_4613_);
return v___x_4614_;
}
}
static lean_object* _init_l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_4615_; lean_object* v___x_4616_; lean_object* v___f_4617_; 
v___x_4615_ = lean_unsigned_to_nat(0u);
v___x_4616_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___closed__0___boxed__const__1;
v___f_4617_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_4617_, 0, v___x_4615_);
lean_closure_set(v___f_4617_, 1, v___x_4616_);
return v___f_4617_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg(lean_object* v_n_4618_, lean_object* v_as_4619_, lean_object* v_lo_4620_, lean_object* v_hi_4621_){
_start:
{
lean_object* v___y_4623_; uint8_t v___x_4633_; 
v___x_4633_ = lean_nat_dec_lt(v_lo_4620_, v_hi_4621_);
if (v___x_4633_ == 0)
{
lean_dec(v_lo_4620_);
return v_as_4619_;
}
else
{
lean_object* v___f_4634_; lean_object* v___x_4635_; lean_object* v___x_4636_; lean_object* v_mid_4637_; lean_object* v___y_4639_; lean_object* v___y_4645_; lean_object* v___x_4650_; lean_object* v___x_4651_; uint8_t v___x_4652_; 
v___f_4634_ = lean_obj_once(&l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___closed__0, &l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___closed__0_once, _init_l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___closed__0);
v___x_4635_ = lean_nat_add(v_lo_4620_, v_hi_4621_);
v___x_4636_ = lean_unsigned_to_nat(1u);
v_mid_4637_ = lean_nat_shiftr(v___x_4635_, v___x_4636_);
lean_dec(v___x_4635_);
v___x_4650_ = lean_array_fget_borrowed(v_as_4619_, v_mid_4637_);
v___x_4651_ = lean_array_fget_borrowed(v_as_4619_, v_lo_4620_);
lean_inc(v___x_4651_);
lean_inc(v___x_4650_);
v___x_4652_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__1(v___f_4634_, v___x_4650_, v___x_4651_);
if (v___x_4652_ == 0)
{
v___y_4645_ = v_as_4619_;
goto v___jp_4644_;
}
else
{
lean_object* v___x_4653_; 
v___x_4653_ = lean_array_fswap(v_as_4619_, v_lo_4620_, v_mid_4637_);
v___y_4645_ = v___x_4653_;
goto v___jp_4644_;
}
v___jp_4638_:
{
lean_object* v___x_4640_; lean_object* v___x_4641_; uint8_t v___x_4642_; 
v___x_4640_ = lean_array_fget_borrowed(v___y_4639_, v_mid_4637_);
v___x_4641_ = lean_array_fget_borrowed(v___y_4639_, v_hi_4621_);
lean_inc(v___x_4641_);
lean_inc(v___x_4640_);
v___x_4642_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__1(v___f_4634_, v___x_4640_, v___x_4641_);
if (v___x_4642_ == 0)
{
lean_dec(v_mid_4637_);
v___y_4623_ = v___y_4639_;
goto v___jp_4622_;
}
else
{
lean_object* v___x_4643_; 
v___x_4643_ = lean_array_fswap(v___y_4639_, v_mid_4637_, v_hi_4621_);
lean_dec(v_mid_4637_);
v___y_4623_ = v___x_4643_;
goto v___jp_4622_;
}
}
v___jp_4644_:
{
lean_object* v___x_4646_; lean_object* v___x_4647_; uint8_t v___x_4648_; 
v___x_4646_ = lean_array_fget_borrowed(v___y_4645_, v_hi_4621_);
v___x_4647_ = lean_array_fget_borrowed(v___y_4645_, v_lo_4620_);
lean_inc(v___x_4647_);
lean_inc(v___x_4646_);
v___x_4648_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__1(v___f_4634_, v___x_4646_, v___x_4647_);
if (v___x_4648_ == 0)
{
v___y_4639_ = v___y_4645_;
goto v___jp_4638_;
}
else
{
lean_object* v___x_4649_; 
v___x_4649_ = lean_array_fswap(v___y_4645_, v_lo_4620_, v_hi_4621_);
v___y_4639_ = v___x_4649_;
goto v___jp_4638_;
}
}
}
v___jp_4622_:
{
lean_object* v_pivot_4624_; lean_object* v___x_4625_; lean_object* v_fst_4626_; lean_object* v_snd_4627_; uint8_t v___x_4628_; 
v_pivot_4624_ = lean_array_fget(v___y_4623_, v_hi_4621_);
lean_inc_n(v_lo_4620_, 2);
v___x_4625_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6_spec__8___redArg(v_hi_4621_, v_pivot_4624_, v___y_4623_, v_lo_4620_, v_lo_4620_);
lean_dec(v_pivot_4624_);
v_fst_4626_ = lean_ctor_get(v___x_4625_, 0);
lean_inc(v_fst_4626_);
v_snd_4627_ = lean_ctor_get(v___x_4625_, 1);
lean_inc(v_snd_4627_);
lean_dec_ref(v___x_4625_);
v___x_4628_ = lean_nat_dec_le(v_hi_4621_, v_fst_4626_);
if (v___x_4628_ == 0)
{
lean_object* v___x_4629_; lean_object* v___x_4630_; lean_object* v___x_4631_; 
v___x_4629_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg(v_n_4618_, v_snd_4627_, v_lo_4620_, v_fst_4626_);
v___x_4630_ = lean_unsigned_to_nat(1u);
v___x_4631_ = lean_nat_add(v_fst_4626_, v___x_4630_);
lean_dec(v_fst_4626_);
v_as_4619_ = v___x_4629_;
v_lo_4620_ = v___x_4631_;
goto _start;
}
else
{
lean_dec(v_fst_4626_);
lean_dec(v_lo_4620_);
return v_snd_4627_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___boxed(lean_object* v_n_4654_, lean_object* v_as_4655_, lean_object* v_lo_4656_, lean_object* v_hi_4657_){
_start:
{
lean_object* v_res_4658_; 
v_res_4658_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg(v_n_4654_, v_as_4655_, v_lo_4656_, v_hi_4657_);
lean_dec(v_hi_4657_);
lean_dec(v_n_4654_);
return v_res_4658_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Firefox_Profile_export_spec__3(lean_object* v_opts_4659_, lean_object* v_as_4660_, size_t v_sz_4661_, size_t v_i_4662_, lean_object* v_b_4663_){
_start:
{
uint8_t v___x_4665_; 
v___x_4665_ = lean_usize_dec_lt(v_i_4662_, v_sz_4661_);
if (v___x_4665_ == 0)
{
lean_object* v___x_4666_; 
v___x_4666_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4666_, 0, v_b_4663_);
return v___x_4666_;
}
else
{
lean_object* v_toThread_4667_; lean_object* v_stringMap_4668_; lean_object* v_funcMap_4669_; lean_object* v_stackMap_4670_; double v_lastTime_4671_; lean_object* v___x_4672_; lean_object* v___x_4673_; lean_object* v_a_4674_; lean_object* v_thread_4676_; double v___x_4684_; uint8_t v___x_4685_; 
v_toThread_4667_ = lean_ctor_get(v_b_4663_, 0);
lean_inc_ref(v_toThread_4667_);
v_stringMap_4668_ = lean_ctor_get(v_b_4663_, 1);
v_funcMap_4669_ = lean_ctor_get(v_b_4663_, 2);
v_stackMap_4670_ = lean_ctor_get(v_b_4663_, 3);
v_lastTime_4671_ = lean_ctor_get_float(v_b_4663_, sizeof(void*)*4);
v___x_4672_ = lean_unsigned_to_nat(0u);
v___x_4673_ = lean_unsigned_to_nat(1u);
v_a_4674_ = lean_array_uget_borrowed(v_as_4660_, v_i_4662_);
v___x_4684_ = l_Float_ofScientific(v___x_4672_, v___x_4665_, v___x_4673_);
v___x_4685_ = lean_float_decLt(v___x_4684_, v_lastTime_4671_);
if (v___x_4685_ == 0)
{
lean_dec_ref(v_toThread_4667_);
v_thread_4676_ = v_b_4663_;
goto v___jp_4675_;
}
else
{
lean_object* v___x_4686_; 
v___x_4686_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f(v_a_4674_);
if (lean_obj_tag(v___x_4686_) == 0)
{
lean_dec_ref(v_toThread_4667_);
v_thread_4676_ = v_b_4663_;
goto v___jp_4675_;
}
else
{
lean_object* v___x_4688_; uint8_t v_isShared_4689_; uint8_t v_isSharedCheck_4747_; 
lean_inc_ref(v_stackMap_4670_);
lean_inc_ref(v_funcMap_4669_);
lean_inc_ref(v_stringMap_4668_);
v_isSharedCheck_4747_ = !lean_is_exclusive(v_b_4663_);
if (v_isSharedCheck_4747_ == 0)
{
lean_object* v_unused_4748_; lean_object* v_unused_4749_; lean_object* v_unused_4750_; lean_object* v_unused_4751_; 
v_unused_4748_ = lean_ctor_get(v_b_4663_, 3);
lean_dec(v_unused_4748_);
v_unused_4749_ = lean_ctor_get(v_b_4663_, 2);
lean_dec(v_unused_4749_);
v_unused_4750_ = lean_ctor_get(v_b_4663_, 1);
lean_dec(v_unused_4750_);
v_unused_4751_ = lean_ctor_get(v_b_4663_, 0);
lean_dec(v_unused_4751_);
v___x_4688_ = v_b_4663_;
v_isShared_4689_ = v_isSharedCheck_4747_;
goto v_resetjp_4687_;
}
else
{
lean_dec(v_b_4663_);
v___x_4688_ = lean_box(0);
v_isShared_4689_ = v_isSharedCheck_4747_;
goto v_resetjp_4687_;
}
v_resetjp_4687_:
{
lean_object* v_samples_4690_; lean_object* v_val_4691_; lean_object* v_name_4692_; lean_object* v_processType_4693_; uint8_t v_isMainThread_4694_; lean_object* v_markers_4695_; lean_object* v_stackTable_4696_; lean_object* v_frameTable_4697_; lean_object* v_resourceTable_4698_; lean_object* v_nativeSymbols_4699_; lean_object* v_stringArray_4700_; lean_object* v_funcTable_4701_; lean_object* v___x_4703_; uint8_t v_isShared_4704_; uint8_t v_isSharedCheck_4745_; 
v_samples_4690_ = lean_ctor_get(v_toThread_4667_, 2);
lean_inc_ref(v_samples_4690_);
v_val_4691_ = lean_ctor_get(v___x_4686_, 0);
lean_inc(v_val_4691_);
lean_dec_ref_known(v___x_4686_, 1);
v_name_4692_ = lean_ctor_get(v_toThread_4667_, 0);
v_processType_4693_ = lean_ctor_get(v_toThread_4667_, 1);
v_isMainThread_4694_ = lean_ctor_get_uint8(v_toThread_4667_, sizeof(void*)*10);
v_markers_4695_ = lean_ctor_get(v_toThread_4667_, 3);
v_stackTable_4696_ = lean_ctor_get(v_toThread_4667_, 4);
v_frameTable_4697_ = lean_ctor_get(v_toThread_4667_, 5);
v_resourceTable_4698_ = lean_ctor_get(v_toThread_4667_, 6);
v_nativeSymbols_4699_ = lean_ctor_get(v_toThread_4667_, 7);
v_stringArray_4700_ = lean_ctor_get(v_toThread_4667_, 8);
v_funcTable_4701_ = lean_ctor_get(v_toThread_4667_, 9);
v_isSharedCheck_4745_ = !lean_is_exclusive(v_toThread_4667_);
if (v_isSharedCheck_4745_ == 0)
{
lean_object* v_unused_4746_; 
v_unused_4746_ = lean_ctor_get(v_toThread_4667_, 2);
lean_dec(v_unused_4746_);
v___x_4703_ = v_toThread_4667_;
v_isShared_4704_ = v_isSharedCheck_4745_;
goto v_resetjp_4702_;
}
else
{
lean_inc(v_funcTable_4701_);
lean_inc(v_stringArray_4700_);
lean_inc(v_nativeSymbols_4699_);
lean_inc(v_resourceTable_4698_);
lean_inc(v_frameTable_4697_);
lean_inc(v_stackTable_4696_);
lean_inc(v_markers_4695_);
lean_inc(v_processType_4693_);
lean_inc(v_name_4692_);
lean_dec(v_toThread_4667_);
v___x_4703_ = lean_box(0);
v_isShared_4704_ = v_isSharedCheck_4745_;
goto v_resetjp_4702_;
}
v_resetjp_4702_:
{
lean_object* v_stack_4705_; lean_object* v_time_4706_; lean_object* v_weight_4707_; lean_object* v_threadCPUDelta_4708_; lean_object* v_length_4709_; lean_object* v___x_4711_; uint8_t v_isShared_4712_; uint8_t v_isSharedCheck_4743_; 
v_stack_4705_ = lean_ctor_get(v_samples_4690_, 0);
v_time_4706_ = lean_ctor_get(v_samples_4690_, 1);
v_weight_4707_ = lean_ctor_get(v_samples_4690_, 2);
v_threadCPUDelta_4708_ = lean_ctor_get(v_samples_4690_, 4);
v_length_4709_ = lean_ctor_get(v_samples_4690_, 5);
v_isSharedCheck_4743_ = !lean_is_exclusive(v_samples_4690_);
if (v_isSharedCheck_4743_ == 0)
{
lean_object* v_unused_4744_; 
v_unused_4744_ = lean_ctor_get(v_samples_4690_, 3);
lean_dec(v_unused_4744_);
v___x_4711_ = v_samples_4690_;
v_isShared_4712_ = v_isSharedCheck_4743_;
goto v_resetjp_4710_;
}
else
{
lean_inc(v_length_4709_);
lean_inc(v_threadCPUDelta_4708_);
lean_inc(v_weight_4707_);
lean_inc(v_time_4706_);
lean_inc(v_stack_4705_);
lean_dec(v_samples_4690_);
v___x_4711_ = lean_box(0);
v_isShared_4712_ = v_isSharedCheck_4743_;
goto v_resetjp_4710_;
}
v_resetjp_4710_:
{
lean_object* v___x_4713_; lean_object* v___x_4714_; double v___x_4715_; double v___x_4716_; lean_object* v___x_4717_; lean_object* v___x_4718_; double v___x_4719_; double v___x_4720_; lean_object* v___x_4721_; lean_object* v___x_4722_; lean_object* v___x_4723_; lean_object* v___x_4724_; lean_object* v___x_4725_; lean_object* v___x_4726_; lean_object* v___x_4727_; lean_object* v___x_4728_; lean_object* v___x_4729_; lean_object* v___x_4730_; lean_object* v___x_4731_; lean_object* v___x_4732_; lean_object* v___x_4733_; lean_object* v___x_4735_; 
v___x_4713_ = lean_array_push(v_stack_4705_, v___x_4672_);
v___x_4714_ = lean_array_push(v___x_4713_, v___x_4672_);
v___x_4715_ = lean_float_once(&l_Lean_Firefox_instCoeFloatMilliseconds___lam__0___closed__0, &l_Lean_Firefox_instCoeFloatMilliseconds___lam__0___closed__0_once, _init_l_Lean_Firefox_instCoeFloatMilliseconds___lam__0___closed__0);
v___x_4716_ = lean_float_mul(v_lastTime_4671_, v___x_4715_);
v___x_4717_ = lean_box_float(v___x_4716_);
v___x_4718_ = lean_array_push(v_time_4706_, v___x_4717_);
v___x_4719_ = lean_unbox_float(v_val_4691_);
lean_dec(v_val_4691_);
v___x_4720_ = lean_float_mul(v___x_4719_, v___x_4715_);
v___x_4721_ = lean_box_float(v___x_4720_);
v___x_4722_ = lean_array_push(v___x_4718_, v___x_4721_);
v___x_4723_ = lean_box_float(v___x_4684_);
v___x_4724_ = lean_array_push(v_weight_4707_, v___x_4723_);
v___x_4725_ = lean_box_float(v___x_4684_);
v___x_4726_ = lean_array_push(v___x_4724_, v___x_4725_);
v___x_4727_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___closed__0));
v___x_4728_ = lean_box_float(v___x_4684_);
v___x_4729_ = lean_array_push(v_threadCPUDelta_4708_, v___x_4728_);
v___x_4730_ = lean_box_float(v___x_4684_);
v___x_4731_ = lean_array_push(v___x_4729_, v___x_4730_);
v___x_4732_ = lean_unsigned_to_nat(2u);
v___x_4733_ = lean_nat_add(v_length_4709_, v___x_4732_);
lean_dec(v_length_4709_);
if (v_isShared_4712_ == 0)
{
lean_ctor_set(v___x_4711_, 5, v___x_4733_);
lean_ctor_set(v___x_4711_, 4, v___x_4731_);
lean_ctor_set(v___x_4711_, 3, v___x_4727_);
lean_ctor_set(v___x_4711_, 2, v___x_4726_);
lean_ctor_set(v___x_4711_, 1, v___x_4722_);
lean_ctor_set(v___x_4711_, 0, v___x_4714_);
v___x_4735_ = v___x_4711_;
goto v_reusejp_4734_;
}
else
{
lean_object* v_reuseFailAlloc_4742_; 
v_reuseFailAlloc_4742_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_4742_, 0, v___x_4714_);
lean_ctor_set(v_reuseFailAlloc_4742_, 1, v___x_4722_);
lean_ctor_set(v_reuseFailAlloc_4742_, 2, v___x_4726_);
lean_ctor_set(v_reuseFailAlloc_4742_, 3, v___x_4727_);
lean_ctor_set(v_reuseFailAlloc_4742_, 4, v___x_4731_);
lean_ctor_set(v_reuseFailAlloc_4742_, 5, v___x_4733_);
v___x_4735_ = v_reuseFailAlloc_4742_;
goto v_reusejp_4734_;
}
v_reusejp_4734_:
{
lean_object* v___x_4737_; 
if (v_isShared_4704_ == 0)
{
lean_ctor_set(v___x_4703_, 2, v___x_4735_);
v___x_4737_ = v___x_4703_;
goto v_reusejp_4736_;
}
else
{
lean_object* v_reuseFailAlloc_4741_; 
v_reuseFailAlloc_4741_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_4741_, 0, v_name_4692_);
lean_ctor_set(v_reuseFailAlloc_4741_, 1, v_processType_4693_);
lean_ctor_set(v_reuseFailAlloc_4741_, 2, v___x_4735_);
lean_ctor_set(v_reuseFailAlloc_4741_, 3, v_markers_4695_);
lean_ctor_set(v_reuseFailAlloc_4741_, 4, v_stackTable_4696_);
lean_ctor_set(v_reuseFailAlloc_4741_, 5, v_frameTable_4697_);
lean_ctor_set(v_reuseFailAlloc_4741_, 6, v_resourceTable_4698_);
lean_ctor_set(v_reuseFailAlloc_4741_, 7, v_nativeSymbols_4699_);
lean_ctor_set(v_reuseFailAlloc_4741_, 8, v_stringArray_4700_);
lean_ctor_set(v_reuseFailAlloc_4741_, 9, v_funcTable_4701_);
lean_ctor_set_uint8(v_reuseFailAlloc_4741_, sizeof(void*)*10, v_isMainThread_4694_);
v___x_4737_ = v_reuseFailAlloc_4741_;
goto v_reusejp_4736_;
}
v_reusejp_4736_:
{
lean_object* v___x_4739_; 
if (v_isShared_4689_ == 0)
{
lean_ctor_set(v___x_4688_, 0, v___x_4737_);
v___x_4739_ = v___x_4688_;
goto v_reusejp_4738_;
}
else
{
lean_object* v_reuseFailAlloc_4740_; 
v_reuseFailAlloc_4740_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v_reuseFailAlloc_4740_, 0, v___x_4737_);
lean_ctor_set(v_reuseFailAlloc_4740_, 1, v_stringMap_4668_);
lean_ctor_set(v_reuseFailAlloc_4740_, 2, v_funcMap_4669_);
lean_ctor_set(v_reuseFailAlloc_4740_, 3, v_stackMap_4670_);
lean_ctor_set_float(v_reuseFailAlloc_4740_, sizeof(void*)*4, v_lastTime_4671_);
v___x_4739_ = v_reuseFailAlloc_4740_;
goto v_reusejp_4738_;
}
v_reusejp_4738_:
{
v_thread_4676_ = v___x_4739_;
goto v___jp_4675_;
}
}
}
}
}
}
}
}
v___jp_4675_:
{
lean_object* v___x_4677_; uint8_t v___x_4678_; lean_object* v___x_4679_; 
v___x_4677_ = l_Lean_trace_profiler_output_pp;
v___x_4678_ = l_Lean_Option_get___at___00Lean_Firefox_Profile_export_spec__2(v_opts_4659_, v___x_4677_);
lean_inc(v_a_4674_);
v___x_4679_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace(v___x_4678_, v_thread_4676_, v_a_4674_);
if (lean_obj_tag(v___x_4679_) == 0)
{
lean_object* v_a_4680_; size_t v___x_4681_; size_t v___x_4682_; 
v_a_4680_ = lean_ctor_get(v___x_4679_, 0);
lean_inc(v_a_4680_);
lean_dec_ref_known(v___x_4679_, 1);
v___x_4681_ = ((size_t)1ULL);
v___x_4682_ = lean_usize_add(v_i_4662_, v___x_4681_);
v_i_4662_ = v___x_4682_;
v_b_4663_ = v_a_4680_;
goto _start;
}
else
{
return v___x_4679_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Firefox_Profile_export_spec__3___boxed(lean_object* v_opts_4752_, lean_object* v_as_4753_, lean_object* v_sz_4754_, lean_object* v_i_4755_, lean_object* v_b_4756_, lean_object* v___y_4757_){
_start:
{
size_t v_sz_boxed_4758_; size_t v_i_boxed_4759_; lean_object* v_res_4760_; 
v_sz_boxed_4758_ = lean_unbox_usize(v_sz_4754_);
lean_dec(v_sz_4754_);
v_i_boxed_4759_ = lean_unbox_usize(v_i_4755_);
lean_dec(v_i_4755_);
v_res_4760_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Firefox_Profile_export_spec__3(v_opts_4752_, v_as_4753_, v_sz_boxed_4758_, v_i_boxed_4759_, v_b_4756_);
lean_dec_ref(v_as_4753_);
lean_dec_ref(v_opts_4752_);
return v_res_4760_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__4(void){
_start:
{
lean_object* v___x_4767_; lean_object* v___x_4768_; 
v___x_4767_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__3));
v___x_4768_ = l_Lean_MessageData_ofFormat(v___x_4767_);
return v___x_4768_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__6(void){
_start:
{
lean_object* v___x_4771_; lean_object* v___x_4772_; lean_object* v___x_4773_; 
v___x_4771_ = lean_box(0);
v___x_4772_ = lean_unsigned_to_nat(16u);
v___x_4773_ = lean_mk_array(v___x_4772_, v___x_4771_);
return v___x_4773_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7(void){
_start:
{
lean_object* v___x_4774_; lean_object* v___x_4775_; lean_object* v___x_4776_; 
v___x_4774_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__6, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__6);
v___x_4775_ = lean_unsigned_to_nat(0u);
v___x_4776_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4776_, 0, v___x_4775_);
lean_ctor_set(v___x_4776_, 1, v___x_4774_);
return v___x_4776_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7(lean_object* v_opts_4777_, double v_startTime_4778_, double v___x_4779_, lean_object* v_name_4780_, size_t v_sz_4781_, size_t v_i_4782_, lean_object* v_bs_4783_){
_start:
{
uint8_t v___x_4785_; 
v___x_4785_ = lean_usize_dec_lt(v_i_4782_, v_sz_4781_);
if (v___x_4785_ == 0)
{
lean_object* v___x_4786_; 
lean_dec_ref(v_name_4780_);
v___x_4786_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4786_, 0, v_bs_4783_);
return v___x_4786_;
}
else
{
lean_object* v_v_4787_; lean_object* v_fst_4788_; lean_object* v_snd_4789_; lean_object* v___x_4790_; lean_object* v_bs_x27_4791_; lean_object* v___y_4793_; size_t v___y_4794_; lean_object* v_traces_4795_; uint64_t v___x_4811_; uint64_t v___x_4812_; uint8_t v___x_4813_; lean_object* v___y_4815_; lean_object* v___y_4816_; size_t v___y_4817_; lean_object* v___y_4818_; lean_object* v___y_4830_; lean_object* v___y_4831_; size_t v___y_4832_; lean_object* v___y_4833_; lean_object* v___y_4840_; lean_object* v___y_4841_; lean_object* v___y_4842_; lean_object* v___y_4843_; lean_object* v___y_4844_; size_t v___y_4845_; lean_object* v___y_4846_; lean_object* v___y_4849_; lean_object* v___y_4850_; lean_object* v___y_4851_; lean_object* v___y_4852_; lean_object* v___y_4853_; size_t v___y_4854_; lean_object* v___y_4855_; lean_object* v___y_4858_; 
v_v_4787_ = lean_array_uget_borrowed(v_bs_4783_, v_i_4782_);
v_fst_4788_ = lean_ctor_get(v_v_4787_, 0);
lean_inc(v_fst_4788_);
v_snd_4789_ = lean_ctor_get(v_v_4787_, 1);
lean_inc(v_snd_4789_);
v___x_4790_ = lean_unsigned_to_nat(0u);
v_bs_x27_4791_ = lean_array_uset(v_bs_4783_, v_i_4782_, v___x_4790_);
v___x_4811_ = 0ULL;
v___x_4812_ = lean_unbox_uint64(v_fst_4788_);
v___x_4813_ = lean_uint64_dec_eq(v___x_4812_, v___x_4811_);
if (v___x_4813_ == 0)
{
uint64_t v___x_4888_; lean_object* v___x_4889_; lean_object* v___x_4890_; 
v___x_4888_ = lean_unbox_uint64(v_fst_4788_);
lean_dec(v_fst_4788_);
v___x_4889_ = lean_uint64_to_nat(v___x_4888_);
v___x_4890_ = l_Nat_reprFast(v___x_4889_);
lean_dec(v___x_4889_);
v___y_4858_ = v___x_4890_;
goto v___jp_4857_;
}
else
{
lean_dec(v_fst_4788_);
lean_inc_ref(v_name_4780_);
v___y_4858_ = v_name_4780_;
goto v___jp_4857_;
}
v___jp_4792_:
{
size_t v_sz_4796_; lean_object* v___x_4797_; 
v_sz_4796_ = lean_array_size(v_traces_4795_);
v___x_4797_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Firefox_Profile_export_spec__3(v_opts_4777_, v_traces_4795_, v_sz_4796_, v___y_4794_, v___y_4793_);
lean_dec_ref(v_traces_4795_);
if (lean_obj_tag(v___x_4797_) == 0)
{
lean_object* v_a_4798_; size_t v___x_4799_; size_t v___x_4800_; lean_object* v___x_4801_; 
v_a_4798_ = lean_ctor_get(v___x_4797_, 0);
lean_inc(v_a_4798_);
lean_dec_ref_known(v___x_4797_, 1);
v___x_4799_ = ((size_t)1ULL);
v___x_4800_ = lean_usize_add(v_i_4782_, v___x_4799_);
v___x_4801_ = lean_array_uset(v_bs_x27_4791_, v_i_4782_, v_a_4798_);
v_i_4782_ = v___x_4800_;
v_bs_4783_ = v___x_4801_;
goto _start;
}
else
{
lean_object* v_a_4803_; lean_object* v___x_4805_; uint8_t v_isShared_4806_; uint8_t v_isSharedCheck_4810_; 
lean_dec_ref(v_bs_x27_4791_);
lean_dec_ref(v_name_4780_);
v_a_4803_ = lean_ctor_get(v___x_4797_, 0);
v_isSharedCheck_4810_ = !lean_is_exclusive(v___x_4797_);
if (v_isSharedCheck_4810_ == 0)
{
v___x_4805_ = v___x_4797_;
v_isShared_4806_ = v_isSharedCheck_4810_;
goto v_resetjp_4804_;
}
else
{
lean_inc(v_a_4803_);
lean_dec(v___x_4797_);
v___x_4805_ = lean_box(0);
v_isShared_4806_ = v_isSharedCheck_4810_;
goto v_resetjp_4804_;
}
v_resetjp_4804_:
{
lean_object* v___x_4808_; 
if (v_isShared_4806_ == 0)
{
v___x_4808_ = v___x_4805_;
goto v_reusejp_4807_;
}
else
{
lean_object* v_reuseFailAlloc_4809_; 
v_reuseFailAlloc_4809_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4809_, 0, v_a_4803_);
v___x_4808_ = v_reuseFailAlloc_4809_;
goto v_reusejp_4807_;
}
v_reusejp_4807_:
{
return v___x_4808_;
}
}
}
}
v___jp_4814_:
{
size_t v_sz_4819_; lean_object* v___x_4820_; 
v_sz_4819_ = lean_array_size(v___y_4818_);
v___x_4820_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__4(v_sz_4819_, v___y_4817_, v___y_4818_);
if (v___x_4813_ == 0)
{
v___y_4793_ = v___y_4815_;
v___y_4794_ = v___y_4817_;
v_traces_4795_ = v___x_4820_;
goto v___jp_4792_;
}
else
{
lean_object* v___x_4821_; lean_object* v___x_4822_; lean_object* v___x_4823_; lean_object* v___x_4824_; lean_object* v___x_4825_; lean_object* v___x_4826_; lean_object* v___x_4827_; lean_object* v___x_4828_; 
v___x_4821_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__1));
v___x_4822_ = lean_box(0);
v___x_4823_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__2));
v___x_4824_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_4824_, 0, v___x_4821_);
lean_ctor_set(v___x_4824_, 1, v___x_4822_);
lean_ctor_set(v___x_4824_, 2, v___x_4823_);
lean_ctor_set_float(v___x_4824_, sizeof(void*)*3, v_startTime_4778_);
lean_ctor_set_float(v___x_4824_, sizeof(void*)*3 + 8, v___x_4779_);
lean_ctor_set_uint8(v___x_4824_, sizeof(void*)*3 + 16, v___x_4813_);
v___x_4825_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__4, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__4);
v___x_4826_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_4826_, 0, v___x_4824_);
lean_ctor_set(v___x_4826_, 1, v___x_4825_);
lean_ctor_set(v___x_4826_, 2, v___x_4820_);
v___x_4827_ = lean_mk_empty_array_with_capacity(v___y_4816_);
v___x_4828_ = lean_array_push(v___x_4827_, v___x_4826_);
v___y_4793_ = v___y_4815_;
v___y_4794_ = v___y_4817_;
v_traces_4795_ = v___x_4828_;
goto v___jp_4792_;
}
}
v___jp_4829_:
{
lean_object* v___x_4834_; lean_object* v___x_4835_; uint8_t v___x_4836_; 
v___x_4834_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__5));
v___x_4835_ = lean_array_get_size(v___y_4833_);
v___x_4836_ = lean_nat_dec_lt(v___x_4790_, v___x_4835_);
if (v___x_4836_ == 0)
{
lean_dec_ref(v___y_4833_);
v___y_4815_ = v___y_4830_;
v___y_4816_ = v___y_4831_;
v___y_4817_ = v___y_4832_;
v___y_4818_ = v___x_4834_;
goto v___jp_4814_;
}
else
{
size_t v___x_4837_; lean_object* v___x_4838_; 
v___x_4837_ = lean_usize_of_nat(v___x_4835_);
v___x_4838_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__5(v___y_4833_, v___y_4832_, v___x_4837_, v___x_4834_);
lean_dec_ref(v___y_4833_);
v___y_4815_ = v___y_4830_;
v___y_4816_ = v___y_4831_;
v___y_4817_ = v___y_4832_;
v___y_4818_ = v___x_4838_;
goto v___jp_4814_;
}
}
v___jp_4839_:
{
lean_object* v___x_4847_; 
v___x_4847_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg(v___y_4842_, v___y_4841_, v___y_4844_, v___y_4846_);
lean_dec(v___y_4846_);
lean_dec(v___y_4842_);
v___y_4830_ = v___y_4840_;
v___y_4831_ = v___y_4843_;
v___y_4832_ = v___y_4845_;
v___y_4833_ = v___x_4847_;
goto v___jp_4829_;
}
v___jp_4848_:
{
uint8_t v___x_4856_; 
v___x_4856_ = lean_nat_dec_le(v___y_4855_, v___y_4849_);
if (v___x_4856_ == 0)
{
lean_dec(v___y_4849_);
lean_inc(v___y_4855_);
v___y_4840_ = v___y_4851_;
v___y_4841_ = v___y_4850_;
v___y_4842_ = v___y_4852_;
v___y_4843_ = v___y_4853_;
v___y_4844_ = v___y_4855_;
v___y_4845_ = v___y_4854_;
v___y_4846_ = v___y_4855_;
goto v___jp_4839_;
}
else
{
v___y_4840_ = v___y_4851_;
v___y_4841_ = v___y_4850_;
v___y_4842_ = v___y_4852_;
v___y_4843_ = v___y_4853_;
v___y_4844_ = v___y_4855_;
v___y_4845_ = v___y_4854_;
v___y_4846_ = v___y_4849_;
goto v___jp_4839_;
}
}
v___jp_4857_:
{
lean_object* v___x_4859_; lean_object* v_name_4860_; lean_object* v_processType_4861_; lean_object* v_samples_4862_; lean_object* v_markers_4863_; lean_object* v_stackTable_4864_; lean_object* v_frameTable_4865_; lean_object* v_resourceTable_4866_; lean_object* v_nativeSymbols_4867_; lean_object* v_stringArray_4868_; lean_object* v_funcTable_4869_; lean_object* v___x_4871_; uint8_t v_isShared_4872_; uint8_t v_isSharedCheck_4887_; 
v___x_4859_ = l_Lean_Firefox_Thread_new(v___y_4858_);
v_name_4860_ = lean_ctor_get(v___x_4859_, 0);
v_processType_4861_ = lean_ctor_get(v___x_4859_, 1);
v_samples_4862_ = lean_ctor_get(v___x_4859_, 2);
v_markers_4863_ = lean_ctor_get(v___x_4859_, 3);
v_stackTable_4864_ = lean_ctor_get(v___x_4859_, 4);
v_frameTable_4865_ = lean_ctor_get(v___x_4859_, 5);
v_resourceTable_4866_ = lean_ctor_get(v___x_4859_, 6);
v_nativeSymbols_4867_ = lean_ctor_get(v___x_4859_, 7);
v_stringArray_4868_ = lean_ctor_get(v___x_4859_, 8);
v_funcTable_4869_ = lean_ctor_get(v___x_4859_, 9);
v_isSharedCheck_4887_ = !lean_is_exclusive(v___x_4859_);
if (v_isSharedCheck_4887_ == 0)
{
v___x_4871_ = v___x_4859_;
v_isShared_4872_ = v_isSharedCheck_4887_;
goto v_resetjp_4870_;
}
else
{
lean_inc(v_funcTable_4869_);
lean_inc(v_stringArray_4868_);
lean_inc(v_nativeSymbols_4867_);
lean_inc(v_resourceTable_4866_);
lean_inc(v_frameTable_4865_);
lean_inc(v_stackTable_4864_);
lean_inc(v_markers_4863_);
lean_inc(v_samples_4862_);
lean_inc(v_processType_4861_);
lean_inc(v_name_4860_);
lean_dec(v___x_4859_);
v___x_4871_ = lean_box(0);
v_isShared_4872_ = v_isSharedCheck_4887_;
goto v_resetjp_4870_;
}
v_resetjp_4870_:
{
lean_object* v___x_4874_; 
if (v_isShared_4872_ == 0)
{
v___x_4874_ = v___x_4871_;
goto v_reusejp_4873_;
}
else
{
lean_object* v_reuseFailAlloc_4886_; 
v_reuseFailAlloc_4886_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_4886_, 0, v_name_4860_);
lean_ctor_set(v_reuseFailAlloc_4886_, 1, v_processType_4861_);
lean_ctor_set(v_reuseFailAlloc_4886_, 2, v_samples_4862_);
lean_ctor_set(v_reuseFailAlloc_4886_, 3, v_markers_4863_);
lean_ctor_set(v_reuseFailAlloc_4886_, 4, v_stackTable_4864_);
lean_ctor_set(v_reuseFailAlloc_4886_, 5, v_frameTable_4865_);
lean_ctor_set(v_reuseFailAlloc_4886_, 6, v_resourceTable_4866_);
lean_ctor_set(v_reuseFailAlloc_4886_, 7, v_nativeSymbols_4867_);
lean_ctor_set(v_reuseFailAlloc_4886_, 8, v_stringArray_4868_);
lean_ctor_set(v_reuseFailAlloc_4886_, 9, v_funcTable_4869_);
v___x_4874_ = v_reuseFailAlloc_4886_;
goto v_reusejp_4873_;
}
v_reusejp_4873_:
{
lean_object* v___x_4875_; double v___x_4876_; lean_object* v___x_4877_; size_t v_sz_4878_; size_t v___x_4879_; lean_object* v___x_4880_; lean_object* v___x_4881_; lean_object* v___x_4882_; uint8_t v___x_4883_; 
lean_ctor_set_uint8(v___x_4874_, sizeof(void*)*10, v___x_4813_);
v___x_4875_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7);
v___x_4876_ = lean_float_once(&l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f___closed__0, &l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f___closed__0_once, _init_l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f___closed__0);
v___x_4877_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v___x_4877_, 0, v___x_4874_);
lean_ctor_set(v___x_4877_, 1, v___x_4875_);
lean_ctor_set(v___x_4877_, 2, v___x_4875_);
lean_ctor_set(v___x_4877_, 3, v___x_4875_);
lean_ctor_set_float(v___x_4877_, sizeof(void*)*4, v___x_4876_);
v_sz_4878_ = lean_array_size(v_snd_4789_);
v___x_4879_ = ((size_t)0ULL);
v___x_4880_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__1(v_sz_4878_, v___x_4879_, v_snd_4789_);
v___x_4881_ = lean_unsigned_to_nat(1u);
v___x_4882_ = lean_array_get_size(v___x_4880_);
v___x_4883_ = lean_nat_dec_eq(v___x_4882_, v___x_4790_);
if (v___x_4883_ == 0)
{
lean_object* v___x_4884_; uint8_t v___x_4885_; 
v___x_4884_ = lean_nat_sub(v___x_4882_, v___x_4881_);
v___x_4885_ = lean_nat_dec_le(v___x_4790_, v___x_4884_);
if (v___x_4885_ == 0)
{
lean_inc(v___x_4884_);
v___y_4849_ = v___x_4884_;
v___y_4850_ = v___x_4880_;
v___y_4851_ = v___x_4877_;
v___y_4852_ = v___x_4882_;
v___y_4853_ = v___x_4881_;
v___y_4854_ = v___x_4879_;
v___y_4855_ = v___x_4884_;
goto v___jp_4848_;
}
else
{
v___y_4849_ = v___x_4884_;
v___y_4850_ = v___x_4880_;
v___y_4851_ = v___x_4877_;
v___y_4852_ = v___x_4882_;
v___y_4853_ = v___x_4881_;
v___y_4854_ = v___x_4879_;
v___y_4855_ = v___x_4790_;
goto v___jp_4848_;
}
}
else
{
v___y_4830_ = v___x_4877_;
v___y_4831_ = v___x_4881_;
v___y_4832_ = v___x_4879_;
v___y_4833_ = v___x_4880_;
goto v___jp_4829_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___boxed(lean_object* v_opts_4891_, lean_object* v_startTime_4892_, lean_object* v___x_4893_, lean_object* v_name_4894_, lean_object* v_sz_4895_, lean_object* v_i_4896_, lean_object* v_bs_4897_, lean_object* v___y_4898_){
_start:
{
double v_startTime_boxed_4899_; double v___x_4639__boxed_4900_; size_t v_sz_boxed_4901_; size_t v_i_boxed_4902_; lean_object* v_res_4903_; 
v_startTime_boxed_4899_ = lean_unbox_float(v_startTime_4892_);
lean_dec_ref(v_startTime_4892_);
v___x_4639__boxed_4900_ = lean_unbox_float(v___x_4893_);
lean_dec_ref(v___x_4893_);
v_sz_boxed_4901_ = lean_unbox_usize(v_sz_4895_);
lean_dec(v_sz_4895_);
v_i_boxed_4902_ = lean_unbox_usize(v_i_4896_);
lean_dec(v_i_4896_);
v_res_4903_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7(v_opts_4891_, v_startTime_boxed_4899_, v___x_4639__boxed_4900_, v_name_4894_, v_sz_boxed_4901_, v_i_boxed_4902_, v_bs_4897_);
lean_dec_ref(v_opts_4891_);
return v_res_4903_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2___redArg(uint64_t v_a_4904_, lean_object* v_x_4905_){
_start:
{
if (lean_obj_tag(v_x_4905_) == 0)
{
uint8_t v___x_4906_; 
v___x_4906_ = 0;
return v___x_4906_;
}
else
{
lean_object* v_key_4907_; lean_object* v_tail_4908_; uint64_t v___x_4909_; uint8_t v___x_4910_; 
v_key_4907_ = lean_ctor_get(v_x_4905_, 0);
v_tail_4908_ = lean_ctor_get(v_x_4905_, 2);
v___x_4909_ = lean_unbox_uint64(v_key_4907_);
v___x_4910_ = lean_uint64_dec_eq(v___x_4909_, v_a_4904_);
if (v___x_4910_ == 0)
{
v_x_4905_ = v_tail_4908_;
goto _start;
}
else
{
return v___x_4910_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_a_4912_, lean_object* v_x_4913_){
_start:
{
uint64_t v_a_boxed_4914_; uint8_t v_res_4915_; lean_object* v_r_4916_; 
v_a_boxed_4914_ = lean_unbox_uint64(v_a_4912_);
lean_dec_ref(v_a_4912_);
v_res_4915_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2___redArg(v_a_boxed_4914_, v_x_4913_);
lean_dec(v_x_4913_);
v_r_4916_ = lean_box(v_res_4915_);
return v_r_4916_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___lam__0(lean_object* v_a_4919_, lean_object* v_x_4920_){
_start:
{
lean_object* v___y_4922_; 
if (lean_obj_tag(v_x_4920_) == 0)
{
lean_object* v___x_4925_; 
v___x_4925_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___lam__0___closed__0));
v___y_4922_ = v___x_4925_;
goto v___jp_4921_;
}
else
{
lean_object* v_val_4926_; 
v_val_4926_ = lean_ctor_get(v_x_4920_, 0);
lean_inc(v_val_4926_);
lean_dec_ref_known(v_x_4920_, 1);
v___y_4922_ = v_val_4926_;
goto v___jp_4921_;
}
v___jp_4921_:
{
lean_object* v___x_4923_; lean_object* v___x_4924_; 
v___x_4923_ = lean_array_push(v___y_4922_, v_a_4919_);
v___x_4924_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4924_, 0, v___x_4923_);
return v___x_4924_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg(lean_object* v_a_4927_, uint64_t v_a_4928_, lean_object* v_x_4929_){
_start:
{
if (lean_obj_tag(v_x_4929_) == 0)
{
lean_object* v___x_4930_; lean_object* v___x_4931_; lean_object* v_val_4932_; lean_object* v___x_4933_; lean_object* v___x_4934_; 
v___x_4930_ = lean_box(0);
v___x_4931_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___lam__0(v_a_4927_, v___x_4930_);
v_val_4932_ = lean_ctor_get(v___x_4931_, 0);
lean_inc(v_val_4932_);
lean_dec(v___x_4931_);
v___x_4933_ = lean_box_uint64(v_a_4928_);
v___x_4934_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4934_, 0, v___x_4933_);
lean_ctor_set(v___x_4934_, 1, v_val_4932_);
lean_ctor_set(v___x_4934_, 2, v_x_4929_);
return v___x_4934_;
}
else
{
lean_object* v_key_4935_; lean_object* v_value_4936_; lean_object* v_tail_4937_; lean_object* v___x_4939_; uint8_t v_isShared_4940_; uint8_t v_isSharedCheck_4954_; 
v_key_4935_ = lean_ctor_get(v_x_4929_, 0);
v_value_4936_ = lean_ctor_get(v_x_4929_, 1);
v_tail_4937_ = lean_ctor_get(v_x_4929_, 2);
v_isSharedCheck_4954_ = !lean_is_exclusive(v_x_4929_);
if (v_isSharedCheck_4954_ == 0)
{
v___x_4939_ = v_x_4929_;
v_isShared_4940_ = v_isSharedCheck_4954_;
goto v_resetjp_4938_;
}
else
{
lean_inc(v_tail_4937_);
lean_inc(v_value_4936_);
lean_inc(v_key_4935_);
lean_dec(v_x_4929_);
v___x_4939_ = lean_box(0);
v_isShared_4940_ = v_isSharedCheck_4954_;
goto v_resetjp_4938_;
}
v_resetjp_4938_:
{
uint64_t v___x_4941_; uint8_t v___x_4942_; 
v___x_4941_ = lean_unbox_uint64(v_key_4935_);
v___x_4942_ = lean_uint64_dec_eq(v___x_4941_, v_a_4928_);
if (v___x_4942_ == 0)
{
lean_object* v_tail_4943_; lean_object* v___x_4945_; 
v_tail_4943_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg(v_a_4927_, v_a_4928_, v_tail_4937_);
if (v_isShared_4940_ == 0)
{
lean_ctor_set(v___x_4939_, 2, v_tail_4943_);
v___x_4945_ = v___x_4939_;
goto v_reusejp_4944_;
}
else
{
lean_object* v_reuseFailAlloc_4946_; 
v_reuseFailAlloc_4946_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4946_, 0, v_key_4935_);
lean_ctor_set(v_reuseFailAlloc_4946_, 1, v_value_4936_);
lean_ctor_set(v_reuseFailAlloc_4946_, 2, v_tail_4943_);
v___x_4945_ = v_reuseFailAlloc_4946_;
goto v_reusejp_4944_;
}
v_reusejp_4944_:
{
return v___x_4945_;
}
}
else
{
lean_object* v___x_4947_; lean_object* v___x_4948_; lean_object* v_val_4949_; lean_object* v___x_4950_; lean_object* v___x_4952_; 
lean_dec(v_key_4935_);
v___x_4947_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4947_, 0, v_value_4936_);
v___x_4948_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___lam__0(v_a_4927_, v___x_4947_);
v_val_4949_ = lean_ctor_get(v___x_4948_, 0);
lean_inc(v_val_4949_);
lean_dec(v___x_4948_);
v___x_4950_ = lean_box_uint64(v_a_4928_);
if (v_isShared_4940_ == 0)
{
lean_ctor_set(v___x_4939_, 1, v_val_4949_);
lean_ctor_set(v___x_4939_, 0, v___x_4950_);
v___x_4952_ = v___x_4939_;
goto v_reusejp_4951_;
}
else
{
lean_object* v_reuseFailAlloc_4953_; 
v_reuseFailAlloc_4953_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4953_, 0, v___x_4950_);
lean_ctor_set(v_reuseFailAlloc_4953_, 1, v_val_4949_);
lean_ctor_set(v_reuseFailAlloc_4953_, 2, v_tail_4937_);
v___x_4952_ = v_reuseFailAlloc_4953_;
goto v_reusejp_4951_;
}
v_reusejp_4951_:
{
return v___x_4952_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___boxed(lean_object* v_a_4955_, lean_object* v_a_4956_, lean_object* v_x_4957_){
_start:
{
uint64_t v_a_boxed_4958_; lean_object* v_res_4959_; 
v_a_boxed_4958_ = lean_unbox_uint64(v_a_4956_);
lean_dec_ref(v_a_4956_);
v_res_4959_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg(v_a_4955_, v_a_boxed_4958_, v_x_4957_);
return v_res_4959_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14_spec__18___redArg(lean_object* v_x_4960_, lean_object* v_x_4961_){
_start:
{
if (lean_obj_tag(v_x_4961_) == 0)
{
return v_x_4960_;
}
else
{
lean_object* v_key_4962_; lean_object* v_value_4963_; lean_object* v_tail_4964_; lean_object* v___x_4966_; uint8_t v_isShared_4967_; uint8_t v_isSharedCheck_4988_; 
v_key_4962_ = lean_ctor_get(v_x_4961_, 0);
v_value_4963_ = lean_ctor_get(v_x_4961_, 1);
v_tail_4964_ = lean_ctor_get(v_x_4961_, 2);
v_isSharedCheck_4988_ = !lean_is_exclusive(v_x_4961_);
if (v_isSharedCheck_4988_ == 0)
{
v___x_4966_ = v_x_4961_;
v_isShared_4967_ = v_isSharedCheck_4988_;
goto v_resetjp_4965_;
}
else
{
lean_inc(v_tail_4964_);
lean_inc(v_value_4963_);
lean_inc(v_key_4962_);
lean_dec(v_x_4961_);
v___x_4966_ = lean_box(0);
v_isShared_4967_ = v_isSharedCheck_4988_;
goto v_resetjp_4965_;
}
v_resetjp_4965_:
{
lean_object* v___x_4968_; uint64_t v___x_4969_; uint64_t v___x_4970_; uint64_t v___x_4971_; uint64_t v___x_4972_; uint64_t v_fold_4973_; uint64_t v___x_4974_; uint64_t v___x_4975_; uint64_t v___x_4976_; size_t v___x_4977_; size_t v___x_4978_; size_t v___x_4979_; size_t v___x_4980_; size_t v___x_4981_; lean_object* v___x_4982_; lean_object* v___x_4984_; 
v___x_4968_ = lean_array_get_size(v_x_4960_);
v___x_4969_ = 32ULL;
v___x_4970_ = lean_unbox_uint64(v_key_4962_);
v___x_4971_ = lean_uint64_shift_right(v___x_4970_, v___x_4969_);
v___x_4972_ = lean_unbox_uint64(v_key_4962_);
v_fold_4973_ = lean_uint64_xor(v___x_4972_, v___x_4971_);
v___x_4974_ = 16ULL;
v___x_4975_ = lean_uint64_shift_right(v_fold_4973_, v___x_4974_);
v___x_4976_ = lean_uint64_xor(v_fold_4973_, v___x_4975_);
v___x_4977_ = lean_uint64_to_usize(v___x_4976_);
v___x_4978_ = lean_usize_of_nat(v___x_4968_);
v___x_4979_ = ((size_t)1ULL);
v___x_4980_ = lean_usize_sub(v___x_4978_, v___x_4979_);
v___x_4981_ = lean_usize_land(v___x_4977_, v___x_4980_);
v___x_4982_ = lean_array_uget_borrowed(v_x_4960_, v___x_4981_);
lean_inc(v___x_4982_);
if (v_isShared_4967_ == 0)
{
lean_ctor_set(v___x_4966_, 2, v___x_4982_);
v___x_4984_ = v___x_4966_;
goto v_reusejp_4983_;
}
else
{
lean_object* v_reuseFailAlloc_4987_; 
v_reuseFailAlloc_4987_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4987_, 0, v_key_4962_);
lean_ctor_set(v_reuseFailAlloc_4987_, 1, v_value_4963_);
lean_ctor_set(v_reuseFailAlloc_4987_, 2, v___x_4982_);
v___x_4984_ = v_reuseFailAlloc_4987_;
goto v_reusejp_4983_;
}
v_reusejp_4983_:
{
lean_object* v___x_4985_; 
v___x_4985_ = lean_array_uset(v_x_4960_, v___x_4981_, v___x_4984_);
v_x_4960_ = v___x_4985_;
v_x_4961_ = v_tail_4964_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14___redArg(lean_object* v_i_4989_, lean_object* v_source_4990_, lean_object* v_target_4991_){
_start:
{
lean_object* v___x_4992_; uint8_t v___x_4993_; 
v___x_4992_ = lean_array_get_size(v_source_4990_);
v___x_4993_ = lean_nat_dec_lt(v_i_4989_, v___x_4992_);
if (v___x_4993_ == 0)
{
lean_dec_ref(v_source_4990_);
lean_dec(v_i_4989_);
return v_target_4991_;
}
else
{
lean_object* v_es_4994_; lean_object* v___x_4995_; lean_object* v_source_4996_; lean_object* v_target_4997_; lean_object* v___x_4998_; lean_object* v___x_4999_; 
v_es_4994_ = lean_array_fget(v_source_4990_, v_i_4989_);
v___x_4995_ = lean_box(0);
v_source_4996_ = lean_array_fset(v_source_4990_, v_i_4989_, v___x_4995_);
v_target_4997_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14_spec__18___redArg(v_target_4991_, v_es_4994_);
v___x_4998_ = lean_unsigned_to_nat(1u);
v___x_4999_ = lean_nat_add(v_i_4989_, v___x_4998_);
lean_dec(v_i_4989_);
v_i_4989_ = v___x_4999_;
v_source_4990_ = v_source_4996_;
v_target_4991_ = v_target_4997_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3___redArg(lean_object* v_data_5001_){
_start:
{
lean_object* v___x_5002_; lean_object* v___x_5003_; lean_object* v_nbuckets_5004_; lean_object* v___x_5005_; lean_object* v___x_5006_; lean_object* v___x_5007_; lean_object* v___x_5008_; lean_object* v___x_5009_; 
v___x_5002_ = lean_array_get_size(v_data_5001_);
v___x_5003_ = lean_unsigned_to_nat(2u);
v_nbuckets_5004_ = lean_nat_mul(v___x_5002_, v___x_5003_);
v___x_5005_ = lean_unsigned_to_nat(0u);
v___x_5006_ = lean_box(0);
v___x_5007_ = lean_mk_array(v_nbuckets_5004_, v___x_5006_);
v___x_5008_ = lean_array_propagate_mark(v_data_5001_, v___x_5007_);
v___x_5009_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14___redArg(v___x_5005_, v_data_5001_, v___x_5008_);
return v___x_5009_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0___redArg(lean_object* v_a_5010_, lean_object* v_m_5011_, uint64_t v_a_5012_){
_start:
{
lean_object* v_size_5013_; lean_object* v_buckets_5014_; lean_object* v___x_5016_; uint8_t v_isShared_5017_; uint8_t v_isSharedCheck_5064_; 
v_size_5013_ = lean_ctor_get(v_m_5011_, 0);
v_buckets_5014_ = lean_ctor_get(v_m_5011_, 1);
v_isSharedCheck_5064_ = !lean_is_exclusive(v_m_5011_);
if (v_isSharedCheck_5064_ == 0)
{
v___x_5016_ = v_m_5011_;
v_isShared_5017_ = v_isSharedCheck_5064_;
goto v_resetjp_5015_;
}
else
{
lean_inc(v_buckets_5014_);
lean_inc(v_size_5013_);
lean_dec(v_m_5011_);
v___x_5016_ = lean_box(0);
v_isShared_5017_ = v_isSharedCheck_5064_;
goto v_resetjp_5015_;
}
v_resetjp_5015_:
{
lean_object* v___x_5018_; uint64_t v___x_5019_; uint64_t v___x_5020_; uint64_t v_fold_5021_; uint64_t v___x_5022_; uint64_t v___x_5023_; uint64_t v___x_5024_; size_t v___x_5025_; size_t v___x_5026_; size_t v___x_5027_; size_t v___x_5028_; size_t v___x_5029_; lean_object* v_bkt_5030_; uint8_t v___x_5031_; 
v___x_5018_ = lean_array_get_size(v_buckets_5014_);
v___x_5019_ = 32ULL;
v___x_5020_ = lean_uint64_shift_right(v_a_5012_, v___x_5019_);
v_fold_5021_ = lean_uint64_xor(v_a_5012_, v___x_5020_);
v___x_5022_ = 16ULL;
v___x_5023_ = lean_uint64_shift_right(v_fold_5021_, v___x_5022_);
v___x_5024_ = lean_uint64_xor(v_fold_5021_, v___x_5023_);
v___x_5025_ = lean_uint64_to_usize(v___x_5024_);
v___x_5026_ = lean_usize_of_nat(v___x_5018_);
v___x_5027_ = ((size_t)1ULL);
v___x_5028_ = lean_usize_sub(v___x_5026_, v___x_5027_);
v___x_5029_ = lean_usize_land(v___x_5025_, v___x_5028_);
v_bkt_5030_ = lean_array_uget_borrowed(v_buckets_5014_, v___x_5029_);
v___x_5031_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2___redArg(v_a_5012_, v_bkt_5030_);
if (v___x_5031_ == 0)
{
lean_object* v___x_5032_; lean_object* v___x_5033_; lean_object* v___x_5034_; lean_object* v_size_x27_5035_; lean_object* v___x_5036_; lean_object* v___x_5037_; lean_object* v_buckets_x27_5038_; lean_object* v___x_5039_; lean_object* v___x_5040_; lean_object* v___x_5041_; lean_object* v___x_5042_; lean_object* v___x_5043_; uint8_t v___x_5044_; 
v___x_5032_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___lam__0___closed__0));
v___x_5033_ = lean_array_push(v___x_5032_, v_a_5010_);
v___x_5034_ = lean_unsigned_to_nat(1u);
v_size_x27_5035_ = lean_nat_add(v_size_5013_, v___x_5034_);
lean_dec(v_size_5013_);
v___x_5036_ = lean_box_uint64(v_a_5012_);
lean_inc(v_bkt_5030_);
v___x_5037_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5037_, 0, v___x_5036_);
lean_ctor_set(v___x_5037_, 1, v___x_5033_);
lean_ctor_set(v___x_5037_, 2, v_bkt_5030_);
v_buckets_x27_5038_ = lean_array_uset(v_buckets_5014_, v___x_5029_, v___x_5037_);
v___x_5039_ = lean_unsigned_to_nat(4u);
v___x_5040_ = lean_nat_mul(v_size_x27_5035_, v___x_5039_);
v___x_5041_ = lean_unsigned_to_nat(3u);
v___x_5042_ = lean_nat_div(v___x_5040_, v___x_5041_);
lean_dec(v___x_5040_);
v___x_5043_ = lean_array_get_size(v_buckets_x27_5038_);
v___x_5044_ = lean_nat_dec_le(v___x_5042_, v___x_5043_);
lean_dec(v___x_5042_);
if (v___x_5044_ == 0)
{
lean_object* v_val_5045_; lean_object* v___x_5047_; 
v_val_5045_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3___redArg(v_buckets_x27_5038_);
if (v_isShared_5017_ == 0)
{
lean_ctor_set(v___x_5016_, 1, v_val_5045_);
lean_ctor_set(v___x_5016_, 0, v_size_x27_5035_);
v___x_5047_ = v___x_5016_;
goto v_reusejp_5046_;
}
else
{
lean_object* v_reuseFailAlloc_5048_; 
v_reuseFailAlloc_5048_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5048_, 0, v_size_x27_5035_);
lean_ctor_set(v_reuseFailAlloc_5048_, 1, v_val_5045_);
v___x_5047_ = v_reuseFailAlloc_5048_;
goto v_reusejp_5046_;
}
v_reusejp_5046_:
{
return v___x_5047_;
}
}
else
{
lean_object* v___x_5050_; 
if (v_isShared_5017_ == 0)
{
lean_ctor_set(v___x_5016_, 1, v_buckets_x27_5038_);
lean_ctor_set(v___x_5016_, 0, v_size_x27_5035_);
v___x_5050_ = v___x_5016_;
goto v_reusejp_5049_;
}
else
{
lean_object* v_reuseFailAlloc_5051_; 
v_reuseFailAlloc_5051_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5051_, 0, v_size_x27_5035_);
lean_ctor_set(v_reuseFailAlloc_5051_, 1, v_buckets_x27_5038_);
v___x_5050_ = v_reuseFailAlloc_5051_;
goto v_reusejp_5049_;
}
v_reusejp_5049_:
{
return v___x_5050_;
}
}
}
else
{
lean_object* v___x_5052_; lean_object* v_buckets_x27_5053_; lean_object* v_bkt_x27_5054_; lean_object* v___y_5056_; uint8_t v___x_5061_; 
lean_inc(v_bkt_5030_);
v___x_5052_ = lean_box(0);
v_buckets_x27_5053_ = lean_array_uset(v_buckets_5014_, v___x_5029_, v___x_5052_);
v_bkt_x27_5054_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg(v_a_5010_, v_a_5012_, v_bkt_5030_);
v___x_5061_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2___redArg(v_a_5012_, v_bkt_x27_5054_);
if (v___x_5061_ == 0)
{
lean_object* v___x_5062_; lean_object* v___x_5063_; 
v___x_5062_ = lean_unsigned_to_nat(1u);
v___x_5063_ = lean_nat_sub(v_size_5013_, v___x_5062_);
lean_dec(v_size_5013_);
v___y_5056_ = v___x_5063_;
goto v___jp_5055_;
}
else
{
v___y_5056_ = v_size_5013_;
goto v___jp_5055_;
}
v___jp_5055_:
{
lean_object* v___x_5057_; lean_object* v___x_5059_; 
v___x_5057_ = lean_array_uset(v_buckets_x27_5053_, v___x_5029_, v_bkt_x27_5054_);
if (v_isShared_5017_ == 0)
{
lean_ctor_set(v___x_5016_, 1, v___x_5057_);
lean_ctor_set(v___x_5016_, 0, v___y_5056_);
v___x_5059_ = v___x_5016_;
goto v_reusejp_5058_;
}
else
{
lean_object* v_reuseFailAlloc_5060_; 
v_reuseFailAlloc_5060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5060_, 0, v___y_5056_);
lean_ctor_set(v_reuseFailAlloc_5060_, 1, v___x_5057_);
v___x_5059_ = v_reuseFailAlloc_5060_;
goto v_reusejp_5058_;
}
v_reusejp_5058_:
{
return v___x_5059_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0___redArg___boxed(lean_object* v_a_5065_, lean_object* v_m_5066_, lean_object* v_a_5067_){
_start:
{
uint64_t v_a_boxed_5068_; lean_object* v_res_5069_; 
v_a_boxed_5068_ = lean_unbox_uint64(v_a_5067_);
lean_dec_ref(v_a_5067_);
v_res_5069_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0___redArg(v_a_5065_, v_m_5066_, v_a_boxed_5068_);
return v_res_5069_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1___redArg(lean_object* v_key_5070_, lean_object* v_as_5071_, size_t v_sz_5072_, size_t v_i_5073_, lean_object* v_b_5074_){
_start:
{
uint8_t v___x_5075_; 
v___x_5075_ = lean_usize_dec_lt(v_i_5073_, v_sz_5072_);
if (v___x_5075_ == 0)
{
lean_dec_ref(v_key_5070_);
return v_b_5074_;
}
else
{
lean_object* v_a_5076_; lean_object* v___x_5077_; uint64_t v___x_5078_; lean_object* v___x_5079_; size_t v___x_5080_; size_t v___x_5081_; 
v_a_5076_ = lean_array_uget_borrowed(v_as_5071_, v_i_5073_);
lean_inc_ref(v_key_5070_);
lean_inc_n(v_a_5076_, 2);
v___x_5077_ = lean_apply_1(v_key_5070_, v_a_5076_);
v___x_5078_ = lean_unbox_uint64(v___x_5077_);
lean_dec_ref(v___x_5077_);
v___x_5079_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0___redArg(v_a_5076_, v_b_5074_, v___x_5078_);
v___x_5080_ = ((size_t)1ULL);
v___x_5081_ = lean_usize_add(v_i_5073_, v___x_5080_);
v_i_5073_ = v___x_5081_;
v_b_5074_ = v___x_5079_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1___redArg___boxed(lean_object* v_key_5083_, lean_object* v_as_5084_, lean_object* v_sz_5085_, lean_object* v_i_5086_, lean_object* v_b_5087_){
_start:
{
size_t v_sz_boxed_5088_; size_t v_i_boxed_5089_; lean_object* v_res_5090_; 
v_sz_boxed_5088_ = lean_unbox_usize(v_sz_5085_);
lean_dec(v_sz_5085_);
v_i_boxed_5089_ = lean_unbox_usize(v_i_5086_);
lean_dec(v_i_5086_);
v_res_5090_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1___redArg(v_key_5083_, v_as_5084_, v_sz_boxed_5088_, v_i_boxed_5089_, v_b_5087_);
lean_dec_ref(v_as_5084_);
return v_res_5090_;
}
}
static lean_object* _init_l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_5091_; lean_object* v___x_5092_; lean_object* v___x_5093_; 
v___x_5091_ = lean_box(0);
v___x_5092_ = lean_unsigned_to_nat(16u);
v___x_5093_ = lean_mk_array(v___x_5092_, v___x_5091_);
return v___x_5093_;
}
}
static lean_object* _init_l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_5094_; lean_object* v___x_5095_; lean_object* v_groups_5096_; 
v___x_5094_ = lean_obj_once(&l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__0, &l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__0_once, _init_l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__0);
v___x_5095_ = lean_unsigned_to_nat(0u);
v_groups_5096_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_groups_5096_, 0, v___x_5095_);
lean_ctor_set(v_groups_5096_, 1, v___x_5094_);
return v_groups_5096_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg(lean_object* v_key_5097_, lean_object* v_xs_5098_){
_start:
{
lean_object* v_groups_5099_; size_t v_sz_5100_; size_t v___x_5101_; lean_object* v___x_5102_; 
v_groups_5099_ = lean_obj_once(&l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__1, &l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__1_once, _init_l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__1);
v_sz_5100_ = lean_array_size(v_xs_5098_);
v___x_5101_ = ((size_t)0ULL);
v___x_5102_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1___redArg(v_key_5097_, v_xs_5098_, v_sz_5100_, v___x_5101_, v_groups_5099_);
return v___x_5102_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___boxed(lean_object* v_key_5103_, lean_object* v_xs_5104_){
_start:
{
lean_object* v_res_5105_; 
v_res_5105_ = l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg(v_key_5103_, v_xs_5104_);
lean_dec_ref(v_xs_5104_);
return v_res_5105_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg___lam__0(lean_object* v_x_5106_, lean_object* v_x_5107_){
_start:
{
lean_object* v_fst_5108_; lean_object* v_fst_5109_; uint64_t v___x_5110_; uint64_t v___x_5111_; uint8_t v___x_5112_; 
v_fst_5108_ = lean_ctor_get(v_x_5106_, 0);
v_fst_5109_ = lean_ctor_get(v_x_5107_, 0);
v___x_5110_ = lean_unbox_uint64(v_fst_5108_);
v___x_5111_ = lean_unbox_uint64(v_fst_5109_);
v___x_5112_ = lean_uint64_dec_lt(v___x_5110_, v___x_5111_);
return v___x_5112_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg___lam__0___boxed(lean_object* v_x_5113_, lean_object* v_x_5114_){
_start:
{
uint8_t v_res_5115_; lean_object* v_r_5116_; 
v_res_5115_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg___lam__0(v_x_5113_, v_x_5114_);
lean_dec_ref(v_x_5114_);
lean_dec_ref(v_x_5113_);
v_r_5116_ = lean_box(v_res_5115_);
return v_r_5116_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9_spec__12___redArg(lean_object* v_hi_5117_, lean_object* v_pivot_5118_, lean_object* v_as_5119_, lean_object* v_i_5120_, lean_object* v_k_5121_){
_start:
{
uint8_t v___x_5122_; 
v___x_5122_ = lean_nat_dec_lt(v_k_5121_, v_hi_5117_);
if (v___x_5122_ == 0)
{
lean_object* v___x_5123_; lean_object* v___x_5124_; 
lean_dec(v_k_5121_);
v___x_5123_ = lean_array_fswap(v_as_5119_, v_i_5120_, v_hi_5117_);
v___x_5124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5124_, 0, v_i_5120_);
lean_ctor_set(v___x_5124_, 1, v___x_5123_);
return v___x_5124_;
}
else
{
lean_object* v___x_5125_; lean_object* v_fst_5126_; lean_object* v_fst_5127_; uint64_t v___x_5128_; uint64_t v___x_5129_; uint8_t v___x_5130_; 
v___x_5125_ = lean_array_fget_borrowed(v_as_5119_, v_k_5121_);
v_fst_5126_ = lean_ctor_get(v___x_5125_, 0);
v_fst_5127_ = lean_ctor_get(v_pivot_5118_, 0);
v___x_5128_ = lean_unbox_uint64(v_fst_5126_);
v___x_5129_ = lean_unbox_uint64(v_fst_5127_);
v___x_5130_ = lean_uint64_dec_lt(v___x_5128_, v___x_5129_);
if (v___x_5130_ == 0)
{
lean_object* v___x_5131_; lean_object* v___x_5132_; 
v___x_5131_ = lean_unsigned_to_nat(1u);
v___x_5132_ = lean_nat_add(v_k_5121_, v___x_5131_);
lean_dec(v_k_5121_);
v_k_5121_ = v___x_5132_;
goto _start;
}
else
{
lean_object* v___x_5134_; lean_object* v___x_5135_; lean_object* v___x_5136_; lean_object* v___x_5137_; 
v___x_5134_ = lean_array_fswap(v_as_5119_, v_i_5120_, v_k_5121_);
v___x_5135_ = lean_unsigned_to_nat(1u);
v___x_5136_ = lean_nat_add(v_i_5120_, v___x_5135_);
lean_dec(v_i_5120_);
v___x_5137_ = lean_nat_add(v_k_5121_, v___x_5135_);
lean_dec(v_k_5121_);
v_as_5119_ = v___x_5134_;
v_i_5120_ = v___x_5136_;
v_k_5121_ = v___x_5137_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9_spec__12___redArg___boxed(lean_object* v_hi_5139_, lean_object* v_pivot_5140_, lean_object* v_as_5141_, lean_object* v_i_5142_, lean_object* v_k_5143_){
_start:
{
lean_object* v_res_5144_; 
v_res_5144_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9_spec__12___redArg(v_hi_5139_, v_pivot_5140_, v_as_5141_, v_i_5142_, v_k_5143_);
lean_dec_ref(v_pivot_5140_);
lean_dec(v_hi_5139_);
return v_res_5144_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg(lean_object* v_n_5145_, lean_object* v_as_5146_, lean_object* v_lo_5147_, lean_object* v_hi_5148_){
_start:
{
lean_object* v___y_5150_; uint8_t v___x_5160_; 
v___x_5160_ = lean_nat_dec_lt(v_lo_5147_, v_hi_5148_);
if (v___x_5160_ == 0)
{
lean_dec(v_lo_5147_);
return v_as_5146_;
}
else
{
lean_object* v___x_5161_; lean_object* v___x_5162_; lean_object* v_mid_5163_; lean_object* v___y_5165_; lean_object* v___y_5171_; lean_object* v___x_5176_; lean_object* v___x_5177_; uint8_t v___x_5178_; 
v___x_5161_ = lean_nat_add(v_lo_5147_, v_hi_5148_);
v___x_5162_ = lean_unsigned_to_nat(1u);
v_mid_5163_ = lean_nat_shiftr(v___x_5161_, v___x_5162_);
lean_dec(v___x_5161_);
v___x_5176_ = lean_array_fget_borrowed(v_as_5146_, v_mid_5163_);
v___x_5177_ = lean_array_fget_borrowed(v_as_5146_, v_lo_5147_);
v___x_5178_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg___lam__0(v___x_5176_, v___x_5177_);
if (v___x_5178_ == 0)
{
v___y_5171_ = v_as_5146_;
goto v___jp_5170_;
}
else
{
lean_object* v___x_5179_; 
v___x_5179_ = lean_array_fswap(v_as_5146_, v_lo_5147_, v_mid_5163_);
v___y_5171_ = v___x_5179_;
goto v___jp_5170_;
}
v___jp_5164_:
{
lean_object* v___x_5166_; lean_object* v___x_5167_; uint8_t v___x_5168_; 
v___x_5166_ = lean_array_fget_borrowed(v___y_5165_, v_mid_5163_);
v___x_5167_ = lean_array_fget_borrowed(v___y_5165_, v_hi_5148_);
v___x_5168_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg___lam__0(v___x_5166_, v___x_5167_);
if (v___x_5168_ == 0)
{
lean_dec(v_mid_5163_);
v___y_5150_ = v___y_5165_;
goto v___jp_5149_;
}
else
{
lean_object* v___x_5169_; 
v___x_5169_ = lean_array_fswap(v___y_5165_, v_mid_5163_, v_hi_5148_);
lean_dec(v_mid_5163_);
v___y_5150_ = v___x_5169_;
goto v___jp_5149_;
}
}
v___jp_5170_:
{
lean_object* v___x_5172_; lean_object* v___x_5173_; uint8_t v___x_5174_; 
v___x_5172_ = lean_array_fget_borrowed(v___y_5171_, v_hi_5148_);
v___x_5173_ = lean_array_fget_borrowed(v___y_5171_, v_lo_5147_);
v___x_5174_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg___lam__0(v___x_5172_, v___x_5173_);
if (v___x_5174_ == 0)
{
v___y_5165_ = v___y_5171_;
goto v___jp_5164_;
}
else
{
lean_object* v___x_5175_; 
v___x_5175_ = lean_array_fswap(v___y_5171_, v_lo_5147_, v_hi_5148_);
v___y_5165_ = v___x_5175_;
goto v___jp_5164_;
}
}
}
v___jp_5149_:
{
lean_object* v_pivot_5151_; lean_object* v___x_5152_; lean_object* v_fst_5153_; lean_object* v_snd_5154_; uint8_t v___x_5155_; 
v_pivot_5151_ = lean_array_fget(v___y_5150_, v_hi_5148_);
lean_inc_n(v_lo_5147_, 2);
v___x_5152_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9_spec__12___redArg(v_hi_5148_, v_pivot_5151_, v___y_5150_, v_lo_5147_, v_lo_5147_);
lean_dec(v_pivot_5151_);
v_fst_5153_ = lean_ctor_get(v___x_5152_, 0);
lean_inc(v_fst_5153_);
v_snd_5154_ = lean_ctor_get(v___x_5152_, 1);
lean_inc(v_snd_5154_);
lean_dec_ref(v___x_5152_);
v___x_5155_ = lean_nat_dec_le(v_hi_5148_, v_fst_5153_);
if (v___x_5155_ == 0)
{
lean_object* v___x_5156_; lean_object* v___x_5157_; lean_object* v___x_5158_; 
v___x_5156_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg(v_n_5145_, v_snd_5154_, v_lo_5147_, v_fst_5153_);
v___x_5157_ = lean_unsigned_to_nat(1u);
v___x_5158_ = lean_nat_add(v_fst_5153_, v___x_5157_);
lean_dec(v_fst_5153_);
v_as_5146_ = v___x_5156_;
v_lo_5147_ = v___x_5158_;
goto _start;
}
else
{
lean_dec(v_fst_5153_);
lean_dec(v_lo_5147_);
return v_snd_5154_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg___boxed(lean_object* v_n_5180_, lean_object* v_as_5181_, lean_object* v_lo_5182_, lean_object* v_hi_5183_){
_start:
{
lean_object* v_res_5184_; 
v_res_5184_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg(v_n_5180_, v_as_5181_, v_lo_5182_, v_hi_5183_);
lean_dec(v_hi_5183_);
lean_dec(v_n_5180_);
return v_res_5184_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Firefox_Profile_export_spec__10(lean_object* v_x_5185_, lean_object* v_x_5186_){
_start:
{
if (lean_obj_tag(v_x_5186_) == 0)
{
return v_x_5185_;
}
else
{
lean_object* v_key_5187_; lean_object* v_value_5188_; lean_object* v_tail_5189_; lean_object* v___x_5190_; lean_object* v___x_5191_; 
v_key_5187_ = lean_ctor_get(v_x_5186_, 0);
v_value_5188_ = lean_ctor_get(v_x_5186_, 1);
v_tail_5189_ = lean_ctor_get(v_x_5186_, 2);
lean_inc(v_value_5188_);
lean_inc(v_key_5187_);
v___x_5190_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5190_, 0, v_key_5187_);
lean_ctor_set(v___x_5190_, 1, v_value_5188_);
v___x_5191_ = lean_array_push(v_x_5185_, v___x_5190_);
v_x_5185_ = v___x_5191_;
v_x_5186_ = v_tail_5189_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Firefox_Profile_export_spec__10___boxed(lean_object* v_x_5193_, lean_object* v_x_5194_){
_start:
{
lean_object* v_res_5195_; 
v_res_5195_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Firefox_Profile_export_spec__10(v_x_5193_, v_x_5194_);
lean_dec(v_x_5194_);
return v_res_5195_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__11(lean_object* v_as_5196_, size_t v_i_5197_, size_t v_stop_5198_, lean_object* v_b_5199_){
_start:
{
uint8_t v___x_5200_; 
v___x_5200_ = lean_usize_dec_eq(v_i_5197_, v_stop_5198_);
if (v___x_5200_ == 0)
{
lean_object* v___x_5201_; lean_object* v___x_5202_; size_t v___x_5203_; size_t v___x_5204_; 
v___x_5201_ = lean_array_uget_borrowed(v_as_5196_, v_i_5197_);
v___x_5202_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Firefox_Profile_export_spec__10(v_b_5199_, v___x_5201_);
v___x_5203_ = ((size_t)1ULL);
v___x_5204_ = lean_usize_add(v_i_5197_, v___x_5203_);
v_i_5197_ = v___x_5204_;
v_b_5199_ = v___x_5202_;
goto _start;
}
else
{
return v_b_5199_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__11___boxed(lean_object* v_as_5206_, lean_object* v_i_5207_, lean_object* v_stop_5208_, lean_object* v_b_5209_){
_start:
{
size_t v_i_boxed_5210_; size_t v_stop_boxed_5211_; lean_object* v_res_5212_; 
v_i_boxed_5210_ = lean_unbox_usize(v_i_5207_);
lean_dec(v_i_5207_);
v_stop_boxed_5211_ = lean_unbox_usize(v_stop_5208_);
lean_dec(v_stop_5208_);
v_res_5212_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__11(v_as_5206_, v_i_boxed_5210_, v_stop_boxed_5211_, v_b_5209_);
lean_dec_ref(v_as_5206_);
return v_res_5212_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__8(size_t v_sz_5213_, size_t v_i_5214_, lean_object* v_bs_5215_){
_start:
{
uint8_t v___x_5216_; 
v___x_5216_ = lean_usize_dec_lt(v_i_5214_, v_sz_5213_);
if (v___x_5216_ == 0)
{
return v_bs_5215_;
}
else
{
lean_object* v_v_5217_; lean_object* v_toThread_5218_; lean_object* v___x_5219_; lean_object* v_bs_x27_5220_; size_t v___x_5221_; size_t v___x_5222_; lean_object* v___x_5223_; 
v_v_5217_ = lean_array_uget_borrowed(v_bs_5215_, v_i_5214_);
v_toThread_5218_ = lean_ctor_get(v_v_5217_, 0);
lean_inc_ref(v_toThread_5218_);
v___x_5219_ = lean_unsigned_to_nat(0u);
v_bs_x27_5220_ = lean_array_uset(v_bs_5215_, v_i_5214_, v___x_5219_);
v___x_5221_ = ((size_t)1ULL);
v___x_5222_ = lean_usize_add(v_i_5214_, v___x_5221_);
v___x_5223_ = lean_array_uset(v_bs_x27_5220_, v_i_5214_, v_toThread_5218_);
v_i_5214_ = v___x_5222_;
v_bs_5215_ = v___x_5223_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__8___boxed(lean_object* v_sz_5225_, lean_object* v_i_5226_, lean_object* v_bs_5227_){
_start:
{
size_t v_sz_boxed_5228_; size_t v_i_boxed_5229_; lean_object* v_res_5230_; 
v_sz_boxed_5228_ = lean_unbox_usize(v_sz_5225_);
lean_dec(v_sz_5225_);
v_i_boxed_5229_ = lean_unbox_usize(v_i_5226_);
lean_dec(v_i_5226_);
v_res_5230_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__8(v_sz_boxed_5228_, v_i_boxed_5229_, v_bs_5227_);
return v_res_5230_;
}
}
static double _init_l_Lean_Firefox_Profile_export___closed__1(void){
_start:
{
lean_object* v___x_5232_; double v___x_5233_; 
v___x_5232_ = lean_unsigned_to_nat(1000000000u);
v___x_5233_ = lean_float_of_nat(v___x_5232_);
return v___x_5233_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_Profile_export(lean_object* v_name_5240_, double v_startTime_5241_, lean_object* v_traceStates_5242_, lean_object* v_opts_5243_){
_start:
{
lean_object* v___f_5245_; lean_object* v_tids_5246_; lean_object* v___x_5247_; lean_object* v_size_5248_; lean_object* v_buckets_5249_; double v___x_5250_; double v___x_5251_; double v___x_5252_; lean_object* v___y_5254_; lean_object* v___y_5255_; lean_object* v___y_5256_; lean_object* v___y_5290_; lean_object* v___y_5291_; lean_object* v___y_5292_; lean_object* v___y_5293_; lean_object* v___y_5294_; lean_object* v___y_5295_; lean_object* v___y_5298_; lean_object* v___y_5299_; lean_object* v___y_5300_; lean_object* v___y_5301_; lean_object* v___y_5302_; lean_object* v___y_5303_; lean_object* v___y_5306_; lean_object* v___x_5313_; lean_object* v___x_5314_; lean_object* v___x_5315_; uint8_t v___x_5316_; 
v___f_5245_ = ((lean_object*)(l_Lean_Firefox_Profile_export___closed__0));
v_tids_5246_ = l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg(v___f_5245_, v_traceStates_5242_);
v___x_5247_ = lean_io_mono_nanos_now();
v_size_5248_ = lean_ctor_get(v_tids_5246_, 0);
lean_inc(v_size_5248_);
v_buckets_5249_ = lean_ctor_get(v_tids_5246_, 1);
lean_inc_ref(v_buckets_5249_);
lean_dec_ref(v_tids_5246_);
v___x_5250_ = lean_float_of_nat(v___x_5247_);
v___x_5251_ = lean_float_once(&l_Lean_Firefox_Profile_export___closed__1, &l_Lean_Firefox_Profile_export___closed__1_once, _init_l_Lean_Firefox_Profile_export___closed__1);
v___x_5252_ = lean_float_div(v___x_5250_, v___x_5251_);
v___x_5313_ = lean_mk_empty_array_with_capacity(v_size_5248_);
lean_dec(v_size_5248_);
v___x_5314_ = lean_unsigned_to_nat(0u);
v___x_5315_ = lean_array_get_size(v_buckets_5249_);
v___x_5316_ = lean_nat_dec_lt(v___x_5314_, v___x_5315_);
if (v___x_5316_ == 0)
{
lean_dec_ref(v_buckets_5249_);
v___y_5306_ = v___x_5313_;
goto v___jp_5305_;
}
else
{
size_t v___x_5317_; size_t v___x_5318_; lean_object* v___x_5319_; 
v___x_5317_ = ((size_t)0ULL);
v___x_5318_ = lean_usize_of_nat(v___x_5315_);
v___x_5319_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__11(v_buckets_5249_, v___x_5317_, v___x_5318_, v___x_5313_);
lean_dec_ref(v_buckets_5249_);
v___y_5306_ = v___x_5319_;
goto v___jp_5305_;
}
v___jp_5253_:
{
size_t v_sz_5257_; size_t v___x_5258_; lean_object* v___x_5259_; 
v_sz_5257_ = lean_array_size(v___y_5256_);
v___x_5258_ = ((size_t)0ULL);
v___x_5259_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7(v_opts_5243_, v_startTime_5241_, v___x_5252_, v_name_5240_, v_sz_5257_, v___x_5258_, v___y_5256_);
if (lean_obj_tag(v___x_5259_) == 0)
{
lean_object* v_a_5260_; lean_object* v___x_5262_; uint8_t v_isShared_5263_; uint8_t v_isSharedCheck_5280_; 
v_a_5260_ = lean_ctor_get(v___x_5259_, 0);
v_isSharedCheck_5280_ = !lean_is_exclusive(v___x_5259_);
if (v_isSharedCheck_5280_ == 0)
{
v___x_5262_ = v___x_5259_;
v_isShared_5263_ = v_isSharedCheck_5280_;
goto v_resetjp_5261_;
}
else
{
lean_inc(v_a_5260_);
lean_dec(v___x_5259_);
v___x_5262_ = lean_box(0);
v_isShared_5263_ = v_isSharedCheck_5280_;
goto v_resetjp_5261_;
}
v_resetjp_5261_:
{
uint8_t v___x_5264_; double v___x_5265_; double v___x_5266_; double v___x_5267_; lean_object* v___x_5268_; lean_object* v___x_5269_; lean_object* v___x_5270_; lean_object* v___x_5271_; lean_object* v___x_5272_; lean_object* v___x_5273_; size_t v_sz_5274_; lean_object* v___x_5275_; lean_object* v___x_5276_; lean_object* v___x_5278_; 
v___x_5264_ = 1;
lean_inc(v___y_5255_);
v___x_5265_ = l_Float_ofScientific(v___y_5255_, v___x_5264_, v___y_5254_);
v___x_5266_ = lean_float_once(&l_Lean_Firefox_instCoeFloatMilliseconds___lam__0___closed__0, &l_Lean_Firefox_instCoeFloatMilliseconds___lam__0___closed__0_once, _init_l_Lean_Firefox_instCoeFloatMilliseconds___lam__0___closed__0);
v___x_5267_ = lean_float_mul(v_startTime_5241_, v___x_5266_);
v___x_5268_ = ((lean_object*)(l_Lean_Firefox_categories));
v___x_5269_ = ((lean_object*)(l_Lean_Firefox_Profile_export___closed__2));
v___x_5270_ = lean_unsigned_to_nat(48u);
v___x_5271_ = lean_mk_empty_array_with_capacity(v___y_5255_);
v___x_5272_ = ((lean_object*)(l_Lean_Firefox_Profile_export___closed__5));
lean_inc_ref(v___x_5271_);
v___x_5273_ = lean_alloc_ctor(0, 6, 16);
lean_ctor_set(v___x_5273_, 0, v___x_5268_);
lean_ctor_set(v___x_5273_, 1, v___y_5255_);
lean_ctor_set(v___x_5273_, 2, v___x_5269_);
lean_ctor_set(v___x_5273_, 3, v___x_5270_);
lean_ctor_set(v___x_5273_, 4, v___x_5271_);
lean_ctor_set(v___x_5273_, 5, v___x_5272_);
lean_ctor_set_float(v___x_5273_, sizeof(void*)*6, v___x_5265_);
lean_ctor_set_float(v___x_5273_, sizeof(void*)*6 + 8, v___x_5267_);
v_sz_5274_ = lean_array_size(v_a_5260_);
v___x_5275_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__8(v_sz_5274_, v___x_5258_, v_a_5260_);
v___x_5276_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5276_, 0, v___x_5273_);
lean_ctor_set(v___x_5276_, 1, v___x_5271_);
lean_ctor_set(v___x_5276_, 2, v___x_5275_);
if (v_isShared_5263_ == 0)
{
lean_ctor_set(v___x_5262_, 0, v___x_5276_);
v___x_5278_ = v___x_5262_;
goto v_reusejp_5277_;
}
else
{
lean_object* v_reuseFailAlloc_5279_; 
v_reuseFailAlloc_5279_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5279_, 0, v___x_5276_);
v___x_5278_ = v_reuseFailAlloc_5279_;
goto v_reusejp_5277_;
}
v_reusejp_5277_:
{
return v___x_5278_;
}
}
}
else
{
lean_object* v_a_5281_; lean_object* v___x_5283_; uint8_t v_isShared_5284_; uint8_t v_isSharedCheck_5288_; 
lean_dec(v___y_5255_);
lean_dec(v___y_5254_);
v_a_5281_ = lean_ctor_get(v___x_5259_, 0);
v_isSharedCheck_5288_ = !lean_is_exclusive(v___x_5259_);
if (v_isSharedCheck_5288_ == 0)
{
v___x_5283_ = v___x_5259_;
v_isShared_5284_ = v_isSharedCheck_5288_;
goto v_resetjp_5282_;
}
else
{
lean_inc(v_a_5281_);
lean_dec(v___x_5259_);
v___x_5283_ = lean_box(0);
v_isShared_5284_ = v_isSharedCheck_5288_;
goto v_resetjp_5282_;
}
v_resetjp_5282_:
{
lean_object* v___x_5286_; 
if (v_isShared_5284_ == 0)
{
v___x_5286_ = v___x_5283_;
goto v_reusejp_5285_;
}
else
{
lean_object* v_reuseFailAlloc_5287_; 
v_reuseFailAlloc_5287_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5287_, 0, v_a_5281_);
v___x_5286_ = v_reuseFailAlloc_5287_;
goto v_reusejp_5285_;
}
v_reusejp_5285_:
{
return v___x_5286_;
}
}
}
}
v___jp_5289_:
{
lean_object* v___x_5296_; 
v___x_5296_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg(v___y_5290_, v___y_5292_, v___y_5293_, v___y_5295_);
lean_dec(v___y_5295_);
lean_dec(v___y_5290_);
v___y_5254_ = v___y_5291_;
v___y_5255_ = v___y_5294_;
v___y_5256_ = v___x_5296_;
goto v___jp_5253_;
}
v___jp_5297_:
{
uint8_t v___x_5304_; 
v___x_5304_ = lean_nat_dec_le(v___y_5303_, v___y_5301_);
if (v___x_5304_ == 0)
{
lean_dec(v___y_5301_);
lean_inc(v___y_5303_);
v___y_5290_ = v___y_5298_;
v___y_5291_ = v___y_5299_;
v___y_5292_ = v___y_5300_;
v___y_5293_ = v___y_5303_;
v___y_5294_ = v___y_5302_;
v___y_5295_ = v___y_5303_;
goto v___jp_5289_;
}
else
{
v___y_5290_ = v___y_5298_;
v___y_5291_ = v___y_5299_;
v___y_5292_ = v___y_5300_;
v___y_5293_ = v___y_5303_;
v___y_5294_ = v___y_5302_;
v___y_5295_ = v___y_5301_;
goto v___jp_5289_;
}
}
v___jp_5305_:
{
lean_object* v___x_5307_; lean_object* v___x_5308_; lean_object* v___x_5309_; uint8_t v___x_5310_; 
v___x_5307_ = lean_unsigned_to_nat(0u);
v___x_5308_ = lean_unsigned_to_nat(1u);
v___x_5309_ = lean_array_get_size(v___y_5306_);
v___x_5310_ = lean_nat_dec_eq(v___x_5309_, v___x_5307_);
if (v___x_5310_ == 0)
{
lean_object* v___x_5311_; uint8_t v___x_5312_; 
v___x_5311_ = lean_nat_sub(v___x_5309_, v___x_5308_);
v___x_5312_ = lean_nat_dec_le(v___x_5307_, v___x_5311_);
if (v___x_5312_ == 0)
{
lean_inc(v___x_5311_);
v___y_5298_ = v___x_5309_;
v___y_5299_ = v___x_5308_;
v___y_5300_ = v___y_5306_;
v___y_5301_ = v___x_5311_;
v___y_5302_ = v___x_5307_;
v___y_5303_ = v___x_5311_;
goto v___jp_5297_;
}
else
{
v___y_5298_ = v___x_5309_;
v___y_5299_ = v___x_5308_;
v___y_5300_ = v___y_5306_;
v___y_5301_ = v___x_5311_;
v___y_5302_ = v___x_5307_;
v___y_5303_ = v___x_5307_;
goto v___jp_5297_;
}
}
else
{
v___y_5254_ = v___x_5308_;
v___y_5255_ = v___x_5307_;
v___y_5256_ = v___y_5306_;
goto v___jp_5253_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_Profile_export___boxed(lean_object* v_name_5320_, lean_object* v_startTime_5321_, lean_object* v_traceStates_5322_, lean_object* v_opts_5323_, lean_object* v_a_5324_){
_start:
{
double v_startTime_boxed_5325_; lean_object* v_res_5326_; 
v_startTime_boxed_5325_ = lean_unbox_float(v_startTime_5321_);
lean_dec_ref(v_startTime_5321_);
v_res_5326_ = l_Lean_Firefox_Profile_export(v_name_5320_, v_startTime_boxed_5325_, v_traceStates_5322_, v_opts_5323_);
lean_dec_ref(v_opts_5323_);
lean_dec_ref(v_traceStates_5322_);
return v_res_5326_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0(lean_object* v_00_u03b2_5327_, lean_object* v_key_5328_, lean_object* v_xs_5329_){
_start:
{
lean_object* v___x_5330_; 
v___x_5330_ = l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg(v_key_5328_, v_xs_5329_);
return v___x_5330_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___boxed(lean_object* v_00_u03b2_5331_, lean_object* v_key_5332_, lean_object* v_xs_5333_){
_start:
{
lean_object* v_res_5334_; 
v_res_5334_ = l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0(v_00_u03b2_5331_, v_key_5332_, v_xs_5333_);
lean_dec_ref(v_xs_5333_);
return v_res_5334_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6(lean_object* v_n_5335_, lean_object* v_as_5336_, lean_object* v_lo_5337_, lean_object* v_hi_5338_, lean_object* v_w_5339_, lean_object* v_hlo_5340_, lean_object* v_hhi_5341_){
_start:
{
lean_object* v___x_5342_; 
v___x_5342_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg(v_n_5335_, v_as_5336_, v_lo_5337_, v_hi_5338_);
return v___x_5342_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___boxed(lean_object* v_n_5343_, lean_object* v_as_5344_, lean_object* v_lo_5345_, lean_object* v_hi_5346_, lean_object* v_w_5347_, lean_object* v_hlo_5348_, lean_object* v_hhi_5349_){
_start:
{
lean_object* v_res_5350_; 
v_res_5350_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6(v_n_5343_, v_as_5344_, v_lo_5345_, v_hi_5346_, v_w_5347_, v_hlo_5348_, v_hhi_5349_);
lean_dec(v_hi_5346_);
lean_dec(v_n_5343_);
return v_res_5350_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9(lean_object* v_n_5351_, lean_object* v_as_5352_, lean_object* v_lo_5353_, lean_object* v_hi_5354_, lean_object* v_w_5355_, lean_object* v_hlo_5356_, lean_object* v_hhi_5357_){
_start:
{
lean_object* v___x_5358_; 
v___x_5358_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg(v_n_5351_, v_as_5352_, v_lo_5353_, v_hi_5354_);
return v___x_5358_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9___boxed(lean_object* v_n_5359_, lean_object* v_as_5360_, lean_object* v_lo_5361_, lean_object* v_hi_5362_, lean_object* v_w_5363_, lean_object* v_hlo_5364_, lean_object* v_hhi_5365_){
_start:
{
lean_object* v_res_5366_; 
v_res_5366_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9(v_n_5359_, v_as_5360_, v_lo_5361_, v_hi_5362_, v_w_5363_, v_hlo_5364_, v_hhi_5365_);
lean_dec(v_hi_5362_);
lean_dec(v_n_5359_);
return v_res_5366_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0(lean_object* v_00_u03b2_5367_, lean_object* v_a_5368_, lean_object* v_m_5369_, uint64_t v_a_5370_){
_start:
{
lean_object* v___x_5371_; 
v___x_5371_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0___redArg(v_a_5368_, v_m_5369_, v_a_5370_);
return v___x_5371_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0___boxed(lean_object* v_00_u03b2_5372_, lean_object* v_a_5373_, lean_object* v_m_5374_, lean_object* v_a_5375_){
_start:
{
uint64_t v_a_boxed_5376_; lean_object* v_res_5377_; 
v_a_boxed_5376_ = lean_unbox_uint64(v_a_5375_);
lean_dec_ref(v_a_5375_);
v_res_5377_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0(v_00_u03b2_5372_, v_a_5373_, v_m_5374_, v_a_boxed_5376_);
return v_res_5377_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1(lean_object* v_00_u03b2_5378_, lean_object* v_key_5379_, lean_object* v_as_5380_, size_t v_sz_5381_, size_t v_i_5382_, lean_object* v_b_5383_){
_start:
{
lean_object* v___x_5384_; 
v___x_5384_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1___redArg(v_key_5379_, v_as_5380_, v_sz_5381_, v_i_5382_, v_b_5383_);
return v___x_5384_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1___boxed(lean_object* v_00_u03b2_5385_, lean_object* v_key_5386_, lean_object* v_as_5387_, lean_object* v_sz_5388_, lean_object* v_i_5389_, lean_object* v_b_5390_){
_start:
{
size_t v_sz_boxed_5391_; size_t v_i_boxed_5392_; lean_object* v_res_5393_; 
v_sz_boxed_5391_ = lean_unbox_usize(v_sz_5388_);
lean_dec(v_sz_5388_);
v_i_boxed_5392_ = lean_unbox_usize(v_i_5389_);
lean_dec(v_i_5389_);
v_res_5393_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1(v_00_u03b2_5385_, v_key_5386_, v_as_5387_, v_sz_boxed_5391_, v_i_boxed_5392_, v_b_5390_);
lean_dec_ref(v_as_5387_);
return v_res_5393_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6_spec__8(lean_object* v_n_5394_, lean_object* v_lo_5395_, lean_object* v_hi_5396_, lean_object* v_hhi_5397_, lean_object* v_pivot_5398_, lean_object* v_as_5399_, lean_object* v_i_5400_, lean_object* v_k_5401_, lean_object* v_ilo_5402_, lean_object* v_ik_5403_, lean_object* v_w_5404_){
_start:
{
lean_object* v___x_5405_; 
v___x_5405_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6_spec__8___redArg(v_hi_5396_, v_pivot_5398_, v_as_5399_, v_i_5400_, v_k_5401_);
return v___x_5405_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6_spec__8___boxed(lean_object* v_n_5406_, lean_object* v_lo_5407_, lean_object* v_hi_5408_, lean_object* v_hhi_5409_, lean_object* v_pivot_5410_, lean_object* v_as_5411_, lean_object* v_i_5412_, lean_object* v_k_5413_, lean_object* v_ilo_5414_, lean_object* v_ik_5415_, lean_object* v_w_5416_){
_start:
{
lean_object* v_res_5417_; 
v_res_5417_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6_spec__8(v_n_5406_, v_lo_5407_, v_hi_5408_, v_hhi_5409_, v_pivot_5410_, v_as_5411_, v_i_5412_, v_k_5413_, v_ilo_5414_, v_ik_5415_, v_w_5416_);
lean_dec_ref(v_pivot_5410_);
lean_dec(v_hi_5408_);
lean_dec(v_lo_5407_);
lean_dec(v_n_5406_);
return v_res_5417_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9_spec__12(lean_object* v_n_5418_, lean_object* v_lo_5419_, lean_object* v_hi_5420_, lean_object* v_hhi_5421_, lean_object* v_pivot_5422_, lean_object* v_as_5423_, lean_object* v_i_5424_, lean_object* v_k_5425_, lean_object* v_ilo_5426_, lean_object* v_ik_5427_, lean_object* v_w_5428_){
_start:
{
lean_object* v___x_5429_; 
v___x_5429_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9_spec__12___redArg(v_hi_5420_, v_pivot_5422_, v_as_5423_, v_i_5424_, v_k_5425_);
return v___x_5429_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9_spec__12___boxed(lean_object* v_n_5430_, lean_object* v_lo_5431_, lean_object* v_hi_5432_, lean_object* v_hhi_5433_, lean_object* v_pivot_5434_, lean_object* v_as_5435_, lean_object* v_i_5436_, lean_object* v_k_5437_, lean_object* v_ilo_5438_, lean_object* v_ik_5439_, lean_object* v_w_5440_){
_start:
{
lean_object* v_res_5441_; 
v_res_5441_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__9_spec__12(v_n_5430_, v_lo_5431_, v_hi_5432_, v_hhi_5433_, v_pivot_5434_, v_as_5435_, v_i_5436_, v_k_5437_, v_ilo_5438_, v_ik_5439_, v_w_5440_);
lean_dec_ref(v_pivot_5434_);
lean_dec(v_hi_5432_);
lean_dec(v_lo_5431_);
lean_dec(v_n_5430_);
return v_res_5441_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_5442_, uint64_t v_a_5443_, lean_object* v_x_5444_){
_start:
{
uint8_t v___x_5445_; 
v___x_5445_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2___redArg(v_a_5443_, v_x_5444_);
return v___x_5445_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_5446_, lean_object* v_a_5447_, lean_object* v_x_5448_){
_start:
{
uint64_t v_a_boxed_5449_; uint8_t v_res_5450_; lean_object* v_r_5451_; 
v_a_boxed_5449_ = lean_unbox_uint64(v_a_5447_);
lean_dec_ref(v_a_5447_);
v_res_5450_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2(v_00_u03b2_5446_, v_a_boxed_5449_, v_x_5448_);
lean_dec(v_x_5448_);
v_r_5451_ = lean_box(v_res_5450_);
return v_r_5451_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3(lean_object* v_00_u03b2_5452_, lean_object* v_data_5453_){
_start:
{
lean_object* v___x_5454_; 
v___x_5454_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3___redArg(v_data_5453_);
return v___x_5454_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4(lean_object* v_00_u03b2_5455_, lean_object* v_a_5456_, uint64_t v_a_5457_, lean_object* v_x_5458_){
_start:
{
lean_object* v___x_5459_; 
v___x_5459_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg(v_a_5456_, v_a_5457_, v_x_5458_);
return v___x_5459_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___boxed(lean_object* v_00_u03b2_5460_, lean_object* v_a_5461_, lean_object* v_a_5462_, lean_object* v_x_5463_){
_start:
{
uint64_t v_a_boxed_5464_; lean_object* v_res_5465_; 
v_a_boxed_5464_ = lean_unbox_uint64(v_a_5462_);
lean_dec_ref(v_a_5462_);
v_res_5465_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4(v_00_u03b2_5460_, v_a_5461_, v_a_boxed_5464_, v_x_5463_);
return v_res_5465_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14(lean_object* v_00_u03b2_5466_, lean_object* v_i_5467_, lean_object* v_source_5468_, lean_object* v_target_5469_){
_start:
{
lean_object* v___x_5470_; 
v___x_5470_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14___redArg(v_i_5467_, v_source_5468_, v_target_5469_);
return v___x_5470_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14_spec__18(lean_object* v_00_u03b2_5471_, lean_object* v_x_5472_, lean_object* v_x_5473_){
_start:
{
lean_object* v___x_5474_; 
v___x_5474_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14_spec__18___redArg(v_x_5472_, v_x_5473_);
return v___x_5474_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_getStrIdx(lean_object* v_s_5475_, lean_object* v_a_5476_){
_start:
{
lean_object* v_toThreadWithMaps_5477_; lean_object* v_sampleMap_5478_; lean_object* v_toThread_5479_; lean_object* v_stringMap_5480_; lean_object* v_funcMap_5481_; lean_object* v_stackMap_5482_; double v_lastTime_5483_; lean_object* v___x_5485_; uint8_t v_isShared_5486_; uint8_t v_isSharedCheck_5524_; 
v_toThreadWithMaps_5477_ = lean_ctor_get(v_a_5476_, 0);
lean_inc_ref(v_toThreadWithMaps_5477_);
v_sampleMap_5478_ = lean_ctor_get(v_a_5476_, 1);
v_toThread_5479_ = lean_ctor_get(v_toThreadWithMaps_5477_, 0);
v_stringMap_5480_ = lean_ctor_get(v_toThreadWithMaps_5477_, 1);
v_funcMap_5481_ = lean_ctor_get(v_toThreadWithMaps_5477_, 2);
v_stackMap_5482_ = lean_ctor_get(v_toThreadWithMaps_5477_, 3);
v_lastTime_5483_ = lean_ctor_get_float(v_toThreadWithMaps_5477_, sizeof(void*)*4);
v_isSharedCheck_5524_ = !lean_is_exclusive(v_toThreadWithMaps_5477_);
if (v_isSharedCheck_5524_ == 0)
{
v___x_5485_ = v_toThreadWithMaps_5477_;
v_isShared_5486_ = v_isSharedCheck_5524_;
goto v_resetjp_5484_;
}
else
{
lean_inc(v_stackMap_5482_);
lean_inc(v_funcMap_5481_);
lean_inc(v_stringMap_5480_);
lean_inc(v_toThread_5479_);
lean_dec(v_toThreadWithMaps_5477_);
v___x_5485_ = lean_box(0);
v_isShared_5486_ = v_isSharedCheck_5524_;
goto v_resetjp_5484_;
}
v_resetjp_5484_:
{
lean_object* v___x_5487_; 
v___x_5487_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6___redArg(v_stringMap_5480_, v_s_5475_);
if (lean_obj_tag(v___x_5487_) == 0)
{
lean_object* v___x_5489_; uint8_t v_isShared_5490_; uint8_t v_isSharedCheck_5519_; 
lean_inc_ref(v_sampleMap_5478_);
v_isSharedCheck_5519_ = !lean_is_exclusive(v_a_5476_);
if (v_isSharedCheck_5519_ == 0)
{
lean_object* v_unused_5520_; lean_object* v_unused_5521_; 
v_unused_5520_ = lean_ctor_get(v_a_5476_, 1);
lean_dec(v_unused_5520_);
v_unused_5521_ = lean_ctor_get(v_a_5476_, 0);
lean_dec(v_unused_5521_);
v___x_5489_ = v_a_5476_;
v_isShared_5490_ = v_isSharedCheck_5519_;
goto v_resetjp_5488_;
}
else
{
lean_dec(v_a_5476_);
v___x_5489_ = lean_box(0);
v_isShared_5490_ = v_isSharedCheck_5519_;
goto v_resetjp_5488_;
}
v_resetjp_5488_:
{
lean_object* v_size_5491_; lean_object* v_name_5492_; lean_object* v_processType_5493_; uint8_t v_isMainThread_5494_; lean_object* v_samples_5495_; lean_object* v_markers_5496_; lean_object* v_stackTable_5497_; lean_object* v_frameTable_5498_; lean_object* v_resourceTable_5499_; lean_object* v_nativeSymbols_5500_; lean_object* v_stringArray_5501_; lean_object* v_funcTable_5502_; lean_object* v___x_5504_; uint8_t v_isShared_5505_; uint8_t v_isSharedCheck_5518_; 
v_size_5491_ = lean_ctor_get(v_stringMap_5480_, 0);
lean_inc(v_size_5491_);
v_name_5492_ = lean_ctor_get(v_toThread_5479_, 0);
v_processType_5493_ = lean_ctor_get(v_toThread_5479_, 1);
v_isMainThread_5494_ = lean_ctor_get_uint8(v_toThread_5479_, sizeof(void*)*10);
v_samples_5495_ = lean_ctor_get(v_toThread_5479_, 2);
v_markers_5496_ = lean_ctor_get(v_toThread_5479_, 3);
v_stackTable_5497_ = lean_ctor_get(v_toThread_5479_, 4);
v_frameTable_5498_ = lean_ctor_get(v_toThread_5479_, 5);
v_resourceTable_5499_ = lean_ctor_get(v_toThread_5479_, 6);
v_nativeSymbols_5500_ = lean_ctor_get(v_toThread_5479_, 7);
v_stringArray_5501_ = lean_ctor_get(v_toThread_5479_, 8);
v_funcTable_5502_ = lean_ctor_get(v_toThread_5479_, 9);
v_isSharedCheck_5518_ = !lean_is_exclusive(v_toThread_5479_);
if (v_isSharedCheck_5518_ == 0)
{
v___x_5504_ = v_toThread_5479_;
v_isShared_5505_ = v_isSharedCheck_5518_;
goto v_resetjp_5503_;
}
else
{
lean_inc(v_funcTable_5502_);
lean_inc(v_stringArray_5501_);
lean_inc(v_nativeSymbols_5500_);
lean_inc(v_resourceTable_5499_);
lean_inc(v_frameTable_5498_);
lean_inc(v_stackTable_5497_);
lean_inc(v_markers_5496_);
lean_inc(v_samples_5495_);
lean_inc(v_processType_5493_);
lean_inc(v_name_5492_);
lean_dec(v_toThread_5479_);
v___x_5504_ = lean_box(0);
v_isShared_5505_ = v_isSharedCheck_5518_;
goto v_resetjp_5503_;
}
v_resetjp_5503_:
{
lean_object* v___x_5506_; lean_object* v___x_5508_; 
lean_inc_ref(v_s_5475_);
v___x_5506_ = lean_array_push(v_stringArray_5501_, v_s_5475_);
if (v_isShared_5505_ == 0)
{
lean_ctor_set(v___x_5504_, 8, v___x_5506_);
v___x_5508_ = v___x_5504_;
goto v_reusejp_5507_;
}
else
{
lean_object* v_reuseFailAlloc_5517_; 
v_reuseFailAlloc_5517_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_5517_, 0, v_name_5492_);
lean_ctor_set(v_reuseFailAlloc_5517_, 1, v_processType_5493_);
lean_ctor_set(v_reuseFailAlloc_5517_, 2, v_samples_5495_);
lean_ctor_set(v_reuseFailAlloc_5517_, 3, v_markers_5496_);
lean_ctor_set(v_reuseFailAlloc_5517_, 4, v_stackTable_5497_);
lean_ctor_set(v_reuseFailAlloc_5517_, 5, v_frameTable_5498_);
lean_ctor_set(v_reuseFailAlloc_5517_, 6, v_resourceTable_5499_);
lean_ctor_set(v_reuseFailAlloc_5517_, 7, v_nativeSymbols_5500_);
lean_ctor_set(v_reuseFailAlloc_5517_, 8, v___x_5506_);
lean_ctor_set(v_reuseFailAlloc_5517_, 9, v_funcTable_5502_);
lean_ctor_set_uint8(v_reuseFailAlloc_5517_, sizeof(void*)*10, v_isMainThread_5494_);
v___x_5508_ = v_reuseFailAlloc_5517_;
goto v_reusejp_5507_;
}
v_reusejp_5507_:
{
lean_object* v___x_5509_; lean_object* v___x_5511_; 
lean_inc(v_size_5491_);
v___x_5509_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7___redArg(v_stringMap_5480_, v_s_5475_, v_size_5491_);
if (v_isShared_5486_ == 0)
{
lean_ctor_set(v___x_5485_, 1, v___x_5509_);
lean_ctor_set(v___x_5485_, 0, v___x_5508_);
v___x_5511_ = v___x_5485_;
goto v_reusejp_5510_;
}
else
{
lean_object* v_reuseFailAlloc_5516_; 
v_reuseFailAlloc_5516_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v_reuseFailAlloc_5516_, 0, v___x_5508_);
lean_ctor_set(v_reuseFailAlloc_5516_, 1, v___x_5509_);
lean_ctor_set(v_reuseFailAlloc_5516_, 2, v_funcMap_5481_);
lean_ctor_set(v_reuseFailAlloc_5516_, 3, v_stackMap_5482_);
lean_ctor_set_float(v_reuseFailAlloc_5516_, sizeof(void*)*4, v_lastTime_5483_);
v___x_5511_ = v_reuseFailAlloc_5516_;
goto v_reusejp_5510_;
}
v_reusejp_5510_:
{
lean_object* v___x_5513_; 
if (v_isShared_5490_ == 0)
{
lean_ctor_set(v___x_5489_, 0, v___x_5511_);
v___x_5513_ = v___x_5489_;
goto v_reusejp_5512_;
}
else
{
lean_object* v_reuseFailAlloc_5515_; 
v_reuseFailAlloc_5515_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5515_, 0, v___x_5511_);
lean_ctor_set(v_reuseFailAlloc_5515_, 1, v_sampleMap_5478_);
v___x_5513_ = v_reuseFailAlloc_5515_;
goto v_reusejp_5512_;
}
v_reusejp_5512_:
{
lean_object* v___x_5514_; 
v___x_5514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5514_, 0, v_size_5491_);
lean_ctor_set(v___x_5514_, 1, v___x_5513_);
return v___x_5514_;
}
}
}
}
}
}
else
{
lean_object* v_val_5522_; lean_object* v___x_5523_; 
lean_del_object(v___x_5485_);
lean_dec_ref(v_stackMap_5482_);
lean_dec_ref(v_funcMap_5481_);
lean_dec_ref(v_stringMap_5480_);
lean_dec_ref(v_toThread_5479_);
lean_dec_ref(v_s_5475_);
v_val_5522_ = lean_ctor_get(v___x_5487_, 0);
lean_inc(v_val_5522_);
lean_dec_ref_known(v___x_5487_, 1);
v___x_5523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5523_, 0, v_val_5522_);
lean_ctor_set(v___x_5523_, 1, v_a_5476_);
return v___x_5523_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideStacks(lean_object* v_add_5525_, lean_object* v_oldStackIdx_5526_, lean_object* v_a_5527_){
_start:
{
lean_object* v_stackTable_5528_; lean_object* v_frameTable_5529_; lean_object* v_stringArray_5530_; lean_object* v_funcTable_5531_; lean_object* v_frame_5532_; lean_object* v_category_5533_; lean_object* v_subcategory_5534_; lean_object* v_prefix_5535_; lean_object* v___x_5536_; lean_object* v___x_5537_; lean_object* v___y_5539_; lean_object* v_fst_5540_; lean_object* v_snd_5541_; lean_object* v_toThread_5542_; lean_object* v_stringMap_5543_; lean_object* v_funcMap_5544_; lean_object* v_stackMap_5545_; double v_lastTime_5546_; lean_object* v_sampleMap_5547_; lean_object* v___x_5595_; lean_object* v_fst_5597_; lean_object* v_snd_5598_; lean_object* v_oldParentStackIdx_x3f_5679_; 
v_stackTable_5528_ = lean_ctor_get(v_add_5525_, 4);
v_frameTable_5529_ = lean_ctor_get(v_add_5525_, 5);
v_stringArray_5530_ = lean_ctor_get(v_add_5525_, 8);
v_funcTable_5531_ = lean_ctor_get(v_add_5525_, 9);
v_frame_5532_ = lean_ctor_get(v_stackTable_5528_, 0);
v_category_5533_ = lean_ctor_get(v_stackTable_5528_, 1);
v_subcategory_5534_ = lean_ctor_get(v_stackTable_5528_, 2);
v_prefix_5535_ = lean_ctor_get(v_stackTable_5528_, 3);
v___x_5536_ = lean_box(0);
v___x_5537_ = lean_unsigned_to_nat(0u);
v___x_5595_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__2));
v_oldParentStackIdx_x3f_5679_ = lean_array_get(v___x_5536_, v_prefix_5535_, v_oldStackIdx_5526_);
if (lean_obj_tag(v_oldParentStackIdx_x3f_5679_) == 0)
{
v_fst_5597_ = v_oldParentStackIdx_x3f_5679_;
v_snd_5598_ = v_a_5527_;
goto v___jp_5596_;
}
else
{
lean_object* v_val_5680_; lean_object* v___x_5682_; uint8_t v_isShared_5683_; uint8_t v_isSharedCheck_5690_; 
v_val_5680_ = lean_ctor_get(v_oldParentStackIdx_x3f_5679_, 0);
v_isSharedCheck_5690_ = !lean_is_exclusive(v_oldParentStackIdx_x3f_5679_);
if (v_isSharedCheck_5690_ == 0)
{
v___x_5682_ = v_oldParentStackIdx_x3f_5679_;
v_isShared_5683_ = v_isSharedCheck_5690_;
goto v_resetjp_5681_;
}
else
{
lean_inc(v_val_5680_);
lean_dec(v_oldParentStackIdx_x3f_5679_);
v___x_5682_ = lean_box(0);
v_isShared_5683_ = v_isSharedCheck_5690_;
goto v_resetjp_5681_;
}
v_resetjp_5681_:
{
lean_object* v___x_5684_; lean_object* v_fst_5685_; lean_object* v_snd_5686_; lean_object* v___x_5688_; 
v___x_5684_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideStacks(v_add_5525_, v_val_5680_, v_a_5527_);
lean_dec(v_val_5680_);
v_fst_5685_ = lean_ctor_get(v___x_5684_, 0);
lean_inc(v_fst_5685_);
v_snd_5686_ = lean_ctor_get(v___x_5684_, 1);
lean_inc(v_snd_5686_);
lean_dec_ref(v___x_5684_);
if (v_isShared_5683_ == 0)
{
lean_ctor_set(v___x_5682_, 0, v_fst_5685_);
v___x_5688_ = v___x_5682_;
goto v_reusejp_5687_;
}
else
{
lean_object* v_reuseFailAlloc_5689_; 
v_reuseFailAlloc_5689_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5689_, 0, v_fst_5685_);
v___x_5688_ = v_reuseFailAlloc_5689_;
goto v_reusejp_5687_;
}
v_reusejp_5687_:
{
v_fst_5597_ = v___x_5688_;
v_snd_5598_ = v_snd_5686_;
goto v___jp_5596_;
}
}
}
v___jp_5538_:
{
lean_object* v___x_5548_; lean_object* v___x_5549_; 
lean_inc(v___y_5539_);
lean_inc(v_fst_5540_);
v___x_5548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5548_, 0, v_fst_5540_);
lean_ctor_set(v___x_5548_, 1, v___y_5539_);
v___x_5549_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1___redArg(v_stackMap_5545_, v___x_5548_);
if (lean_obj_tag(v___x_5549_) == 0)
{
lean_object* v_stackTable_5550_; lean_object* v_name_5551_; lean_object* v_processType_5552_; uint8_t v_isMainThread_5553_; lean_object* v_samples_5554_; lean_object* v_markers_5555_; lean_object* v_frameTable_5556_; lean_object* v_resourceTable_5557_; lean_object* v_nativeSymbols_5558_; lean_object* v_stringArray_5559_; lean_object* v_funcTable_5560_; lean_object* v___x_5562_; uint8_t v_isShared_5563_; uint8_t v_isSharedCheck_5592_; 
lean_dec_ref(v_snd_5541_);
v_stackTable_5550_ = lean_ctor_get(v_toThread_5542_, 4);
v_name_5551_ = lean_ctor_get(v_toThread_5542_, 0);
v_processType_5552_ = lean_ctor_get(v_toThread_5542_, 1);
v_isMainThread_5553_ = lean_ctor_get_uint8(v_toThread_5542_, sizeof(void*)*10);
v_samples_5554_ = lean_ctor_get(v_toThread_5542_, 2);
v_markers_5555_ = lean_ctor_get(v_toThread_5542_, 3);
v_frameTable_5556_ = lean_ctor_get(v_toThread_5542_, 5);
v_resourceTable_5557_ = lean_ctor_get(v_toThread_5542_, 6);
v_nativeSymbols_5558_ = lean_ctor_get(v_toThread_5542_, 7);
v_stringArray_5559_ = lean_ctor_get(v_toThread_5542_, 8);
v_funcTable_5560_ = lean_ctor_get(v_toThread_5542_, 9);
v_isSharedCheck_5592_ = !lean_is_exclusive(v_toThread_5542_);
if (v_isSharedCheck_5592_ == 0)
{
v___x_5562_ = v_toThread_5542_;
v_isShared_5563_ = v_isSharedCheck_5592_;
goto v_resetjp_5561_;
}
else
{
lean_inc(v_funcTable_5560_);
lean_inc(v_stringArray_5559_);
lean_inc(v_nativeSymbols_5558_);
lean_inc(v_resourceTable_5557_);
lean_inc(v_frameTable_5556_);
lean_inc(v_stackTable_5550_);
lean_inc(v_markers_5555_);
lean_inc(v_samples_5554_);
lean_inc(v_processType_5552_);
lean_inc(v_name_5551_);
lean_dec(v_toThread_5542_);
v___x_5562_ = lean_box(0);
v_isShared_5563_ = v_isSharedCheck_5592_;
goto v_resetjp_5561_;
}
v_resetjp_5561_:
{
lean_object* v_frame_5564_; lean_object* v_category_5565_; lean_object* v_subcategory_5566_; lean_object* v_prefix_5567_; lean_object* v_length_5568_; lean_object* v___x_5570_; uint8_t v_isShared_5571_; uint8_t v_isSharedCheck_5591_; 
v_frame_5564_ = lean_ctor_get(v_stackTable_5550_, 0);
v_category_5565_ = lean_ctor_get(v_stackTable_5550_, 1);
v_subcategory_5566_ = lean_ctor_get(v_stackTable_5550_, 2);
v_prefix_5567_ = lean_ctor_get(v_stackTable_5550_, 3);
v_length_5568_ = lean_ctor_get(v_stackTable_5550_, 4);
v_isSharedCheck_5591_ = !lean_is_exclusive(v_stackTable_5550_);
if (v_isSharedCheck_5591_ == 0)
{
v___x_5570_ = v_stackTable_5550_;
v_isShared_5571_ = v_isSharedCheck_5591_;
goto v_resetjp_5569_;
}
else
{
lean_inc(v_length_5568_);
lean_inc(v_prefix_5567_);
lean_inc(v_subcategory_5566_);
lean_inc(v_category_5565_);
lean_inc(v_frame_5564_);
lean_dec(v_stackTable_5550_);
v___x_5570_ = lean_box(0);
v_isShared_5571_ = v_isSharedCheck_5591_;
goto v_resetjp_5569_;
}
v_resetjp_5569_:
{
lean_object* v_size_5572_; lean_object* v___x_5573_; lean_object* v___x_5574_; lean_object* v___x_5575_; lean_object* v___x_5576_; lean_object* v___x_5577_; lean_object* v___x_5578_; lean_object* v___x_5579_; lean_object* v___x_5580_; lean_object* v___x_5582_; 
v_size_5572_ = lean_ctor_get(v_stackMap_5545_, 0);
lean_inc(v_size_5572_);
v___x_5573_ = lean_array_push(v_frame_5564_, v_fst_5540_);
v___x_5574_ = lean_array_get_borrowed(v___x_5537_, v_category_5533_, v_oldStackIdx_5526_);
lean_inc(v___x_5574_);
v___x_5575_ = lean_array_push(v_category_5565_, v___x_5574_);
v___x_5576_ = lean_array_get_borrowed(v___x_5537_, v_subcategory_5534_, v_oldStackIdx_5526_);
lean_inc(v___x_5576_);
v___x_5577_ = lean_array_push(v_subcategory_5566_, v___x_5576_);
v___x_5578_ = lean_array_push(v_prefix_5567_, v___y_5539_);
v___x_5579_ = lean_unsigned_to_nat(1u);
v___x_5580_ = lean_nat_add(v_length_5568_, v___x_5579_);
lean_dec(v_length_5568_);
if (v_isShared_5571_ == 0)
{
lean_ctor_set(v___x_5570_, 4, v___x_5580_);
lean_ctor_set(v___x_5570_, 3, v___x_5578_);
lean_ctor_set(v___x_5570_, 2, v___x_5577_);
lean_ctor_set(v___x_5570_, 1, v___x_5575_);
lean_ctor_set(v___x_5570_, 0, v___x_5573_);
v___x_5582_ = v___x_5570_;
goto v_reusejp_5581_;
}
else
{
lean_object* v_reuseFailAlloc_5590_; 
v_reuseFailAlloc_5590_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5590_, 0, v___x_5573_);
lean_ctor_set(v_reuseFailAlloc_5590_, 1, v___x_5575_);
lean_ctor_set(v_reuseFailAlloc_5590_, 2, v___x_5577_);
lean_ctor_set(v_reuseFailAlloc_5590_, 3, v___x_5578_);
lean_ctor_set(v_reuseFailAlloc_5590_, 4, v___x_5580_);
v___x_5582_ = v_reuseFailAlloc_5590_;
goto v_reusejp_5581_;
}
v_reusejp_5581_:
{
lean_object* v___x_5583_; lean_object* v___x_5585_; 
lean_inc(v_size_5572_);
v___x_5583_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2___redArg(v_stackMap_5545_, v___x_5548_, v_size_5572_);
if (v_isShared_5563_ == 0)
{
lean_ctor_set(v___x_5562_, 4, v___x_5582_);
v___x_5585_ = v___x_5562_;
goto v_reusejp_5584_;
}
else
{
lean_object* v_reuseFailAlloc_5589_; 
v_reuseFailAlloc_5589_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_5589_, 0, v_name_5551_);
lean_ctor_set(v_reuseFailAlloc_5589_, 1, v_processType_5552_);
lean_ctor_set(v_reuseFailAlloc_5589_, 2, v_samples_5554_);
lean_ctor_set(v_reuseFailAlloc_5589_, 3, v_markers_5555_);
lean_ctor_set(v_reuseFailAlloc_5589_, 4, v___x_5582_);
lean_ctor_set(v_reuseFailAlloc_5589_, 5, v_frameTable_5556_);
lean_ctor_set(v_reuseFailAlloc_5589_, 6, v_resourceTable_5557_);
lean_ctor_set(v_reuseFailAlloc_5589_, 7, v_nativeSymbols_5558_);
lean_ctor_set(v_reuseFailAlloc_5589_, 8, v_stringArray_5559_);
lean_ctor_set(v_reuseFailAlloc_5589_, 9, v_funcTable_5560_);
lean_ctor_set_uint8(v_reuseFailAlloc_5589_, sizeof(void*)*10, v_isMainThread_5553_);
v___x_5585_ = v_reuseFailAlloc_5589_;
goto v_reusejp_5584_;
}
v_reusejp_5584_:
{
lean_object* v___x_5586_; lean_object* v___x_5587_; lean_object* v___x_5588_; 
v___x_5586_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v___x_5586_, 0, v___x_5585_);
lean_ctor_set(v___x_5586_, 1, v_stringMap_5543_);
lean_ctor_set(v___x_5586_, 2, v_funcMap_5544_);
lean_ctor_set(v___x_5586_, 3, v___x_5583_);
lean_ctor_set_float(v___x_5586_, sizeof(void*)*4, v_lastTime_5546_);
v___x_5587_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5587_, 0, v___x_5586_);
lean_ctor_set(v___x_5587_, 1, v_sampleMap_5547_);
v___x_5588_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5588_, 0, v_size_5572_);
lean_ctor_set(v___x_5588_, 1, v___x_5587_);
return v___x_5588_;
}
}
}
}
}
else
{
lean_object* v_val_5593_; lean_object* v___x_5594_; 
lean_dec_ref_known(v___x_5548_, 2);
lean_dec_ref(v_sampleMap_5547_);
lean_dec_ref(v_stackMap_5545_);
lean_dec_ref(v_funcMap_5544_);
lean_dec_ref(v_stringMap_5543_);
lean_dec_ref(v_toThread_5542_);
lean_dec(v_fst_5540_);
lean_dec(v___y_5539_);
v_val_5593_ = lean_ctor_get(v___x_5549_, 0);
lean_inc(v_val_5593_);
lean_dec_ref_known(v___x_5549_, 1);
v___x_5594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5594_, 0, v_val_5593_);
lean_ctor_set(v___x_5594_, 1, v_snd_5541_);
return v___x_5594_;
}
}
v___jp_5596_:
{
lean_object* v_func_5599_; lean_object* v_name_5600_; lean_object* v___x_5601_; lean_object* v___x_5602_; lean_object* v___x_5603_; lean_object* v___x_5604_; lean_object* v___x_5605_; lean_object* v_snd_5606_; lean_object* v_toThreadWithMaps_5607_; lean_object* v_fst_5608_; lean_object* v_sampleMap_5609_; lean_object* v_toThread_5610_; lean_object* v_stringMap_5611_; lean_object* v_funcMap_5612_; lean_object* v_stackMap_5613_; double v_lastTime_5614_; lean_object* v___x_5616_; uint8_t v_isShared_5617_; uint8_t v_isSharedCheck_5678_; 
v_func_5599_ = lean_ctor_get(v_frameTable_5529_, 4);
v_name_5600_ = lean_ctor_get(v_funcTable_5531_, 0);
v___x_5601_ = lean_array_get_borrowed(v___x_5537_, v_frame_5532_, v_oldStackIdx_5526_);
v___x_5602_ = lean_array_get_borrowed(v___x_5537_, v_func_5599_, v___x_5601_);
v___x_5603_ = lean_array_get_borrowed(v___x_5537_, v_name_5600_, v___x_5602_);
v___x_5604_ = lean_array_get_borrowed(v___x_5595_, v_stringArray_5530_, v___x_5603_);
lean_inc(v___x_5604_);
v___x_5605_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_getStrIdx(v___x_5604_, v_snd_5598_);
v_snd_5606_ = lean_ctor_get(v___x_5605_, 1);
lean_inc(v_snd_5606_);
v_toThreadWithMaps_5607_ = lean_ctor_get(v_snd_5606_, 0);
lean_inc_ref(v_toThreadWithMaps_5607_);
v_fst_5608_ = lean_ctor_get(v___x_5605_, 0);
lean_inc(v_fst_5608_);
lean_dec_ref(v___x_5605_);
v_sampleMap_5609_ = lean_ctor_get(v_snd_5606_, 1);
lean_inc_ref(v_sampleMap_5609_);
v_toThread_5610_ = lean_ctor_get(v_toThreadWithMaps_5607_, 0);
v_stringMap_5611_ = lean_ctor_get(v_toThreadWithMaps_5607_, 1);
v_funcMap_5612_ = lean_ctor_get(v_toThreadWithMaps_5607_, 2);
v_stackMap_5613_ = lean_ctor_get(v_toThreadWithMaps_5607_, 3);
v_lastTime_5614_ = lean_ctor_get_float(v_toThreadWithMaps_5607_, sizeof(void*)*4);
v_isSharedCheck_5678_ = !lean_is_exclusive(v_toThreadWithMaps_5607_);
if (v_isSharedCheck_5678_ == 0)
{
v___x_5616_ = v_toThreadWithMaps_5607_;
v_isShared_5617_ = v_isSharedCheck_5678_;
goto v_resetjp_5615_;
}
else
{
lean_inc(v_stackMap_5613_);
lean_inc(v_funcMap_5612_);
lean_inc(v_stringMap_5611_);
lean_inc(v_toThread_5610_);
lean_dec(v_toThreadWithMaps_5607_);
v___x_5616_ = lean_box(0);
v_isShared_5617_ = v_isSharedCheck_5678_;
goto v_resetjp_5615_;
}
v_resetjp_5615_:
{
lean_object* v___x_5618_; 
v___x_5618_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3___redArg(v_funcMap_5612_, v_fst_5608_);
if (lean_obj_tag(v___x_5618_) == 0)
{
lean_object* v___x_5620_; uint8_t v_isShared_5621_; uint8_t v_isSharedCheck_5674_; 
v_isSharedCheck_5674_ = !lean_is_exclusive(v_snd_5606_);
if (v_isSharedCheck_5674_ == 0)
{
lean_object* v_unused_5675_; lean_object* v_unused_5676_; 
v_unused_5675_ = lean_ctor_get(v_snd_5606_, 1);
lean_dec(v_unused_5675_);
v_unused_5676_ = lean_ctor_get(v_snd_5606_, 0);
lean_dec(v_unused_5676_);
v___x_5620_ = v_snd_5606_;
v_isShared_5621_ = v_isSharedCheck_5674_;
goto v_resetjp_5619_;
}
else
{
lean_dec(v_snd_5606_);
v___x_5620_ = lean_box(0);
v_isShared_5621_ = v_isSharedCheck_5674_;
goto v_resetjp_5619_;
}
v_resetjp_5619_:
{
lean_object* v_size_5622_; lean_object* v_name_5623_; lean_object* v_processType_5624_; uint8_t v_isMainThread_5625_; lean_object* v_samples_5626_; lean_object* v_markers_5627_; lean_object* v_stackTable_5628_; lean_object* v_frameTable_5629_; lean_object* v_resourceTable_5630_; lean_object* v_nativeSymbols_5631_; lean_object* v_stringArray_5632_; lean_object* v_funcTable_5633_; lean_object* v___x_5635_; uint8_t v_isShared_5636_; uint8_t v_isSharedCheck_5673_; 
v_size_5622_ = lean_ctor_get(v_funcMap_5612_, 0);
lean_inc(v_size_5622_);
v_name_5623_ = lean_ctor_get(v_toThread_5610_, 0);
v_processType_5624_ = lean_ctor_get(v_toThread_5610_, 1);
v_isMainThread_5625_ = lean_ctor_get_uint8(v_toThread_5610_, sizeof(void*)*10);
v_samples_5626_ = lean_ctor_get(v_toThread_5610_, 2);
v_markers_5627_ = lean_ctor_get(v_toThread_5610_, 3);
v_stackTable_5628_ = lean_ctor_get(v_toThread_5610_, 4);
v_frameTable_5629_ = lean_ctor_get(v_toThread_5610_, 5);
v_resourceTable_5630_ = lean_ctor_get(v_toThread_5610_, 6);
v_nativeSymbols_5631_ = lean_ctor_get(v_toThread_5610_, 7);
v_stringArray_5632_ = lean_ctor_get(v_toThread_5610_, 8);
v_funcTable_5633_ = lean_ctor_get(v_toThread_5610_, 9);
v_isSharedCheck_5673_ = !lean_is_exclusive(v_toThread_5610_);
if (v_isSharedCheck_5673_ == 0)
{
v___x_5635_ = v_toThread_5610_;
v_isShared_5636_ = v_isSharedCheck_5673_;
goto v_resetjp_5634_;
}
else
{
lean_inc(v_funcTable_5633_);
lean_inc(v_stringArray_5632_);
lean_inc(v_nativeSymbols_5631_);
lean_inc(v_resourceTable_5630_);
lean_inc(v_frameTable_5629_);
lean_inc(v_stackTable_5628_);
lean_inc(v_markers_5627_);
lean_inc(v_samples_5626_);
lean_inc(v_processType_5624_);
lean_inc(v_name_5623_);
lean_dec(v_toThread_5610_);
v___x_5635_ = lean_box(0);
v_isShared_5636_ = v_isSharedCheck_5673_;
goto v_resetjp_5634_;
}
v_resetjp_5634_:
{
lean_object* v___x_5637_; lean_object* v___x_5638_; lean_object* v___x_5639_; lean_object* v_name_5640_; lean_object* v_resource_5641_; lean_object* v_fileName_5642_; lean_object* v_lineNumber_5643_; lean_object* v_columnNumber_5644_; lean_object* v_length_5645_; lean_object* v___x_5647_; uint8_t v_isShared_5648_; uint8_t v_isSharedCheck_5670_; 
v___x_5637_ = lean_unsigned_to_nat(1u);
v___x_5638_ = lean_obj_once(&l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__2, &l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__2_once, _init_l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__2);
lean_inc(v_size_5622_);
v___x_5639_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_5639_, 0, v___x_5638_);
lean_ctor_set(v___x_5639_, 1, v___x_5537_);
lean_ctor_set(v___x_5639_, 2, v___x_5618_);
lean_ctor_set(v___x_5639_, 3, v___x_5618_);
lean_ctor_set(v___x_5639_, 4, v_size_5622_);
lean_ctor_set(v___x_5639_, 5, v___x_5536_);
lean_ctor_set(v___x_5639_, 6, v___x_5536_);
lean_ctor_set(v___x_5639_, 7, v___x_5536_);
lean_ctor_set(v___x_5639_, 8, v___x_5618_);
lean_ctor_set(v___x_5639_, 9, v___x_5618_);
v_name_5640_ = lean_ctor_get(v_funcTable_5633_, 0);
v_resource_5641_ = lean_ctor_get(v_funcTable_5633_, 3);
v_fileName_5642_ = lean_ctor_get(v_funcTable_5633_, 4);
v_lineNumber_5643_ = lean_ctor_get(v_funcTable_5633_, 5);
v_columnNumber_5644_ = lean_ctor_get(v_funcTable_5633_, 6);
v_length_5645_ = lean_ctor_get(v_funcTable_5633_, 7);
v_isSharedCheck_5670_ = !lean_is_exclusive(v_funcTable_5633_);
if (v_isSharedCheck_5670_ == 0)
{
lean_object* v_unused_5671_; lean_object* v_unused_5672_; 
v_unused_5671_ = lean_ctor_get(v_funcTable_5633_, 2);
lean_dec(v_unused_5671_);
v_unused_5672_ = lean_ctor_get(v_funcTable_5633_, 1);
lean_dec(v_unused_5672_);
v___x_5647_ = v_funcTable_5633_;
v_isShared_5648_ = v_isSharedCheck_5670_;
goto v_resetjp_5646_;
}
else
{
lean_inc(v_length_5645_);
lean_inc(v_columnNumber_5644_);
lean_inc(v_lineNumber_5643_);
lean_inc(v_fileName_5642_);
lean_inc(v_resource_5641_);
lean_inc(v_name_5640_);
lean_dec(v_funcTable_5633_);
v___x_5647_ = lean_box(0);
v_isShared_5648_ = v_isSharedCheck_5670_;
goto v_resetjp_5646_;
}
v_resetjp_5646_:
{
lean_object* v___x_5649_; lean_object* v___x_5650_; lean_object* v___x_5651_; lean_object* v___x_5652_; lean_object* v___x_5653_; lean_object* v___x_5654_; lean_object* v___x_5655_; lean_object* v___x_5656_; lean_object* v___x_5658_; 
v___x_5649_ = l_Lean_Firefox_FrameTable_push(v_frameTable_5629_, v___x_5639_);
lean_inc(v_fst_5608_);
v___x_5650_ = lean_array_push(v_name_5640_, v_fst_5608_);
v___x_5651_ = ((lean_object*)(l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__3));
v___x_5652_ = lean_array_push(v_resource_5641_, v___x_5638_);
v___x_5653_ = lean_array_push(v_fileName_5642_, v___x_5618_);
v___x_5654_ = lean_array_push(v_lineNumber_5643_, v___x_5618_);
v___x_5655_ = lean_array_push(v_columnNumber_5644_, v___x_5618_);
v___x_5656_ = lean_nat_add(v_length_5645_, v___x_5637_);
lean_dec(v_length_5645_);
if (v_isShared_5648_ == 0)
{
lean_ctor_set(v___x_5647_, 7, v___x_5656_);
lean_ctor_set(v___x_5647_, 6, v___x_5655_);
lean_ctor_set(v___x_5647_, 5, v___x_5654_);
lean_ctor_set(v___x_5647_, 4, v___x_5653_);
lean_ctor_set(v___x_5647_, 3, v___x_5652_);
lean_ctor_set(v___x_5647_, 2, v___x_5651_);
lean_ctor_set(v___x_5647_, 1, v___x_5651_);
lean_ctor_set(v___x_5647_, 0, v___x_5650_);
v___x_5658_ = v___x_5647_;
goto v_reusejp_5657_;
}
else
{
lean_object* v_reuseFailAlloc_5669_; 
v_reuseFailAlloc_5669_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_5669_, 0, v___x_5650_);
lean_ctor_set(v_reuseFailAlloc_5669_, 1, v___x_5651_);
lean_ctor_set(v_reuseFailAlloc_5669_, 2, v___x_5651_);
lean_ctor_set(v_reuseFailAlloc_5669_, 3, v___x_5652_);
lean_ctor_set(v_reuseFailAlloc_5669_, 4, v___x_5653_);
lean_ctor_set(v_reuseFailAlloc_5669_, 5, v___x_5654_);
lean_ctor_set(v_reuseFailAlloc_5669_, 6, v___x_5655_);
lean_ctor_set(v_reuseFailAlloc_5669_, 7, v___x_5656_);
v___x_5658_ = v_reuseFailAlloc_5669_;
goto v_reusejp_5657_;
}
v_reusejp_5657_:
{
lean_object* v___x_5660_; 
if (v_isShared_5636_ == 0)
{
lean_ctor_set(v___x_5635_, 9, v___x_5658_);
lean_ctor_set(v___x_5635_, 5, v___x_5649_);
v___x_5660_ = v___x_5635_;
goto v_reusejp_5659_;
}
else
{
lean_object* v_reuseFailAlloc_5668_; 
v_reuseFailAlloc_5668_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_5668_, 0, v_name_5623_);
lean_ctor_set(v_reuseFailAlloc_5668_, 1, v_processType_5624_);
lean_ctor_set(v_reuseFailAlloc_5668_, 2, v_samples_5626_);
lean_ctor_set(v_reuseFailAlloc_5668_, 3, v_markers_5627_);
lean_ctor_set(v_reuseFailAlloc_5668_, 4, v_stackTable_5628_);
lean_ctor_set(v_reuseFailAlloc_5668_, 5, v___x_5649_);
lean_ctor_set(v_reuseFailAlloc_5668_, 6, v_resourceTable_5630_);
lean_ctor_set(v_reuseFailAlloc_5668_, 7, v_nativeSymbols_5631_);
lean_ctor_set(v_reuseFailAlloc_5668_, 8, v_stringArray_5632_);
lean_ctor_set(v_reuseFailAlloc_5668_, 9, v___x_5658_);
lean_ctor_set_uint8(v_reuseFailAlloc_5668_, sizeof(void*)*10, v_isMainThread_5625_);
v___x_5660_ = v_reuseFailAlloc_5668_;
goto v_reusejp_5659_;
}
v_reusejp_5659_:
{
lean_object* v___x_5661_; lean_object* v___x_5663_; 
lean_inc(v_size_5622_);
v___x_5661_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4___redArg(v_funcMap_5612_, v_fst_5608_, v_size_5622_);
lean_inc_ref(v_stackMap_5613_);
lean_inc_ref(v___x_5661_);
lean_inc_ref(v_stringMap_5611_);
lean_inc_ref(v___x_5660_);
if (v_isShared_5617_ == 0)
{
lean_ctor_set(v___x_5616_, 2, v___x_5661_);
lean_ctor_set(v___x_5616_, 0, v___x_5660_);
v___x_5663_ = v___x_5616_;
goto v_reusejp_5662_;
}
else
{
lean_object* v_reuseFailAlloc_5667_; 
v_reuseFailAlloc_5667_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v_reuseFailAlloc_5667_, 0, v___x_5660_);
lean_ctor_set(v_reuseFailAlloc_5667_, 1, v_stringMap_5611_);
lean_ctor_set(v_reuseFailAlloc_5667_, 2, v___x_5661_);
lean_ctor_set(v_reuseFailAlloc_5667_, 3, v_stackMap_5613_);
lean_ctor_set_float(v_reuseFailAlloc_5667_, sizeof(void*)*4, v_lastTime_5614_);
v___x_5663_ = v_reuseFailAlloc_5667_;
goto v_reusejp_5662_;
}
v_reusejp_5662_:
{
lean_object* v___x_5665_; 
lean_inc_ref(v_sampleMap_5609_);
if (v_isShared_5621_ == 0)
{
lean_ctor_set(v___x_5620_, 0, v___x_5663_);
v___x_5665_ = v___x_5620_;
goto v_reusejp_5664_;
}
else
{
lean_object* v_reuseFailAlloc_5666_; 
v_reuseFailAlloc_5666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5666_, 0, v___x_5663_);
lean_ctor_set(v_reuseFailAlloc_5666_, 1, v_sampleMap_5609_);
v___x_5665_ = v_reuseFailAlloc_5666_;
goto v_reusejp_5664_;
}
v_reusejp_5664_:
{
v___y_5539_ = v_fst_5597_;
v_fst_5540_ = v_size_5622_;
v_snd_5541_ = v___x_5665_;
v_toThread_5542_ = v___x_5660_;
v_stringMap_5543_ = v_stringMap_5611_;
v_funcMap_5544_ = v___x_5661_;
v_stackMap_5545_ = v_stackMap_5613_;
v_lastTime_5546_ = v_lastTime_5614_;
v_sampleMap_5547_ = v_sampleMap_5609_;
goto v___jp_5538_;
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
lean_object* v_val_5677_; 
lean_del_object(v___x_5616_);
lean_dec(v_fst_5608_);
v_val_5677_ = lean_ctor_get(v___x_5618_, 0);
lean_inc(v_val_5677_);
lean_dec_ref_known(v___x_5618_, 1);
v___y_5539_ = v_fst_5597_;
v_fst_5540_ = v_val_5677_;
v_snd_5541_ = v_snd_5606_;
v_toThread_5542_ = v_toThread_5610_;
v_stringMap_5543_ = v_stringMap_5611_;
v_funcMap_5544_ = v_funcMap_5612_;
v_stackMap_5545_ = v_stackMap_5613_;
v_lastTime_5546_ = v_lastTime_5614_;
v_sampleMap_5547_ = v_sampleMap_5609_;
goto v___jp_5538_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideStacks___boxed(lean_object* v_add_5691_, lean_object* v_oldStackIdx_5692_, lean_object* v_a_5693_){
_start:
{
lean_object* v_res_5694_; 
v_res_5694_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideStacks(v_add_5691_, v_oldStackIdx_5692_, v_a_5693_);
lean_dec(v_oldStackIdx_5692_);
lean_dec_ref(v_add_5691_);
return v_res_5694_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg___boxed__const__1(void){
_start:
{
double v___x_5695_; lean_object* v___x_5696_; 
v___x_5695_ = l_Lean_Firefox_instInhabitedMilliseconds_default;
v___x_5696_ = lean_box_float(v___x_5695_);
return v___x_5696_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg(lean_object* v_upperBound_5697_, lean_object* v___x_5698_, lean_object* v_add_5699_, lean_object* v_a_5700_, lean_object* v_b_5701_, lean_object* v___y_5702_){
_start:
{
lean_object* v_a_5704_; lean_object* v_snd_5705_; uint8_t v___x_5709_; 
v___x_5709_ = lean_nat_dec_lt(v_a_5700_, v_upperBound_5697_);
if (v___x_5709_ == 0)
{
lean_object* v___x_5710_; 
lean_dec(v_a_5700_);
v___x_5710_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5710_, 0, v_b_5701_);
lean_ctor_set(v___x_5710_, 1, v___y_5702_);
return v___x_5710_;
}
else
{
lean_object* v_stack_5711_; lean_object* v_weight_5712_; lean_object* v___x_5713_; lean_object* v___x_5714_; lean_object* v___x_5715_; lean_object* v_snd_5716_; lean_object* v_fst_5717_; lean_object* v_toThreadWithMaps_5718_; lean_object* v_sampleMap_5719_; lean_object* v___x_5721_; uint8_t v_isShared_5722_; uint8_t v_isSharedCheck_5850_; 
v_stack_5711_ = lean_ctor_get(v___x_5698_, 0);
v_weight_5712_ = lean_ctor_get(v___x_5698_, 2);
v___x_5713_ = lean_unsigned_to_nat(0u);
v___x_5714_ = lean_array_get_borrowed(v___x_5713_, v_stack_5711_, v_a_5700_);
v___x_5715_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideStacks(v_add_5699_, v___x_5714_, v___y_5702_);
v_snd_5716_ = lean_ctor_get(v___x_5715_, 1);
lean_inc(v_snd_5716_);
v_fst_5717_ = lean_ctor_get(v___x_5715_, 0);
lean_inc(v_fst_5717_);
lean_dec_ref(v___x_5715_);
v_toThreadWithMaps_5718_ = lean_ctor_get(v_snd_5716_, 0);
v_sampleMap_5719_ = lean_ctor_get(v_snd_5716_, 1);
v_isSharedCheck_5850_ = !lean_is_exclusive(v_snd_5716_);
if (v_isSharedCheck_5850_ == 0)
{
v___x_5721_ = v_snd_5716_;
v_isShared_5722_ = v_isSharedCheck_5850_;
goto v_resetjp_5720_;
}
else
{
lean_inc(v_sampleMap_5719_);
lean_inc(v_toThreadWithMaps_5718_);
lean_dec(v_snd_5716_);
v___x_5721_ = lean_box(0);
v_isShared_5722_ = v_isSharedCheck_5850_;
goto v_resetjp_5720_;
}
v_resetjp_5720_:
{
lean_object* v___x_5723_; lean_object* v___x_5724_; 
v___x_5723_ = lean_box(0);
v___x_5724_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3___redArg(v_sampleMap_5719_, v_fst_5717_);
if (lean_obj_tag(v___x_5724_) == 0)
{
lean_object* v_toThread_5725_; lean_object* v_samples_5726_; lean_object* v_stringMap_5727_; lean_object* v_funcMap_5728_; lean_object* v_stackMap_5729_; double v_lastTime_5730_; lean_object* v___x_5732_; uint8_t v_isShared_5733_; uint8_t v_isSharedCheck_5790_; 
v_toThread_5725_ = lean_ctor_get(v_toThreadWithMaps_5718_, 0);
lean_inc_ref(v_toThread_5725_);
v_samples_5726_ = lean_ctor_get(v_toThread_5725_, 2);
lean_inc_ref(v_samples_5726_);
v_stringMap_5727_ = lean_ctor_get(v_toThreadWithMaps_5718_, 1);
v_funcMap_5728_ = lean_ctor_get(v_toThreadWithMaps_5718_, 2);
v_stackMap_5729_ = lean_ctor_get(v_toThreadWithMaps_5718_, 3);
v_lastTime_5730_ = lean_ctor_get_float(v_toThreadWithMaps_5718_, sizeof(void*)*4);
v_isSharedCheck_5790_ = !lean_is_exclusive(v_toThreadWithMaps_5718_);
if (v_isSharedCheck_5790_ == 0)
{
lean_object* v_unused_5791_; 
v_unused_5791_ = lean_ctor_get(v_toThreadWithMaps_5718_, 0);
lean_dec(v_unused_5791_);
v___x_5732_ = v_toThreadWithMaps_5718_;
v_isShared_5733_ = v_isSharedCheck_5790_;
goto v_resetjp_5731_;
}
else
{
lean_inc(v_stackMap_5729_);
lean_inc(v_funcMap_5728_);
lean_inc(v_stringMap_5727_);
lean_dec(v_toThreadWithMaps_5718_);
v___x_5732_ = lean_box(0);
v_isShared_5733_ = v_isSharedCheck_5790_;
goto v_resetjp_5731_;
}
v_resetjp_5731_:
{
lean_object* v_name_5734_; lean_object* v_processType_5735_; uint8_t v_isMainThread_5736_; lean_object* v_markers_5737_; lean_object* v_stackTable_5738_; lean_object* v_frameTable_5739_; lean_object* v_resourceTable_5740_; lean_object* v_nativeSymbols_5741_; lean_object* v_stringArray_5742_; lean_object* v_funcTable_5743_; lean_object* v___x_5745_; uint8_t v_isShared_5746_; uint8_t v_isSharedCheck_5788_; 
v_name_5734_ = lean_ctor_get(v_toThread_5725_, 0);
v_processType_5735_ = lean_ctor_get(v_toThread_5725_, 1);
v_isMainThread_5736_ = lean_ctor_get_uint8(v_toThread_5725_, sizeof(void*)*10);
v_markers_5737_ = lean_ctor_get(v_toThread_5725_, 3);
v_stackTable_5738_ = lean_ctor_get(v_toThread_5725_, 4);
v_frameTable_5739_ = lean_ctor_get(v_toThread_5725_, 5);
v_resourceTable_5740_ = lean_ctor_get(v_toThread_5725_, 6);
v_nativeSymbols_5741_ = lean_ctor_get(v_toThread_5725_, 7);
v_stringArray_5742_ = lean_ctor_get(v_toThread_5725_, 8);
v_funcTable_5743_ = lean_ctor_get(v_toThread_5725_, 9);
v_isSharedCheck_5788_ = !lean_is_exclusive(v_toThread_5725_);
if (v_isSharedCheck_5788_ == 0)
{
lean_object* v_unused_5789_; 
v_unused_5789_ = lean_ctor_get(v_toThread_5725_, 2);
lean_dec(v_unused_5789_);
v___x_5745_ = v_toThread_5725_;
v_isShared_5746_ = v_isSharedCheck_5788_;
goto v_resetjp_5744_;
}
else
{
lean_inc(v_funcTable_5743_);
lean_inc(v_stringArray_5742_);
lean_inc(v_nativeSymbols_5741_);
lean_inc(v_resourceTable_5740_);
lean_inc(v_frameTable_5739_);
lean_inc(v_stackTable_5738_);
lean_inc(v_markers_5737_);
lean_inc(v_processType_5735_);
lean_inc(v_name_5734_);
lean_dec(v_toThread_5725_);
v___x_5745_ = lean_box(0);
v_isShared_5746_ = v_isSharedCheck_5788_;
goto v_resetjp_5744_;
}
v_resetjp_5744_:
{
lean_object* v_stack_5747_; lean_object* v_time_5748_; lean_object* v_weight_5749_; lean_object* v_threadCPUDelta_5750_; lean_object* v_length_5751_; lean_object* v___x_5753_; uint8_t v_isShared_5754_; uint8_t v_isSharedCheck_5786_; 
v_stack_5747_ = lean_ctor_get(v_samples_5726_, 0);
v_time_5748_ = lean_ctor_get(v_samples_5726_, 1);
v_weight_5749_ = lean_ctor_get(v_samples_5726_, 2);
v_threadCPUDelta_5750_ = lean_ctor_get(v_samples_5726_, 4);
v_length_5751_ = lean_ctor_get(v_samples_5726_, 5);
v_isSharedCheck_5786_ = !lean_is_exclusive(v_samples_5726_);
if (v_isSharedCheck_5786_ == 0)
{
lean_object* v_unused_5787_; 
v_unused_5787_ = lean_ctor_get(v_samples_5726_, 3);
lean_dec(v_unused_5787_);
v___x_5753_ = v_samples_5726_;
v_isShared_5754_ = v_isSharedCheck_5786_;
goto v_resetjp_5752_;
}
else
{
lean_inc(v_length_5751_);
lean_inc(v_threadCPUDelta_5750_);
lean_inc(v_weight_5749_);
lean_inc(v_time_5748_);
lean_inc(v_stack_5747_);
lean_dec(v_samples_5726_);
v___x_5753_ = lean_box(0);
v_isShared_5754_ = v_isSharedCheck_5786_;
goto v_resetjp_5752_;
}
v_resetjp_5752_:
{
lean_object* v_size_5755_; lean_object* v___x_5756_; lean_object* v___x_5757_; double v___x_5758_; double v___x_5759_; double v___x_5760_; lean_object* v___x_5761_; lean_object* v___x_5762_; lean_object* v___x_5763_; lean_object* v___x_5764_; lean_object* v___x_5765_; lean_object* v___x_5766_; lean_object* v___x_5767_; lean_object* v___x_5768_; double v___x_5769_; lean_object* v___x_5770_; lean_object* v___x_5771_; lean_object* v___x_5772_; lean_object* v___x_5774_; 
v_size_5755_ = lean_ctor_get(v_sampleMap_5719_, 0);
lean_inc(v_size_5755_);
v___x_5756_ = lean_array_get_size(v_time_5748_);
lean_inc(v_fst_5717_);
v___x_5757_ = lean_array_push(v_stack_5747_, v_fst_5717_);
v___x_5758_ = lean_float_of_nat(v___x_5756_);
v___x_5759_ = lean_float_once(&l_Lean_Firefox_instCoeFloatMilliseconds___lam__0___closed__0, &l_Lean_Firefox_instCoeFloatMilliseconds___lam__0___closed__0_once, _init_l_Lean_Firefox_instCoeFloatMilliseconds___lam__0___closed__0);
v___x_5760_ = lean_float_mul(v___x_5758_, v___x_5759_);
v___x_5761_ = lean_box_float(v___x_5760_);
v___x_5762_ = lean_array_push(v_time_5748_, v___x_5761_);
v___x_5763_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg___boxed__const__1;
v___x_5764_ = lean_array_get_borrowed(v___x_5763_, v_weight_5712_, v_a_5700_);
lean_inc(v___x_5764_);
v___x_5765_ = lean_array_push(v_weight_5749_, v___x_5764_);
v___x_5766_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___closed__0));
v___x_5767_ = lean_unsigned_to_nat(10u);
v___x_5768_ = lean_unsigned_to_nat(1u);
v___x_5769_ = l_Float_ofScientific(v___x_5767_, v___x_5709_, v___x_5768_);
v___x_5770_ = lean_box_float(v___x_5769_);
v___x_5771_ = lean_array_push(v_threadCPUDelta_5750_, v___x_5770_);
v___x_5772_ = lean_nat_add(v_length_5751_, v___x_5768_);
lean_dec(v_length_5751_);
if (v_isShared_5754_ == 0)
{
lean_ctor_set(v___x_5753_, 5, v___x_5772_);
lean_ctor_set(v___x_5753_, 4, v___x_5771_);
lean_ctor_set(v___x_5753_, 3, v___x_5766_);
lean_ctor_set(v___x_5753_, 2, v___x_5765_);
lean_ctor_set(v___x_5753_, 1, v___x_5762_);
lean_ctor_set(v___x_5753_, 0, v___x_5757_);
v___x_5774_ = v___x_5753_;
goto v_reusejp_5773_;
}
else
{
lean_object* v_reuseFailAlloc_5785_; 
v_reuseFailAlloc_5785_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_5785_, 0, v___x_5757_);
lean_ctor_set(v_reuseFailAlloc_5785_, 1, v___x_5762_);
lean_ctor_set(v_reuseFailAlloc_5785_, 2, v___x_5765_);
lean_ctor_set(v_reuseFailAlloc_5785_, 3, v___x_5766_);
lean_ctor_set(v_reuseFailAlloc_5785_, 4, v___x_5771_);
lean_ctor_set(v_reuseFailAlloc_5785_, 5, v___x_5772_);
v___x_5774_ = v_reuseFailAlloc_5785_;
goto v_reusejp_5773_;
}
v_reusejp_5773_:
{
lean_object* v___x_5775_; lean_object* v___x_5777_; 
v___x_5775_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4___redArg(v_sampleMap_5719_, v_fst_5717_, v_size_5755_);
if (v_isShared_5746_ == 0)
{
lean_ctor_set(v___x_5745_, 2, v___x_5774_);
v___x_5777_ = v___x_5745_;
goto v_reusejp_5776_;
}
else
{
lean_object* v_reuseFailAlloc_5784_; 
v_reuseFailAlloc_5784_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_5784_, 0, v_name_5734_);
lean_ctor_set(v_reuseFailAlloc_5784_, 1, v_processType_5735_);
lean_ctor_set(v_reuseFailAlloc_5784_, 2, v___x_5774_);
lean_ctor_set(v_reuseFailAlloc_5784_, 3, v_markers_5737_);
lean_ctor_set(v_reuseFailAlloc_5784_, 4, v_stackTable_5738_);
lean_ctor_set(v_reuseFailAlloc_5784_, 5, v_frameTable_5739_);
lean_ctor_set(v_reuseFailAlloc_5784_, 6, v_resourceTable_5740_);
lean_ctor_set(v_reuseFailAlloc_5784_, 7, v_nativeSymbols_5741_);
lean_ctor_set(v_reuseFailAlloc_5784_, 8, v_stringArray_5742_);
lean_ctor_set(v_reuseFailAlloc_5784_, 9, v_funcTable_5743_);
lean_ctor_set_uint8(v_reuseFailAlloc_5784_, sizeof(void*)*10, v_isMainThread_5736_);
v___x_5777_ = v_reuseFailAlloc_5784_;
goto v_reusejp_5776_;
}
v_reusejp_5776_:
{
lean_object* v___x_5779_; 
if (v_isShared_5733_ == 0)
{
lean_ctor_set(v___x_5732_, 0, v___x_5777_);
v___x_5779_ = v___x_5732_;
goto v_reusejp_5778_;
}
else
{
lean_object* v_reuseFailAlloc_5783_; 
v_reuseFailAlloc_5783_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v_reuseFailAlloc_5783_, 0, v___x_5777_);
lean_ctor_set(v_reuseFailAlloc_5783_, 1, v_stringMap_5727_);
lean_ctor_set(v_reuseFailAlloc_5783_, 2, v_funcMap_5728_);
lean_ctor_set(v_reuseFailAlloc_5783_, 3, v_stackMap_5729_);
lean_ctor_set_float(v_reuseFailAlloc_5783_, sizeof(void*)*4, v_lastTime_5730_);
v___x_5779_ = v_reuseFailAlloc_5783_;
goto v_reusejp_5778_;
}
v_reusejp_5778_:
{
lean_object* v___x_5781_; 
if (v_isShared_5722_ == 0)
{
lean_ctor_set(v___x_5721_, 1, v___x_5775_);
lean_ctor_set(v___x_5721_, 0, v___x_5779_);
v___x_5781_ = v___x_5721_;
goto v_reusejp_5780_;
}
else
{
lean_object* v_reuseFailAlloc_5782_; 
v_reuseFailAlloc_5782_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5782_, 0, v___x_5779_);
lean_ctor_set(v_reuseFailAlloc_5782_, 1, v___x_5775_);
v___x_5781_ = v_reuseFailAlloc_5782_;
goto v_reusejp_5780_;
}
v_reusejp_5780_:
{
v_a_5704_ = v___x_5723_;
v_snd_5705_ = v___x_5781_;
goto v___jp_5703_;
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
lean_object* v_toThread_5792_; lean_object* v_samples_5793_; lean_object* v_val_5794_; lean_object* v_stringMap_5795_; lean_object* v_funcMap_5796_; lean_object* v_stackMap_5797_; double v_lastTime_5798_; lean_object* v___x_5800_; uint8_t v_isShared_5801_; uint8_t v_isSharedCheck_5848_; 
lean_dec(v_fst_5717_);
v_toThread_5792_ = lean_ctor_get(v_toThreadWithMaps_5718_, 0);
lean_inc_ref(v_toThread_5792_);
v_samples_5793_ = lean_ctor_get(v_toThread_5792_, 2);
lean_inc_ref(v_samples_5793_);
v_val_5794_ = lean_ctor_get(v___x_5724_, 0);
lean_inc(v_val_5794_);
lean_dec_ref_known(v___x_5724_, 1);
v_stringMap_5795_ = lean_ctor_get(v_toThreadWithMaps_5718_, 1);
v_funcMap_5796_ = lean_ctor_get(v_toThreadWithMaps_5718_, 2);
v_stackMap_5797_ = lean_ctor_get(v_toThreadWithMaps_5718_, 3);
v_lastTime_5798_ = lean_ctor_get_float(v_toThreadWithMaps_5718_, sizeof(void*)*4);
v_isSharedCheck_5848_ = !lean_is_exclusive(v_toThreadWithMaps_5718_);
if (v_isSharedCheck_5848_ == 0)
{
lean_object* v_unused_5849_; 
v_unused_5849_ = lean_ctor_get(v_toThreadWithMaps_5718_, 0);
lean_dec(v_unused_5849_);
v___x_5800_ = v_toThreadWithMaps_5718_;
v_isShared_5801_ = v_isSharedCheck_5848_;
goto v_resetjp_5799_;
}
else
{
lean_inc(v_stackMap_5797_);
lean_inc(v_funcMap_5796_);
lean_inc(v_stringMap_5795_);
lean_dec(v_toThreadWithMaps_5718_);
v___x_5800_ = lean_box(0);
v_isShared_5801_ = v_isSharedCheck_5848_;
goto v_resetjp_5799_;
}
v_resetjp_5799_:
{
lean_object* v_name_5802_; lean_object* v_processType_5803_; uint8_t v_isMainThread_5804_; lean_object* v_markers_5805_; lean_object* v_stackTable_5806_; lean_object* v_frameTable_5807_; lean_object* v_resourceTable_5808_; lean_object* v_nativeSymbols_5809_; lean_object* v_stringArray_5810_; lean_object* v_funcTable_5811_; lean_object* v___x_5813_; uint8_t v_isShared_5814_; uint8_t v_isSharedCheck_5846_; 
v_name_5802_ = lean_ctor_get(v_toThread_5792_, 0);
v_processType_5803_ = lean_ctor_get(v_toThread_5792_, 1);
v_isMainThread_5804_ = lean_ctor_get_uint8(v_toThread_5792_, sizeof(void*)*10);
v_markers_5805_ = lean_ctor_get(v_toThread_5792_, 3);
v_stackTable_5806_ = lean_ctor_get(v_toThread_5792_, 4);
v_frameTable_5807_ = lean_ctor_get(v_toThread_5792_, 5);
v_resourceTable_5808_ = lean_ctor_get(v_toThread_5792_, 6);
v_nativeSymbols_5809_ = lean_ctor_get(v_toThread_5792_, 7);
v_stringArray_5810_ = lean_ctor_get(v_toThread_5792_, 8);
v_funcTable_5811_ = lean_ctor_get(v_toThread_5792_, 9);
v_isSharedCheck_5846_ = !lean_is_exclusive(v_toThread_5792_);
if (v_isSharedCheck_5846_ == 0)
{
lean_object* v_unused_5847_; 
v_unused_5847_ = lean_ctor_get(v_toThread_5792_, 2);
lean_dec(v_unused_5847_);
v___x_5813_ = v_toThread_5792_;
v_isShared_5814_ = v_isSharedCheck_5846_;
goto v_resetjp_5812_;
}
else
{
lean_inc(v_funcTable_5811_);
lean_inc(v_stringArray_5810_);
lean_inc(v_nativeSymbols_5809_);
lean_inc(v_resourceTable_5808_);
lean_inc(v_frameTable_5807_);
lean_inc(v_stackTable_5806_);
lean_inc(v_markers_5805_);
lean_inc(v_processType_5803_);
lean_inc(v_name_5802_);
lean_dec(v_toThread_5792_);
v___x_5813_ = lean_box(0);
v_isShared_5814_ = v_isSharedCheck_5846_;
goto v_resetjp_5812_;
}
v_resetjp_5812_:
{
lean_object* v_stack_5815_; lean_object* v_time_5816_; lean_object* v_weight_5817_; lean_object* v_weightType_5818_; lean_object* v_threadCPUDelta_5819_; lean_object* v_length_5820_; lean_object* v___x_5822_; uint8_t v_isShared_5823_; uint8_t v_isSharedCheck_5845_; 
v_stack_5815_ = lean_ctor_get(v_samples_5793_, 0);
v_time_5816_ = lean_ctor_get(v_samples_5793_, 1);
v_weight_5817_ = lean_ctor_get(v_samples_5793_, 2);
v_weightType_5818_ = lean_ctor_get(v_samples_5793_, 3);
v_threadCPUDelta_5819_ = lean_ctor_get(v_samples_5793_, 4);
v_length_5820_ = lean_ctor_get(v_samples_5793_, 5);
v_isSharedCheck_5845_ = !lean_is_exclusive(v_samples_5793_);
if (v_isSharedCheck_5845_ == 0)
{
v___x_5822_ = v_samples_5793_;
v_isShared_5823_ = v_isSharedCheck_5845_;
goto v_resetjp_5821_;
}
else
{
lean_inc(v_length_5820_);
lean_inc(v_threadCPUDelta_5819_);
lean_inc(v_weightType_5818_);
lean_inc(v_weight_5817_);
lean_inc(v_time_5816_);
lean_inc(v_stack_5815_);
lean_dec(v_samples_5793_);
v___x_5822_ = lean_box(0);
v_isShared_5823_ = v_isSharedCheck_5845_;
goto v_resetjp_5821_;
}
v_resetjp_5821_:
{
lean_object* v___x_5824_; lean_object* v___x_5825_; lean_object* v___x_5826_; lean_object* v___x_5827_; double v___x_5828_; double v___x_5829_; double v___x_5830_; lean_object* v___x_5831_; lean_object* v___x_5832_; lean_object* v___x_5834_; 
v___x_5824_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg___boxed__const__1;
v___x_5825_ = lean_array_get_borrowed(v___x_5824_, v_weight_5817_, v_val_5794_);
v___x_5826_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg___boxed__const__1;
v___x_5827_ = lean_array_get_borrowed(v___x_5826_, v_weight_5712_, v_a_5700_);
v___x_5828_ = lean_unbox_float(v___x_5825_);
v___x_5829_ = lean_unbox_float(v___x_5827_);
v___x_5830_ = lean_float_add(v___x_5828_, v___x_5829_);
v___x_5831_ = lean_box_float(v___x_5830_);
v___x_5832_ = lean_array_set(v_weight_5817_, v_val_5794_, v___x_5831_);
lean_dec(v_val_5794_);
if (v_isShared_5823_ == 0)
{
lean_ctor_set(v___x_5822_, 2, v___x_5832_);
v___x_5834_ = v___x_5822_;
goto v_reusejp_5833_;
}
else
{
lean_object* v_reuseFailAlloc_5844_; 
v_reuseFailAlloc_5844_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_5844_, 0, v_stack_5815_);
lean_ctor_set(v_reuseFailAlloc_5844_, 1, v_time_5816_);
lean_ctor_set(v_reuseFailAlloc_5844_, 2, v___x_5832_);
lean_ctor_set(v_reuseFailAlloc_5844_, 3, v_weightType_5818_);
lean_ctor_set(v_reuseFailAlloc_5844_, 4, v_threadCPUDelta_5819_);
lean_ctor_set(v_reuseFailAlloc_5844_, 5, v_length_5820_);
v___x_5834_ = v_reuseFailAlloc_5844_;
goto v_reusejp_5833_;
}
v_reusejp_5833_:
{
lean_object* v___x_5836_; 
if (v_isShared_5814_ == 0)
{
lean_ctor_set(v___x_5813_, 2, v___x_5834_);
v___x_5836_ = v___x_5813_;
goto v_reusejp_5835_;
}
else
{
lean_object* v_reuseFailAlloc_5843_; 
v_reuseFailAlloc_5843_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_5843_, 0, v_name_5802_);
lean_ctor_set(v_reuseFailAlloc_5843_, 1, v_processType_5803_);
lean_ctor_set(v_reuseFailAlloc_5843_, 2, v___x_5834_);
lean_ctor_set(v_reuseFailAlloc_5843_, 3, v_markers_5805_);
lean_ctor_set(v_reuseFailAlloc_5843_, 4, v_stackTable_5806_);
lean_ctor_set(v_reuseFailAlloc_5843_, 5, v_frameTable_5807_);
lean_ctor_set(v_reuseFailAlloc_5843_, 6, v_resourceTable_5808_);
lean_ctor_set(v_reuseFailAlloc_5843_, 7, v_nativeSymbols_5809_);
lean_ctor_set(v_reuseFailAlloc_5843_, 8, v_stringArray_5810_);
lean_ctor_set(v_reuseFailAlloc_5843_, 9, v_funcTable_5811_);
lean_ctor_set_uint8(v_reuseFailAlloc_5843_, sizeof(void*)*10, v_isMainThread_5804_);
v___x_5836_ = v_reuseFailAlloc_5843_;
goto v_reusejp_5835_;
}
v_reusejp_5835_:
{
lean_object* v___x_5838_; 
if (v_isShared_5801_ == 0)
{
lean_ctor_set(v___x_5800_, 0, v___x_5836_);
v___x_5838_ = v___x_5800_;
goto v_reusejp_5837_;
}
else
{
lean_object* v_reuseFailAlloc_5842_; 
v_reuseFailAlloc_5842_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v_reuseFailAlloc_5842_, 0, v___x_5836_);
lean_ctor_set(v_reuseFailAlloc_5842_, 1, v_stringMap_5795_);
lean_ctor_set(v_reuseFailAlloc_5842_, 2, v_funcMap_5796_);
lean_ctor_set(v_reuseFailAlloc_5842_, 3, v_stackMap_5797_);
lean_ctor_set_float(v_reuseFailAlloc_5842_, sizeof(void*)*4, v_lastTime_5798_);
v___x_5838_ = v_reuseFailAlloc_5842_;
goto v_reusejp_5837_;
}
v_reusejp_5837_:
{
lean_object* v___x_5840_; 
if (v_isShared_5722_ == 0)
{
lean_ctor_set(v___x_5721_, 0, v___x_5838_);
v___x_5840_ = v___x_5721_;
goto v_reusejp_5839_;
}
else
{
lean_object* v_reuseFailAlloc_5841_; 
v_reuseFailAlloc_5841_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5841_, 0, v___x_5838_);
lean_ctor_set(v_reuseFailAlloc_5841_, 1, v_sampleMap_5719_);
v___x_5840_ = v_reuseFailAlloc_5841_;
goto v_reusejp_5839_;
}
v_reusejp_5839_:
{
v_a_5704_ = v___x_5723_;
v_snd_5705_ = v___x_5840_;
goto v___jp_5703_;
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
v___jp_5703_:
{
lean_object* v___x_5706_; lean_object* v___x_5707_; 
v___x_5706_ = lean_unsigned_to_nat(1u);
v___x_5707_ = lean_nat_add(v_a_5700_, v___x_5706_);
lean_dec(v_a_5700_);
v_a_5700_ = v___x_5707_;
v_b_5701_ = v_a_5704_;
v___y_5702_ = v_snd_5705_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg___boxed(lean_object* v_upperBound_5851_, lean_object* v___x_5852_, lean_object* v_add_5853_, lean_object* v_a_5854_, lean_object* v_b_5855_, lean_object* v___y_5856_){
_start:
{
lean_object* v_res_5857_; 
v_res_5857_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg(v_upperBound_5851_, v___x_5852_, v_add_5853_, v_a_5854_, v_b_5855_, v___y_5856_);
lean_dec_ref(v_add_5853_);
lean_dec_ref(v___x_5852_);
lean_dec(v_upperBound_5851_);
return v_res_5857_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples(lean_object* v_add_5858_, lean_object* v_a_5859_){
_start:
{
lean_object* v_samples_5860_; lean_object* v_length_5861_; lean_object* v___x_5862_; lean_object* v___x_5863_; lean_object* v___x_5864_; lean_object* v_snd_5865_; lean_object* v___x_5867_; uint8_t v_isShared_5868_; uint8_t v_isSharedCheck_5872_; 
v_samples_5860_ = lean_ctor_get(v_add_5858_, 2);
v_length_5861_ = lean_ctor_get(v_samples_5860_, 5);
v___x_5862_ = lean_unsigned_to_nat(0u);
v___x_5863_ = lean_box(0);
v___x_5864_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg(v_length_5861_, v_samples_5860_, v_add_5858_, v___x_5862_, v___x_5863_, v_a_5859_);
v_snd_5865_ = lean_ctor_get(v___x_5864_, 1);
v_isSharedCheck_5872_ = !lean_is_exclusive(v___x_5864_);
if (v_isSharedCheck_5872_ == 0)
{
lean_object* v_unused_5873_; 
v_unused_5873_ = lean_ctor_get(v___x_5864_, 0);
lean_dec(v_unused_5873_);
v___x_5867_ = v___x_5864_;
v_isShared_5868_ = v_isSharedCheck_5872_;
goto v_resetjp_5866_;
}
else
{
lean_inc(v_snd_5865_);
lean_dec(v___x_5864_);
v___x_5867_ = lean_box(0);
v_isShared_5868_ = v_isSharedCheck_5872_;
goto v_resetjp_5866_;
}
v_resetjp_5866_:
{
lean_object* v___x_5870_; 
if (v_isShared_5868_ == 0)
{
lean_ctor_set(v___x_5867_, 0, v___x_5863_);
v___x_5870_ = v___x_5867_;
goto v_reusejp_5869_;
}
else
{
lean_object* v_reuseFailAlloc_5871_; 
v_reuseFailAlloc_5871_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5871_, 0, v___x_5863_);
lean_ctor_set(v_reuseFailAlloc_5871_, 1, v_snd_5865_);
v___x_5870_ = v_reuseFailAlloc_5871_;
goto v_reusejp_5869_;
}
v_reusejp_5869_:
{
return v___x_5870_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples___boxed(lean_object* v_add_5874_, lean_object* v_a_5875_){
_start:
{
lean_object* v_res_5876_; 
v_res_5876_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples(v_add_5874_, v_a_5875_);
lean_dec_ref(v_add_5874_);
return v_res_5876_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0(lean_object* v_upperBound_5877_, lean_object* v___x_5878_, lean_object* v_add_5879_, lean_object* v_inst_5880_, lean_object* v_R_5881_, lean_object* v_a_5882_, lean_object* v_b_5883_, lean_object* v_c_5884_, lean_object* v___y_5885_){
_start:
{
lean_object* v___x_5886_; 
v___x_5886_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg(v_upperBound_5877_, v___x_5878_, v_add_5879_, v_a_5882_, v_b_5883_, v___y_5885_);
return v___x_5886_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___boxed(lean_object* v_upperBound_5887_, lean_object* v___x_5888_, lean_object* v_add_5889_, lean_object* v_inst_5890_, lean_object* v_R_5891_, lean_object* v_a_5892_, lean_object* v_b_5893_, lean_object* v_c_5894_, lean_object* v___y_5895_){
_start:
{
lean_object* v_res_5896_; 
v_res_5896_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0(v_upperBound_5887_, v___x_5888_, v_add_5889_, v_inst_5890_, v_R_5891_, v_a_5892_, v_b_5893_, v_c_5894_, v___y_5895_);
lean_dec_ref(v_add_5889_);
lean_dec_ref(v___x_5888_);
lean_dec(v_upperBound_5887_);
return v_res_5896_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads(lean_object* v_thread_5897_, lean_object* v_add_5898_){
_start:
{
lean_object* v___x_5899_; lean_object* v_snd_5900_; 
v___x_5899_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples(v_add_5898_, v_thread_5897_);
v_snd_5900_ = lean_ctor_get(v___x_5899_, 1);
lean_inc(v_snd_5900_);
lean_dec_ref(v___x_5899_);
return v_snd_5900_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads___boxed(lean_object* v_thread_5901_, lean_object* v_add_5902_){
_start:
{
lean_object* v_res_5903_; 
v_res_5903_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads(v_thread_5901_, v_add_5902_);
lean_dec_ref(v_add_5902_);
return v_res_5903_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_collide_spec__1(size_t v_sz_5904_, size_t v_i_5905_, lean_object* v_bs_5906_){
_start:
{
uint8_t v___x_5907_; 
v___x_5907_ = lean_usize_dec_lt(v_i_5905_, v_sz_5904_);
if (v___x_5907_ == 0)
{
return v_bs_5906_;
}
else
{
lean_object* v_v_5908_; lean_object* v_threads_5909_; lean_object* v___x_5910_; lean_object* v_bs_x27_5911_; size_t v___x_5912_; size_t v___x_5913_; lean_object* v___x_5914_; 
v_v_5908_ = lean_array_uget_borrowed(v_bs_5906_, v_i_5905_);
v_threads_5909_ = lean_ctor_get(v_v_5908_, 2);
lean_inc_ref(v_threads_5909_);
v___x_5910_ = lean_unsigned_to_nat(0u);
v_bs_x27_5911_ = lean_array_uset(v_bs_5906_, v_i_5905_, v___x_5910_);
v___x_5912_ = ((size_t)1ULL);
v___x_5913_ = lean_usize_add(v_i_5905_, v___x_5912_);
v___x_5914_ = lean_array_uset(v_bs_x27_5911_, v_i_5905_, v_threads_5909_);
v_i_5905_ = v___x_5913_;
v_bs_5906_ = v___x_5914_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_collide_spec__1___boxed(lean_object* v_sz_5916_, lean_object* v_i_5917_, lean_object* v_bs_5918_){
_start:
{
size_t v_sz_boxed_5919_; size_t v_i_boxed_5920_; lean_object* v_res_5921_; 
v_sz_boxed_5919_ = lean_unbox_usize(v_sz_5916_);
lean_dec(v_sz_5916_);
v_i_boxed_5920_ = lean_unbox_usize(v_i_5917_);
lean_dec(v_i_5917_);
v_res_5921_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_collide_spec__1(v_sz_boxed_5919_, v_i_boxed_5920_, v_bs_5918_);
return v_res_5921_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__0(lean_object* v_as_5922_, size_t v_i_5923_, size_t v_stop_5924_, lean_object* v_b_5925_){
_start:
{
uint8_t v___x_5926_; 
v___x_5926_ = lean_usize_dec_eq(v_i_5923_, v_stop_5924_);
if (v___x_5926_ == 0)
{
lean_object* v___x_5927_; lean_object* v___x_5928_; size_t v___x_5929_; size_t v___x_5930_; 
v___x_5927_ = lean_array_uget_borrowed(v_as_5922_, v_i_5923_);
v___x_5928_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads(v_b_5925_, v___x_5927_);
v___x_5929_ = ((size_t)1ULL);
v___x_5930_ = lean_usize_add(v_i_5923_, v___x_5929_);
v_i_5923_ = v___x_5930_;
v_b_5925_ = v___x_5928_;
goto _start;
}
else
{
return v_b_5925_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__0___boxed(lean_object* v_as_5932_, lean_object* v_i_5933_, lean_object* v_stop_5934_, lean_object* v_b_5935_){
_start:
{
size_t v_i_boxed_5936_; size_t v_stop_boxed_5937_; lean_object* v_res_5938_; 
v_i_boxed_5936_ = lean_unbox_usize(v_i_5933_);
lean_dec(v_i_5933_);
v_stop_boxed_5937_ = lean_unbox_usize(v_stop_5934_);
lean_dec(v_stop_5934_);
v_res_5938_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__0(v_as_5932_, v_i_boxed_5936_, v_stop_boxed_5937_, v_b_5935_);
lean_dec_ref(v_as_5932_);
return v_res_5938_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__2(lean_object* v_as_5939_, size_t v_i_5940_, size_t v_stop_5941_, lean_object* v_b_5942_){
_start:
{
uint8_t v___x_5943_; 
v___x_5943_ = lean_usize_dec_eq(v_i_5940_, v_stop_5941_);
if (v___x_5943_ == 0)
{
lean_object* v___x_5944_; lean_object* v___x_5945_; size_t v___x_5946_; size_t v___x_5947_; 
v___x_5944_ = lean_array_uget_borrowed(v_as_5939_, v_i_5940_);
v___x_5945_ = l_Array_append___redArg(v_b_5942_, v___x_5944_);
v___x_5946_ = ((size_t)1ULL);
v___x_5947_ = lean_usize_add(v_i_5940_, v___x_5946_);
v_i_5940_ = v___x_5947_;
v_b_5942_ = v___x_5945_;
goto _start;
}
else
{
return v_b_5942_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__2___boxed(lean_object* v_as_5949_, lean_object* v_i_5950_, lean_object* v_stop_5951_, lean_object* v_b_5952_){
_start:
{
size_t v_i_boxed_5953_; size_t v_stop_boxed_5954_; lean_object* v_res_5955_; 
v_i_boxed_5953_ = lean_unbox_usize(v_i_5950_);
lean_dec(v_i_5950_);
v_stop_boxed_5954_ = lean_unbox_usize(v_stop_5951_);
lean_dec(v_stop_5951_);
v_res_5955_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__2(v_as_5949_, v_i_boxed_5953_, v_stop_boxed_5954_, v_b_5952_);
lean_dec_ref(v_as_5949_);
return v_res_5955_;
}
}
static lean_object* _init_l_Lean_Firefox_Profile_collide___closed__1(void){
_start:
{
lean_object* v___x_5957_; lean_object* v___x_5958_; 
v___x_5957_ = ((lean_object*)(l_Lean_Firefox_Profile_collide___closed__0));
v___x_5958_ = l_Lean_Firefox_Thread_new(v___x_5957_);
return v___x_5958_;
}
}
static lean_object* _init_l_Lean_Firefox_Profile_collide___closed__2(void){
_start:
{
double v___x_5959_; lean_object* v___x_5960_; lean_object* v___x_5961_; lean_object* v___x_5962_; 
v___x_5959_ = lean_float_once(&l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f___closed__0, &l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f___closed__0_once, _init_l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f___closed__0);
v___x_5960_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7);
v___x_5961_ = lean_obj_once(&l_Lean_Firefox_Profile_collide___closed__1, &l_Lean_Firefox_Profile_collide___closed__1_once, _init_l_Lean_Firefox_Profile_collide___closed__1);
v___x_5962_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v___x_5962_, 0, v___x_5961_);
lean_ctor_set(v___x_5962_, 1, v___x_5960_);
lean_ctor_set(v___x_5962_, 2, v___x_5960_);
lean_ctor_set(v___x_5962_, 3, v___x_5960_);
lean_ctor_set_float(v___x_5962_, sizeof(void*)*4, v___x_5959_);
return v___x_5962_;
}
}
static lean_object* _init_l_Lean_Firefox_Profile_collide___closed__3(void){
_start:
{
lean_object* v___x_5963_; lean_object* v___x_5964_; lean_object* v___x_5965_; 
v___x_5963_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7);
v___x_5964_ = lean_obj_once(&l_Lean_Firefox_Profile_collide___closed__2, &l_Lean_Firefox_Profile_collide___closed__2_once, _init_l_Lean_Firefox_Profile_collide___closed__2);
v___x_5965_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5965_, 0, v___x_5964_);
lean_ctor_set(v___x_5965_, 1, v___x_5963_);
return v___x_5965_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_Profile_collide(lean_object* v_ps_5968_){
_start:
{
lean_object* v___x_5969_; lean_object* v___x_5970_; uint8_t v___x_5971_; 
v___x_5969_ = lean_unsigned_to_nat(0u);
v___x_5970_ = lean_array_get_size(v_ps_5968_);
v___x_5971_ = lean_nat_dec_lt(v___x_5969_, v___x_5970_);
if (v___x_5971_ == 0)
{
lean_object* v___x_5972_; 
lean_dec_ref(v_ps_5968_);
v___x_5972_ = lean_box(0);
return v___x_5972_;
}
else
{
lean_object* v___x_5973_; lean_object* v___y_5975_; lean_object* v___x_5992_; lean_object* v___y_5994_; size_t v_sz_6000_; size_t v___x_6001_; lean_object* v___x_6002_; lean_object* v___x_6003_; lean_object* v___x_6004_; uint8_t v___x_6005_; 
v___x_5973_ = lean_array_fget(v_ps_5968_, v___x_5969_);
v___x_5992_ = lean_obj_once(&l_Lean_Firefox_Profile_collide___closed__3, &l_Lean_Firefox_Profile_collide___closed__3_once, _init_l_Lean_Firefox_Profile_collide___closed__3);
v_sz_6000_ = lean_array_size(v_ps_5968_);
v___x_6001_ = ((size_t)0ULL);
v___x_6002_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_collide_spec__1(v_sz_6000_, v___x_6001_, v_ps_5968_);
v___x_6003_ = ((lean_object*)(l_Lean_Firefox_Profile_collide___closed__4));
v___x_6004_ = lean_array_get_size(v___x_6002_);
v___x_6005_ = lean_nat_dec_lt(v___x_5969_, v___x_6004_);
if (v___x_6005_ == 0)
{
lean_dec_ref(v___x_6002_);
v___y_5994_ = v___x_6003_;
goto v___jp_5993_;
}
else
{
size_t v___x_6006_; lean_object* v___x_6007_; 
v___x_6006_ = lean_usize_of_nat(v___x_6004_);
v___x_6007_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__2(v___x_6002_, v___x_6001_, v___x_6006_, v___x_6003_);
lean_dec_ref(v___x_6002_);
v___y_5994_ = v___x_6007_;
goto v___jp_5993_;
}
v___jp_5974_:
{
lean_object* v_toThreadWithMaps_5976_; lean_object* v_meta_5977_; lean_object* v_libs_5978_; lean_object* v___x_5980_; uint8_t v_isShared_5981_; uint8_t v_isSharedCheck_5990_; 
v_toThreadWithMaps_5976_ = lean_ctor_get(v___y_5975_, 0);
lean_inc_ref(v_toThreadWithMaps_5976_);
lean_dec_ref(v___y_5975_);
v_meta_5977_ = lean_ctor_get(v___x_5973_, 0);
v_libs_5978_ = lean_ctor_get(v___x_5973_, 1);
v_isSharedCheck_5990_ = !lean_is_exclusive(v___x_5973_);
if (v_isSharedCheck_5990_ == 0)
{
lean_object* v_unused_5991_; 
v_unused_5991_ = lean_ctor_get(v___x_5973_, 2);
lean_dec(v_unused_5991_);
v___x_5980_ = v___x_5973_;
v_isShared_5981_ = v_isSharedCheck_5990_;
goto v_resetjp_5979_;
}
else
{
lean_inc(v_libs_5978_);
lean_inc(v_meta_5977_);
lean_dec(v___x_5973_);
v___x_5980_ = lean_box(0);
v_isShared_5981_ = v_isSharedCheck_5990_;
goto v_resetjp_5979_;
}
v_resetjp_5979_:
{
lean_object* v_toThread_5982_; lean_object* v___x_5983_; lean_object* v___x_5984_; lean_object* v___x_5985_; lean_object* v___x_5987_; 
v_toThread_5982_ = lean_ctor_get(v_toThreadWithMaps_5976_, 0);
lean_inc_ref(v_toThread_5982_);
lean_dec_ref(v_toThreadWithMaps_5976_);
v___x_5983_ = lean_unsigned_to_nat(1u);
v___x_5984_ = lean_mk_empty_array_with_capacity(v___x_5983_);
v___x_5985_ = lean_array_push(v___x_5984_, v_toThread_5982_);
if (v_isShared_5981_ == 0)
{
lean_ctor_set(v___x_5980_, 2, v___x_5985_);
v___x_5987_ = v___x_5980_;
goto v_reusejp_5986_;
}
else
{
lean_object* v_reuseFailAlloc_5989_; 
v_reuseFailAlloc_5989_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5989_, 0, v_meta_5977_);
lean_ctor_set(v_reuseFailAlloc_5989_, 1, v_libs_5978_);
lean_ctor_set(v_reuseFailAlloc_5989_, 2, v___x_5985_);
v___x_5987_ = v_reuseFailAlloc_5989_;
goto v_reusejp_5986_;
}
v_reusejp_5986_:
{
lean_object* v___x_5988_; 
v___x_5988_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5988_, 0, v___x_5987_);
return v___x_5988_;
}
}
}
v___jp_5993_:
{
lean_object* v___x_5995_; uint8_t v___x_5996_; 
v___x_5995_ = lean_array_get_size(v___y_5994_);
v___x_5996_ = lean_nat_dec_lt(v___x_5969_, v___x_5995_);
if (v___x_5996_ == 0)
{
lean_dec_ref(v___y_5994_);
v___y_5975_ = v___x_5992_;
goto v___jp_5974_;
}
else
{
size_t v___x_5997_; size_t v___x_5998_; lean_object* v___x_5999_; 
v___x_5997_ = ((size_t)0ULL);
v___x_5998_ = lean_usize_of_nat(v___x_5995_);
v___x_5999_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__0(v___y_5994_, v___x_5997_, v___x_5998_, v___x_5992_);
lean_dec_ref(v___y_5994_);
v___y_5975_ = v___x_5999_;
goto v___jp_5974_;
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
l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___boxed__const__1 = _init_l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___boxed__const__1();
lean_mark_persistent(l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___boxed__const__1);
l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___closed__0___boxed__const__1 = _init_l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___closed__0___boxed__const__1();
lean_mark_persistent(l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___closed__0___boxed__const__1);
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
