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
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Json_getObjValD(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Json_getInt_x3f(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Json_getNat_x3f(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
uint8_t lean_uint64_dec_lt(uint64_t, uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
lean_object* l_Lean_Float_toJson(double);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Json_mkObj(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_JsonNumber_fromNat(lean_object*);
lean_object* l_Float_add___boxed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Float_fromJson_x3f(lean_object*);
struct lean_results_1 l_Lean_Json_getStr_x3f(lean_object*);
lean_object* l_Lean_Float_toJson___boxed(lean_object*);
struct lean_results_1 l_Lean_Name_fromJson_x3f(lean_object*);
lean_object* l_Lean_JsonNumber_fromInt(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint64_t lean_string_hash(lean_object*);
double lean_float_mul(double, double);
uint8_t lean_float_beq(double, double);
struct lean_results_1 l_Lean_Json_getBool_x3f(lean_object*);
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
uint8_t lean_float_decLt(double, double);
lean_object* lean_usize_to_nat(size_t);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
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
lean_object* lean_array_fget(lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Firefox_instFromJsonMilliseconds___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonMilliseconds___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Firefox_instFromJsonMilliseconds___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instFromJsonMilliseconds___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected JSON array, got '"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0_value;
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2(lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Firefox_instFromJsonCategory_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Firefox_instFromJsonCategory___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instFromJsonCategory_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
LEAN_EXPORT struct lean_results_1 l_Lean_Firefox_instFromJsonSampleUnits_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonSampleUnits_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Firefox_instFromJsonSampleUnits___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instFromJsonSampleUnits_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instFromJsonSampleUnits___closed__0 = (const lean_object*)&l_Lean_Firefox_instFromJsonSampleUnits___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instFromJsonSampleUnits = (const lean_object*)&l_Lean_Firefox_instFromJsonSampleUnits___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonSampleUnits_toJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonSampleUnits_toJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Firefox_instToJsonSampleUnits___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instToJsonSampleUnits_toJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instToJsonSampleUnits___closed__0 = (const lean_object*)&l_Lean_Firefox_instToJsonSampleUnits___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instToJsonSampleUnits = (const lean_object*)&l_Lean_Firefox_instToJsonSampleUnits___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1_spec__1_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1_spec__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3_spec__4_spec__7(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3_spec__4___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Firefox_instFromJsonProfileMeta_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Firefox_instFromJsonProfileMeta___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instFromJsonProfileMeta_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0_spec__0_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0_spec__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__4___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__4___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__4___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Firefox_instFromJsonStackTable_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Firefox_instFromJsonStackTable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instFromJsonStackTable_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0_spec__0_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0_spec__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1_spec__2_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1_spec__2___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1(lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Firefox_instFromJsonSamplesTable_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Firefox_instFromJsonSamplesTable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instFromJsonSamplesTable_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0_spec__0_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0_spec__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0(lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Firefox_instFromJsonFuncTable_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Firefox_instFromJsonFuncTable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instFromJsonFuncTable_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0(lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Firefox_instFromJsonFrameTable_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Firefox_instFromJsonFrameTable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instFromJsonFrameTable_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
LEAN_EXPORT struct lean_results_1 l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Firefox_instFromJsonRawMarkerTable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
LEAN_EXPORT struct lean_results_1 l_Lean_Firefox_instFromJsonResourceTable_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonResourceTable_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Firefox_instFromJsonResourceTable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instFromJsonResourceTable_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instFromJsonResourceTable___closed__0 = (const lean_object*)&l_Lean_Firefox_instFromJsonResourceTable___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instFromJsonResourceTable = (const lean_object*)&l_Lean_Firefox_instFromJsonResourceTable___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonResourceTable_toJson(lean_object*);
static const lean_closure_object l_Lean_Firefox_instToJsonResourceTable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instToJsonResourceTable_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instToJsonResourceTable___closed__0 = (const lean_object*)&l_Lean_Firefox_instToJsonResourceTable___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instToJsonResourceTable = (const lean_object*)&l_Lean_Firefox_instToJsonResourceTable___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__6(lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Firefox_instFromJsonThread_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Firefox_instFromJsonThread___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instFromJsonThread_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instFromJsonThread___closed__0 = (const lean_object*)&l_Lean_Firefox_instFromJsonThread___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instFromJsonThread = (const lean_object*)&l_Lean_Firefox_instFromJsonThread___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonThread_toJson(lean_object*);
static const lean_closure_object l_Lean_Firefox_instToJsonThread___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instToJsonThread_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_instToJsonThread___closed__0 = (const lean_object*)&l_Lean_Firefox_instToJsonThread___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Firefox_instToJsonThread = (const lean_object*)&l_Lean_Firefox_instToJsonThread___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1_spec__1_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1_spec__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1(lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Firefox_instFromJsonProfile_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonProfile_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Firefox_instFromJsonProfile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_instFromJsonProfile_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace(uint8_t, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l_Lean_Firefox_Profile_export___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Firefox_Profile_export___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT double l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___lam__0(lean_object*, double, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT double l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__0(lean_object*, double, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___boxed__const__1_value)} };
static const lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__4(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Firefox_Profile_export_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Firefox_Profile_export_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__5___boxed(lean_object*, lean_object*, lean_object*);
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
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__3_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__4_value;
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__5_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__6;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7;
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___lam__0___boxed, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___boxed__const__1_value)} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__8 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__8_value;
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___lam__1___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__8_value)} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__9 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__9_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7(lean_object*, double, double, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2___redArg(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*);
static const lean_array_object l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___lam__0___closed__0 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg(lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14_spec__16___redArg(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Firefox_Profile_export_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Firefox_Profile_export_spec__10___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__11(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__8(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__8___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Firefox_Profile_export___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_Profile_export___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_Profile_export___closed__0 = (const lean_object*)&l_Lean_Firefox_Profile_export___closed__0_value;
static const lean_closure_object l_Lean_Firefox_Profile_export___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Firefox_Profile_export___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Firefox_Profile_export___closed__1 = (const lean_object*)&l_Lean_Firefox_Profile_export___closed__1_value;
static const lean_string_object l_Lean_Firefox_Profile_export___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_Firefox_Profile_export___closed__2 = (const lean_object*)&l_Lean_Firefox_Profile_export___closed__2_value;
static const lean_string_object l_Lean_Firefox_Profile_export___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ms"};
static const lean_object* l_Lean_Firefox_Profile_export___closed__3 = (const lean_object*)&l_Lean_Firefox_Profile_export___closed__3_value;
static const lean_string_object l_Lean_Firefox_Profile_export___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 2, .m_data = "µs"};
static const lean_object* l_Lean_Firefox_Profile_export___closed__4 = (const lean_object*)&l_Lean_Firefox_Profile_export___closed__4_value;
static const lean_ctor_object l_Lean_Firefox_Profile_export___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Firefox_Profile_export___closed__3_value),((lean_object*)&l_Lean_Firefox_Profile_export___closed__3_value),((lean_object*)&l_Lean_Firefox_Profile_export___closed__4_value)}};
static const lean_object* l_Lean_Firefox_Profile_export___closed__5 = (const lean_object*)&l_Lean_Firefox_Profile_export___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Firefox_Profile_export(lean_object*, double, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Firefox_Profile_export___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__9(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0(lean_object*, lean_object*, lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2(lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4(lean_object*, lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14_spec__16(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Firefox_instFromJsonMilliseconds___lam__0(lean_object* v_j_18_){
_start:
{
lean_object* v___y_19_; uint8_t v___y_20_; 
{
struct lean_results_1 _res = l_Lean_Float_fromJson_x3f(v_j_18_);
v___y_19_ = _res.v0;
v___y_20_ = _res.v1;
}
if (v___y_20_ == 0)
{
uint8_t v_tag_21_; 
v_tag_21_ = 0;
struct lean_results_1 _res = {v___y_19_, v_tag_21_};
return _res;
}
else
{
uint8_t v_tag_22_; 
v_tag_22_ = 1;
struct lean_results_1 _res = {v___y_19_, v_tag_22_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonMilliseconds___lam__0___boxed(lean_object* v_j_23_){
_start:
{
lean_object* v_res_24_; 
{
struct lean_results_1 _res = l_Lean_Firefox_instFromJsonMilliseconds___lam__0(v_j_23_);
v_res_24_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_24_, 0, _res.v0);
}
return v_res_24_;
}
}
LEAN_EXPORT double l_Lean_Firefox_instCoeFloatMicroseconds___lam__0(double v_s_29_){
_start:
{
double v___x_30_; double v___x_31_; 
v___x_30_ = lean_float_of_bits(4696837146684686336ULL);
v___x_31_ = lean_float_mul(v_s_29_, v___x_30_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instCoeFloatMicroseconds___lam__0___boxed(lean_object* v_s_32_){
_start:
{
double v_s_boxed_33_; double v_res_34_; lean_object* v_r_35_; 
v_s_boxed_33_ = lean_unbox_float(v_s_32_);
lean_dec_ref(v_s_32_);
v_res_34_ = l_Lean_Firefox_instCoeFloatMicroseconds___lam__0(v_s_boxed_33_);
v_r_35_ = lean_box_float(v_res_34_);
return v_r_35_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__0(lean_object* v_j_41_, lean_object* v_k_42_){
_start:
{
lean_object* v___x_43_; 
v___x_43_ = l_Lean_Json_getObjValD(v_j_41_, v_k_42_);
return l_Lean_Name_fromJson_x3f(v___x_43_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__0___boxed(lean_object* v_j_46_, lean_object* v_k_47_){
_start:
{
lean_object* v_res_48_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__0(v_j_46_, v_k_47_);
v_res_48_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_48_, 0, _res.v0);
}
lean_dec_ref(v_k_47_);
lean_dec(v_j_46_);
return v_res_48_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(lean_object* v_j_49_, lean_object* v_k_50_){
_start:
{
lean_object* v___x_51_; lean_object* v___y_52_; uint8_t v___y_53_; 
v___x_51_ = l_Lean_Json_getObjValD(v_j_49_, v_k_50_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_51_);
v___y_52_ = _res.v0;
v___y_53_ = _res.v1;
}
lean_dec(v___x_51_);
struct lean_results_1 _res = {v___y_52_, v___y_53_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1___boxed(lean_object* v_j_54_, lean_object* v_k_55_){
_start:
{
lean_object* v_res_56_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(v_j_54_, v_k_55_);
v_res_56_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_56_, 0, _res.v0);
}
lean_dec_ref(v_k_55_);
lean_dec(v_j_54_);
return v_res_56_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2_spec__3(size_t v_sz_57_, size_t v_i_58_, lean_object* v_bs_59_){
_start:
{
uint8_t v___x_60_; 
v___x_60_ = lean_usize_dec_lt(v_i_58_, v_sz_57_);
if (v___x_60_ == 0)
{
uint8_t v_tag_61_; 
v_tag_61_ = 1;
struct lean_results_1 _res = {v_bs_59_, v_tag_61_};
return _res;
}
else
{
lean_object* v_v_62_; lean_object* v___y_63_; uint8_t v___y_64_; 
v_v_62_ = lean_array_uget_borrowed(v_bs_59_, v_i_58_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_v_62_);
v___y_63_ = _res.v0;
v___y_64_ = _res.v1;
}
if (v___y_64_ == 0)
{
uint8_t v_tag_65_; 
lean_dec_ref(v_bs_59_);
v_tag_65_ = 0;
struct lean_results_1 _res = {v___y_63_, v_tag_65_};
return _res;
}
else
{
lean_object* v___x_66_; lean_object* v_bs_x27_67_; size_t v___x_68_; size_t v___x_69_; lean_object* v___x_70_; 
v___x_66_ = lean_unsigned_to_nat(0u);
v_bs_x27_67_ = lean_array_uset(v_bs_59_, v_i_58_, v___x_66_);
v___x_68_ = ((size_t)1ULL);
v___x_69_ = lean_usize_add(v_i_58_, v___x_68_);
v___x_70_ = lean_array_uset(v_bs_x27_67_, v_i_58_, v___y_63_);
v_i_58_ = v___x_69_;
v_bs_59_ = v___x_70_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2_spec__3___boxed(lean_object* v_sz_73_, lean_object* v_i_74_, lean_object* v_bs_75_){
_start:
{
size_t v_sz_boxed_76_; size_t v_i_boxed_77_; lean_object* v_res_78_; 
v_sz_boxed_76_ = lean_unbox_usize(v_sz_73_);
lean_dec(v_sz_73_);
v_i_boxed_77_ = lean_unbox_usize(v_i_74_);
lean_dec(v_i_74_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2_spec__3(v_sz_boxed_76_, v_i_boxed_77_, v_bs_75_);
v_res_78_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_78_, 0, _res.v0);
}
return v_res_78_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2(lean_object* v_x_81_){
_start:
{
if (lean_obj_tag(v_x_81_) == 4)
{
lean_object* v_elems_82_; size_t v_sz_83_; size_t v___x_84_; 
v_elems_82_ = lean_ctor_get(v_x_81_, 0);
lean_inc_ref(v_elems_82_);
lean_dec_ref_known(v_x_81_, 1);
v_sz_83_ = lean_array_size(v_elems_82_);
v___x_84_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2_spec__3(v_sz_83_, v___x_84_, v_elems_82_);
}
else
{
lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; uint8_t v_tag_93_; 
v___x_87_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_88_ = lean_unsigned_to_nat(80u);
v___x_89_ = l_Lean_Json_pretty(v_x_81_, v___x_88_);
v___x_90_ = lean_string_append(v___x_87_, v___x_89_);
lean_dec_ref(v___x_89_);
v___x_91_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_92_ = lean_string_append(v___x_90_, v___x_91_);
v_tag_93_ = 0;
struct lean_results_1 _res = {v___x_92_, v_tag_93_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___boxed(lean_object* v_x_94_){
_start:
{
lean_object* v_res_95_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2(v_x_94_);
v_res_95_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_95_, 0, _res.v0);
}
return v_res_95_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2(lean_object* v_j_96_, lean_object* v_k_97_){
_start:
{
lean_object* v___x_98_; 
v___x_98_ = l_Lean_Json_getObjValD(v_j_96_, v_k_97_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2(v___x_98_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2___boxed(lean_object* v_j_101_, lean_object* v_k_102_){
_start:
{
lean_object* v_res_103_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2(v_j_101_, v_k_102_);
v_res_103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_103_, 0, _res.v0);
}
lean_dec_ref(v_k_102_);
lean_dec(v_j_101_);
return v_res_103_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__5(void){
_start:
{
uint8_t v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; 
v___x_112_ = 1;
v___x_113_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__4));
v___x_114_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_113_, v___x_112_);
return v___x_114_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7(void){
_start:
{
lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; 
v___x_116_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_117_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__5, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__5_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__5);
v___x_118_ = lean_string_append(v___x_117_, v___x_116_);
return v___x_118_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9(void){
_start:
{
uint8_t v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_121_ = 1;
v___x_122_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__8));
v___x_123_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_122_, v___x_121_);
return v___x_123_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__10(void){
_start:
{
lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; 
v___x_124_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9);
v___x_125_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7);
v___x_126_ = lean_string_append(v___x_125_, v___x_124_);
return v___x_126_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__12(void){
_start:
{
lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; 
v___x_128_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_129_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__10, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__10_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__10);
v___x_130_ = lean_string_append(v___x_129_, v___x_128_);
return v___x_130_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__15(void){
_start:
{
uint8_t v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; 
v___x_134_ = 1;
v___x_135_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__14));
v___x_136_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_135_, v___x_134_);
return v___x_136_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__16(void){
_start:
{
lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; 
v___x_137_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__15, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__15_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__15);
v___x_138_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7);
v___x_139_ = lean_string_append(v___x_138_, v___x_137_);
return v___x_139_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__17(void){
_start:
{
lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; 
v___x_140_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_141_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__16, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__16_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__16);
v___x_142_ = lean_string_append(v___x_141_, v___x_140_);
return v___x_142_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__20(void){
_start:
{
uint8_t v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; 
v___x_146_ = 1;
v___x_147_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__19));
v___x_148_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_147_, v___x_146_);
return v___x_148_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__21(void){
_start:
{
lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; 
v___x_149_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__20, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__20_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__20);
v___x_150_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__7);
v___x_151_ = lean_string_append(v___x_150_, v___x_149_);
return v___x_151_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__22(void){
_start:
{
lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; 
v___x_152_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_153_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__21, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__21_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__21);
v___x_154_ = lean_string_append(v___x_153_, v___x_152_);
return v___x_154_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Firefox_instFromJsonCategory_fromJson(lean_object* v_json_155_){
_start:
{
lean_object* v___x_156_; lean_object* v___y_157_; uint8_t v___y_158_; 
v___x_156_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__0(v_json_155_, v___x_156_);
v___y_157_ = _res.v0;
v___y_158_ = _res.v1;
}
if (v___y_158_ == 0)
{
lean_object* v___x_159_; lean_object* v___x_160_; uint8_t v_tag_161_; 
v___x_159_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__12, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__12_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__12);
v___x_160_ = lean_string_append(v___x_159_, v___y_157_);
lean_dec(v___y_157_);
v_tag_161_ = 0;
struct lean_results_1 _res = {v___x_160_, v_tag_161_};
return _res;
}
else
{
lean_object* v___x_162_; lean_object* v___y_163_; uint8_t v___y_164_; 
v___x_162_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__13));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(v_json_155_, v___x_162_);
v___y_163_ = _res.v0;
v___y_164_ = _res.v1;
}
if (v___y_164_ == 0)
{
lean_object* v___x_165_; lean_object* v___x_166_; uint8_t v_tag_167_; 
lean_dec(v___y_157_);
v___x_165_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__17, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__17_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__17);
v___x_166_ = lean_string_append(v___x_165_, v___y_163_);
lean_dec(v___y_163_);
v_tag_167_ = 0;
struct lean_results_1 _res = {v___x_166_, v_tag_167_};
return _res;
}
else
{
lean_object* v___x_168_; lean_object* v___y_169_; uint8_t v___y_170_; 
v___x_168_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__18));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2(v_json_155_, v___x_168_);
v___y_169_ = _res.v0;
v___y_170_ = _res.v1;
}
if (v___y_170_ == 0)
{
lean_object* v___x_171_; lean_object* v___x_172_; uint8_t v_tag_173_; 
lean_dec(v___y_163_);
lean_dec(v___y_157_);
v___x_171_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__22, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__22_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__22);
v___x_172_ = lean_string_append(v___x_171_, v___y_169_);
lean_dec(v___y_169_);
v_tag_173_ = 0;
struct lean_results_1 _res = {v___x_172_, v_tag_173_};
return _res;
}
else
{
lean_object* v___x_174_; uint8_t v_tag_175_; 
v___x_174_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_174_, 0, v___y_157_);
lean_ctor_set(v___x_174_, 1, v___y_163_);
lean_ctor_set(v___x_174_, 2, v___y_169_);
v_tag_175_ = 1;
struct lean_results_1 _res = {v___x_174_, v_tag_175_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonCategory_fromJson___boxed(lean_object* v_json_176_){
_start:
{
lean_object* v_res_177_; 
{
struct lean_results_1 _res = l_Lean_Firefox_instFromJsonCategory_fromJson(v_json_176_);
v_res_177_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_177_, 0, _res.v0);
}
lean_dec(v_json_176_);
return v_res_177_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonCategory_toJson_spec__0_spec__0(size_t v_sz_180_, size_t v_i_181_, lean_object* v_bs_182_){
_start:
{
uint8_t v___x_183_; 
v___x_183_ = lean_usize_dec_lt(v_i_181_, v_sz_180_);
if (v___x_183_ == 0)
{
return v_bs_182_;
}
else
{
lean_object* v_v_184_; lean_object* v___x_185_; lean_object* v_bs_x27_186_; lean_object* v___x_187_; size_t v___x_188_; size_t v___x_189_; lean_object* v___x_190_; 
v_v_184_ = lean_array_uget(v_bs_182_, v_i_181_);
v___x_185_ = lean_unsigned_to_nat(0u);
v_bs_x27_186_ = lean_array_uset(v_bs_182_, v_i_181_, v___x_185_);
v___x_187_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_187_, 0, v_v_184_);
v___x_188_ = ((size_t)1ULL);
v___x_189_ = lean_usize_add(v_i_181_, v___x_188_);
v___x_190_ = lean_array_uset(v_bs_x27_186_, v_i_181_, v___x_187_);
v_i_181_ = v___x_189_;
v_bs_182_ = v___x_190_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonCategory_toJson_spec__0_spec__0___boxed(lean_object* v_sz_192_, lean_object* v_i_193_, lean_object* v_bs_194_){
_start:
{
size_t v_sz_boxed_195_; size_t v_i_boxed_196_; lean_object* v_res_197_; 
v_sz_boxed_195_ = lean_unbox_usize(v_sz_192_);
lean_dec(v_sz_192_);
v_i_boxed_196_ = lean_unbox_usize(v_i_193_);
lean_dec(v_i_193_);
v_res_197_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonCategory_toJson_spec__0_spec__0(v_sz_boxed_195_, v_i_boxed_196_, v_bs_194_);
return v_res_197_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonCategory_toJson_spec__0(lean_object* v_a_198_){
_start:
{
size_t v_sz_199_; size_t v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; 
v_sz_199_ = lean_array_size(v_a_198_);
v___x_200_ = ((size_t)0ULL);
v___x_201_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonCategory_toJson_spec__0_spec__0(v_sz_199_, v___x_200_, v_a_198_);
v___x_202_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_202_, 0, v___x_201_);
return v___x_202_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(lean_object* v_a_203_, lean_object* v_a_204_){
_start:
{
if (!lean_is_scalar(v_a_203_))
{
lean_object* v_head_206_; lean_object* v_tail_207_; lean_object* v___x_208_; 
v_head_206_ = lean_ctor_get(v_a_203_, 0);
lean_inc(v_head_206_);
v_tail_207_ = lean_ctor_get(v_a_203_, 1);
lean_inc(v_tail_207_);
lean_dec_ref_known(v_a_203_, 2);
v___x_208_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_204_, v_head_206_);
v_a_203_ = v_tail_207_;
v_a_204_ = v___x_208_;
goto _start;
}
else
{
lean_object* v___x_205_; 
v___x_205_ = lean_array_to_list(v_a_204_);
return v___x_205_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonCategory_toJson(lean_object* v_x_212_){
_start:
{
lean_object* v_name_213_; lean_object* v_color_214_; lean_object* v_subcategories_215_; lean_object* v___x_216_; uint8_t v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; 
v_name_213_ = lean_ctor_get(v_x_212_, 0);
lean_inc(v_name_213_);
v_color_214_ = lean_ctor_get(v_x_212_, 1);
lean_inc_ref(v_color_214_);
v_subcategories_215_ = lean_ctor_get(v_x_212_, 2);
lean_inc_ref(v_subcategories_215_);
lean_dec_ref(v_x_212_);
v___x_216_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0));
v___x_217_ = 1;
v___x_218_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_213_, v___x_217_);
v___x_219_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_219_, 0, v___x_218_);
v___x_220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_220_, 0, v___x_216_);
lean_ctor_set(v___x_220_, 1, v___x_219_);
v___x_221_ = lean_box(0);
v___x_222_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_222_, 0, v___x_220_);
lean_ctor_set(v___x_222_, 1, v___x_221_);
v___x_223_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__13));
v___x_224_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_224_, 0, v_color_214_);
v___x_225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_225_, 0, v___x_223_);
lean_ctor_set(v___x_225_, 1, v___x_224_);
v___x_226_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_226_, 0, v___x_225_);
lean_ctor_set(v___x_226_, 1, v___x_221_);
v___x_227_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__18));
v___x_228_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonCategory_toJson_spec__0(v_subcategories_215_);
v___x_229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_229_, 0, v___x_227_);
lean_ctor_set(v___x_229_, 1, v___x_228_);
v___x_230_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_230_, 0, v___x_229_);
lean_ctor_set(v___x_230_, 1, v___x_221_);
v___x_231_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_231_, 0, v___x_230_);
lean_ctor_set(v___x_231_, 1, v___x_221_);
v___x_232_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_232_, 0, v___x_226_);
lean_ctor_set(v___x_232_, 1, v___x_231_);
v___x_233_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_233_, 0, v___x_222_);
lean_ctor_set(v___x_233_, 1, v___x_232_);
v___x_234_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_235_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_233_, v___x_234_);
v___x_236_ = l_Lean_Json_mkObj(v___x_235_);
lean_dec(v___x_235_);
return v___x_236_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__3(void){
_start:
{
uint8_t v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; 
v___x_245_ = 1;
v___x_246_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__2));
v___x_247_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_246_, v___x_245_);
return v___x_247_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4(void){
_start:
{
lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; 
v___x_248_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_249_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__3, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__3);
v___x_250_ = lean_string_append(v___x_249_, v___x_248_);
return v___x_250_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__6(void){
_start:
{
uint8_t v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; 
v___x_253_ = 1;
v___x_254_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__5));
v___x_255_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_254_, v___x_253_);
return v___x_255_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__7(void){
_start:
{
lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; 
v___x_256_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__6, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__6);
v___x_257_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4);
v___x_258_ = lean_string_append(v___x_257_, v___x_256_);
return v___x_258_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__8(void){
_start:
{
lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; 
v___x_259_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_260_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__7, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__7);
v___x_261_ = lean_string_append(v___x_260_, v___x_259_);
return v___x_261_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__11(void){
_start:
{
uint8_t v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; 
v___x_265_ = 1;
v___x_266_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__10));
v___x_267_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_266_, v___x_265_);
return v___x_267_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__12(void){
_start:
{
lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; 
v___x_268_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__11, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__11_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__11);
v___x_269_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4);
v___x_270_ = lean_string_append(v___x_269_, v___x_268_);
return v___x_270_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__13(void){
_start:
{
lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; 
v___x_271_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_272_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__12, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__12_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__12);
v___x_273_ = lean_string_append(v___x_272_, v___x_271_);
return v___x_273_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__16(void){
_start:
{
uint8_t v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; 
v___x_277_ = 1;
v___x_278_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__15));
v___x_279_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_278_, v___x_277_);
return v___x_279_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__17(void){
_start:
{
lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; 
v___x_280_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__16, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__16_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__16);
v___x_281_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__4);
v___x_282_ = lean_string_append(v___x_281_, v___x_280_);
return v___x_282_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__18(void){
_start:
{
lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; 
v___x_283_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_284_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__17, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__17_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__17);
v___x_285_ = lean_string_append(v___x_284_, v___x_283_);
return v___x_285_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Firefox_instFromJsonSampleUnits_fromJson(lean_object* v_json_286_){
_start:
{
lean_object* v___x_287_; lean_object* v___y_288_; uint8_t v___y_289_; 
v___x_287_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(v_json_286_, v___x_287_);
v___y_288_ = _res.v0;
v___y_289_ = _res.v1;
}
if (v___y_289_ == 0)
{
lean_object* v___x_290_; lean_object* v___x_291_; uint8_t v_tag_292_; 
v___x_290_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__8, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__8_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__8);
v___x_291_ = lean_string_append(v___x_290_, v___y_288_);
lean_dec(v___y_288_);
v_tag_292_ = 0;
struct lean_results_1 _res = {v___x_291_, v_tag_292_};
return _res;
}
else
{
lean_object* v___x_293_; lean_object* v___y_294_; uint8_t v___y_295_; 
v___x_293_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__9));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(v_json_286_, v___x_293_);
v___y_294_ = _res.v0;
v___y_295_ = _res.v1;
}
if (v___y_295_ == 0)
{
lean_object* v___x_296_; lean_object* v___x_297_; uint8_t v_tag_298_; 
lean_dec(v___y_288_);
v___x_296_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__13, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__13_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__13);
v___x_297_ = lean_string_append(v___x_296_, v___y_294_);
lean_dec(v___y_294_);
v_tag_298_ = 0;
struct lean_results_1 _res = {v___x_297_, v_tag_298_};
return _res;
}
else
{
lean_object* v___x_299_; lean_object* v___y_300_; uint8_t v___y_301_; 
v___x_299_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__14));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(v_json_286_, v___x_299_);
v___y_300_ = _res.v0;
v___y_301_ = _res.v1;
}
if (v___y_301_ == 0)
{
lean_object* v___x_302_; lean_object* v___x_303_; uint8_t v_tag_304_; 
lean_dec(v___y_294_);
lean_dec(v___y_288_);
v___x_302_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__18, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__18_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__18);
v___x_303_ = lean_string_append(v___x_302_, v___y_300_);
lean_dec(v___y_300_);
v_tag_304_ = 0;
struct lean_results_1 _res = {v___x_303_, v_tag_304_};
return _res;
}
else
{
lean_object* v___x_305_; uint8_t v_tag_306_; 
v___x_305_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_305_, 0, v___y_288_);
lean_ctor_set(v___x_305_, 1, v___y_294_);
lean_ctor_set(v___x_305_, 2, v___y_300_);
v_tag_306_ = 1;
struct lean_results_1 _res = {v___x_305_, v_tag_306_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonSampleUnits_fromJson___boxed(lean_object* v_json_307_){
_start:
{
lean_object* v_res_308_; 
{
struct lean_results_1 _res = l_Lean_Firefox_instFromJsonSampleUnits_fromJson(v_json_307_);
v_res_308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_308_, 0, _res.v0);
}
lean_dec(v_json_307_);
return v_res_308_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonSampleUnits_toJson(lean_object* v_x_311_){
_start:
{
lean_object* v_time_312_; lean_object* v_eventDelay_313_; lean_object* v_threadCPUDelta_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; 
v_time_312_ = lean_ctor_get(v_x_311_, 0);
v_eventDelay_313_ = lean_ctor_get(v_x_311_, 1);
v_threadCPUDelta_314_ = lean_ctor_get(v_x_311_, 2);
v___x_315_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__0));
lean_inc_ref(v_time_312_);
v___x_316_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_316_, 0, v_time_312_);
v___x_317_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_317_, 0, v___x_315_);
lean_ctor_set(v___x_317_, 1, v___x_316_);
v___x_318_ = lean_box(0);
v___x_319_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_319_, 0, v___x_317_);
lean_ctor_set(v___x_319_, 1, v___x_318_);
v___x_320_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__9));
lean_inc_ref(v_eventDelay_313_);
v___x_321_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_321_, 0, v_eventDelay_313_);
v___x_322_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_322_, 0, v___x_320_);
lean_ctor_set(v___x_322_, 1, v___x_321_);
v___x_323_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_323_, 0, v___x_322_);
lean_ctor_set(v___x_323_, 1, v___x_318_);
v___x_324_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__14));
lean_inc_ref(v_threadCPUDelta_314_);
v___x_325_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_325_, 0, v_threadCPUDelta_314_);
v___x_326_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_326_, 0, v___x_324_);
lean_ctor_set(v___x_326_, 1, v___x_325_);
v___x_327_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_327_, 0, v___x_326_);
lean_ctor_set(v___x_327_, 1, v___x_318_);
v___x_328_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_328_, 0, v___x_327_);
lean_ctor_set(v___x_328_, 1, v___x_318_);
v___x_329_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_329_, 0, v___x_323_);
lean_ctor_set(v___x_329_, 1, v___x_328_);
v___x_330_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_330_, 0, v___x_319_);
lean_ctor_set(v___x_330_, 1, v___x_329_);
v___x_331_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_332_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_330_, v___x_331_);
v___x_333_ = l_Lean_Json_mkObj(v___x_332_);
lean_dec(v___x_332_);
return v___x_333_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonSampleUnits_toJson___boxed(lean_object* v_x_334_){
_start:
{
lean_object* v_res_335_; 
v_res_335_ = l_Lean_Firefox_instToJsonSampleUnits_toJson(v_x_334_);
lean_dec_ref(v_x_334_);
return v_res_335_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__0(lean_object* v_j_338_, lean_object* v_k_339_){
_start:
{
lean_object* v___x_340_; lean_object* v___y_341_; uint8_t v___y_342_; 
v___x_340_ = l_Lean_Json_getObjValD(v_j_338_, v_k_339_);
{
struct lean_results_1 _res = l_Lean_Float_fromJson_x3f(v___x_340_);
v___y_341_ = _res.v0;
v___y_342_ = _res.v1;
}
if (v___y_342_ == 0)
{
uint8_t v_tag_343_; 
v_tag_343_ = 0;
struct lean_results_1 _res = {v___y_341_, v_tag_343_};
return _res;
}
else
{
uint8_t v_tag_344_; 
v_tag_344_ = 1;
struct lean_results_1 _res = {v___y_341_, v_tag_344_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__0___boxed(lean_object* v_j_345_, lean_object* v_k_346_){
_start:
{
lean_object* v_res_347_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__0(v_j_345_, v_k_346_);
v_res_347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_347_, 0, _res.v0);
}
lean_dec_ref(v_k_346_);
lean_dec(v_j_345_);
return v_res_347_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(lean_object* v_j_348_, lean_object* v_k_349_){
_start:
{
lean_object* v___x_350_; lean_object* v___y_351_; uint8_t v___y_352_; 
v___x_350_ = l_Lean_Json_getObjValD(v_j_348_, v_k_349_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_350_);
v___y_351_ = _res.v0;
v___y_352_ = _res.v1;
}
lean_dec(v___x_350_);
struct lean_results_1 _res = {v___y_351_, v___y_352_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2___boxed(lean_object* v_j_353_, lean_object* v_k_354_){
_start:
{
lean_object* v_res_355_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(v_j_353_, v_k_354_);
v_res_355_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_355_, 0, _res.v0);
}
lean_dec_ref(v_k_354_);
lean_dec(v_j_353_);
return v_res_355_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__4(lean_object* v_j_356_, lean_object* v_k_357_){
_start:
{
lean_object* v___x_358_; lean_object* v___y_359_; uint8_t v___y_360_; 
v___x_358_ = l_Lean_Json_getObjValD(v_j_356_, v_k_357_);
{
struct lean_results_1 _res = l_Lean_Firefox_instFromJsonSampleUnits_fromJson(v___x_358_);
v___y_359_ = _res.v0;
v___y_360_ = _res.v1;
}
lean_dec(v___x_358_);
struct lean_results_1 _res = {v___y_359_, v___y_360_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__4___boxed(lean_object* v_j_361_, lean_object* v_k_362_){
_start:
{
lean_object* v_res_363_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__4(v_j_361_, v_k_362_);
v_res_363_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_363_, 0, _res.v0);
}
lean_dec_ref(v_k_362_);
lean_dec(v_j_361_);
return v_res_363_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1_spec__1_spec__4(size_t v_sz_364_, size_t v_i_365_, lean_object* v_bs_366_){
_start:
{
uint8_t v___x_367_; 
v___x_367_ = lean_usize_dec_lt(v_i_365_, v_sz_364_);
if (v___x_367_ == 0)
{
uint8_t v_tag_368_; 
v_tag_368_ = 1;
struct lean_results_1 _res = {v_bs_366_, v_tag_368_};
return _res;
}
else
{
lean_object* v_v_369_; lean_object* v___y_370_; uint8_t v___y_371_; 
v_v_369_ = lean_array_uget_borrowed(v_bs_366_, v_i_365_);
{
struct lean_results_1 _res = l_Lean_Firefox_instFromJsonCategory_fromJson(v_v_369_);
v___y_370_ = _res.v0;
v___y_371_ = _res.v1;
}
if (v___y_371_ == 0)
{
uint8_t v_tag_372_; 
lean_dec_ref(v_bs_366_);
v_tag_372_ = 0;
struct lean_results_1 _res = {v___y_370_, v_tag_372_};
return _res;
}
else
{
lean_object* v___x_373_; lean_object* v_bs_x27_374_; size_t v___x_375_; size_t v___x_376_; lean_object* v___x_377_; 
v___x_373_ = lean_unsigned_to_nat(0u);
v_bs_x27_374_ = lean_array_uset(v_bs_366_, v_i_365_, v___x_373_);
v___x_375_ = ((size_t)1ULL);
v___x_376_ = lean_usize_add(v_i_365_, v___x_375_);
v___x_377_ = lean_array_uset(v_bs_x27_374_, v_i_365_, v___y_370_);
v_i_365_ = v___x_376_;
v_bs_366_ = v___x_377_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1_spec__1_spec__4___boxed(lean_object* v_sz_380_, lean_object* v_i_381_, lean_object* v_bs_382_){
_start:
{
size_t v_sz_boxed_383_; size_t v_i_boxed_384_; lean_object* v_res_385_; 
v_sz_boxed_383_ = lean_unbox_usize(v_sz_380_);
lean_dec(v_sz_380_);
v_i_boxed_384_ = lean_unbox_usize(v_i_381_);
lean_dec(v_i_381_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1_spec__1_spec__4(v_sz_boxed_383_, v_i_boxed_384_, v_bs_382_);
v_res_385_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_385_, 0, _res.v0);
}
return v_res_385_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1_spec__1(lean_object* v_x_386_){
_start:
{
if (lean_obj_tag(v_x_386_) == 4)
{
lean_object* v_elems_387_; size_t v_sz_388_; size_t v___x_389_; 
v_elems_387_ = lean_ctor_get(v_x_386_, 0);
lean_inc_ref(v_elems_387_);
lean_dec_ref_known(v_x_386_, 1);
v_sz_388_ = lean_array_size(v_elems_387_);
v___x_389_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1_spec__1_spec__4(v_sz_388_, v___x_389_, v_elems_387_);
}
else
{
lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; uint8_t v_tag_398_; 
v___x_392_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_393_ = lean_unsigned_to_nat(80u);
v___x_394_ = l_Lean_Json_pretty(v_x_386_, v___x_393_);
v___x_395_ = lean_string_append(v___x_392_, v___x_394_);
lean_dec_ref(v___x_394_);
v___x_396_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_397_ = lean_string_append(v___x_395_, v___x_396_);
v_tag_398_ = 0;
struct lean_results_1 _res = {v___x_397_, v_tag_398_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1_spec__1___boxed(lean_object* v_x_399_){
_start:
{
lean_object* v_res_400_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1_spec__1(v_x_399_);
v_res_400_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_400_, 0, _res.v0);
}
return v_res_400_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1(lean_object* v_j_401_, lean_object* v_k_402_){
_start:
{
lean_object* v___x_403_; 
v___x_403_ = l_Lean_Json_getObjValD(v_j_401_, v_k_402_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1_spec__1(v___x_403_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1___boxed(lean_object* v_j_406_, lean_object* v_k_407_){
_start:
{
lean_object* v_res_408_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1(v_j_406_, v_k_407_);
v_res_408_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_408_, 0, _res.v0);
}
lean_dec_ref(v_k_407_);
lean_dec(v_j_406_);
return v_res_408_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3_spec__4_spec__7(size_t v_sz_409_, size_t v_i_410_, lean_object* v_bs_411_){
_start:
{
uint8_t v___x_412_; 
v___x_412_ = lean_usize_dec_lt(v_i_410_, v_sz_409_);
if (v___x_412_ == 0)
{
uint8_t v_tag_413_; 
v_tag_413_ = 1;
struct lean_results_1 _res = {v_bs_411_, v_tag_413_};
return _res;
}
else
{
lean_object* v_v_414_; lean_object* v___x_415_; lean_object* v_bs_x27_416_; size_t v___x_417_; size_t v___x_418_; lean_object* v___x_419_; 
v_v_414_ = lean_array_uget(v_bs_411_, v_i_410_);
v___x_415_ = lean_unsigned_to_nat(0u);
v_bs_x27_416_ = lean_array_uset(v_bs_411_, v_i_410_, v___x_415_);
v___x_417_ = ((size_t)1ULL);
v___x_418_ = lean_usize_add(v_i_410_, v___x_417_);
v___x_419_ = lean_array_uset(v_bs_x27_416_, v_i_410_, v_v_414_);
v_i_410_ = v___x_418_;
v_bs_411_ = v___x_419_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3_spec__4_spec__7___boxed(lean_object* v_sz_422_, lean_object* v_i_423_, lean_object* v_bs_424_){
_start:
{
size_t v_sz_boxed_425_; size_t v_i_boxed_426_; lean_object* v_res_427_; 
v_sz_boxed_425_ = lean_unbox_usize(v_sz_422_);
lean_dec(v_sz_422_);
v_i_boxed_426_ = lean_unbox_usize(v_i_423_);
lean_dec(v_i_423_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3_spec__4_spec__7(v_sz_boxed_425_, v_i_boxed_426_, v_bs_424_);
v_res_427_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_427_, 0, _res.v0);
}
return v_res_427_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3_spec__4(lean_object* v_x_428_){
_start:
{
if (lean_obj_tag(v_x_428_) == 4)
{
lean_object* v_elems_429_; size_t v_sz_430_; size_t v___x_431_; 
v_elems_429_ = lean_ctor_get(v_x_428_, 0);
lean_inc_ref(v_elems_429_);
lean_dec_ref_known(v_x_428_, 1);
v_sz_430_ = lean_array_size(v_elems_429_);
v___x_431_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3_spec__4_spec__7(v_sz_430_, v___x_431_, v_elems_429_);
}
else
{
lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; uint8_t v_tag_440_; 
v___x_434_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_435_ = lean_unsigned_to_nat(80u);
v___x_436_ = l_Lean_Json_pretty(v_x_428_, v___x_435_);
v___x_437_ = lean_string_append(v___x_434_, v___x_436_);
lean_dec_ref(v___x_436_);
v___x_438_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_439_ = lean_string_append(v___x_437_, v___x_438_);
v_tag_440_ = 0;
struct lean_results_1 _res = {v___x_439_, v_tag_440_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3_spec__4___boxed(lean_object* v_x_441_){
_start:
{
lean_object* v_res_442_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3_spec__4(v_x_441_);
v_res_442_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_442_, 0, _res.v0);
}
return v_res_442_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(lean_object* v_j_443_, lean_object* v_k_444_){
_start:
{
lean_object* v___x_445_; 
v___x_445_ = l_Lean_Json_getObjValD(v_j_443_, v_k_444_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3_spec__4(v___x_445_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3___boxed(lean_object* v_j_448_, lean_object* v_k_449_){
_start:
{
lean_object* v_res_450_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(v_j_448_, v_k_449_);
v_res_450_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_450_, 0, _res.v0);
}
lean_dec_ref(v_k_449_);
lean_dec(v_j_448_);
return v_res_450_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__3(void){
_start:
{
uint8_t v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; 
v___x_457_ = 1;
v___x_458_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__2));
v___x_459_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_458_, v___x_457_);
return v___x_459_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4(void){
_start:
{
lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; 
v___x_460_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_461_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__3, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__3);
v___x_462_ = lean_string_append(v___x_461_, v___x_460_);
return v___x_462_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__6(void){
_start:
{
uint8_t v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; 
v___x_465_ = 1;
v___x_466_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__5));
v___x_467_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_466_, v___x_465_);
return v___x_467_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__7(void){
_start:
{
lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; 
v___x_468_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__6, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__6);
v___x_469_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4);
v___x_470_ = lean_string_append(v___x_469_, v___x_468_);
return v___x_470_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__8(void){
_start:
{
lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; 
v___x_471_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_472_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__7, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__7);
v___x_473_ = lean_string_append(v___x_472_, v___x_471_);
return v___x_473_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__11(void){
_start:
{
uint8_t v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; 
v___x_477_ = 1;
v___x_478_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__10));
v___x_479_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_478_, v___x_477_);
return v___x_479_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__12(void){
_start:
{
lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; 
v___x_480_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__11, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__11_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__11);
v___x_481_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4);
v___x_482_ = lean_string_append(v___x_481_, v___x_480_);
return v___x_482_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__13(void){
_start:
{
lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; 
v___x_483_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_484_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__12, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__12_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__12);
v___x_485_ = lean_string_append(v___x_484_, v___x_483_);
return v___x_485_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__16(void){
_start:
{
uint8_t v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; 
v___x_489_ = 1;
v___x_490_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__15));
v___x_491_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_490_, v___x_489_);
return v___x_491_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__17(void){
_start:
{
lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; 
v___x_492_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__16, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__16_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__16);
v___x_493_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4);
v___x_494_ = lean_string_append(v___x_493_, v___x_492_);
return v___x_494_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__18(void){
_start:
{
lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; 
v___x_495_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_496_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__17, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__17_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__17);
v___x_497_ = lean_string_append(v___x_496_, v___x_495_);
return v___x_497_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__21(void){
_start:
{
uint8_t v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; 
v___x_501_ = 1;
v___x_502_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__20));
v___x_503_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_502_, v___x_501_);
return v___x_503_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__22(void){
_start:
{
lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; 
v___x_504_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__21, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__21_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__21);
v___x_505_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4);
v___x_506_ = lean_string_append(v___x_505_, v___x_504_);
return v___x_506_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__23(void){
_start:
{
lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; 
v___x_507_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_508_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__22, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__22_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__22);
v___x_509_ = lean_string_append(v___x_508_, v___x_507_);
return v___x_509_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__26(void){
_start:
{
uint8_t v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; 
v___x_513_ = 1;
v___x_514_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__25));
v___x_515_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_514_, v___x_513_);
return v___x_515_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__27(void){
_start:
{
lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; 
v___x_516_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__26, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__26_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__26);
v___x_517_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4);
v___x_518_ = lean_string_append(v___x_517_, v___x_516_);
return v___x_518_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__28(void){
_start:
{
lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; 
v___x_519_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_520_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__27, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__27_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__27);
v___x_521_ = lean_string_append(v___x_520_, v___x_519_);
return v___x_521_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__31(void){
_start:
{
uint8_t v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; 
v___x_525_ = 1;
v___x_526_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__30));
v___x_527_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_526_, v___x_525_);
return v___x_527_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__32(void){
_start:
{
lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; 
v___x_528_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__31, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__31_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__31);
v___x_529_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4);
v___x_530_ = lean_string_append(v___x_529_, v___x_528_);
return v___x_530_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__33(void){
_start:
{
lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; 
v___x_531_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_532_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__32, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__32_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__32);
v___x_533_ = lean_string_append(v___x_532_, v___x_531_);
return v___x_533_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__36(void){
_start:
{
uint8_t v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; 
v___x_537_ = 1;
v___x_538_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__35));
v___x_539_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_538_, v___x_537_);
return v___x_539_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__37(void){
_start:
{
lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; 
v___x_540_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__36, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__36_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__36);
v___x_541_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4);
v___x_542_ = lean_string_append(v___x_541_, v___x_540_);
return v___x_542_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__38(void){
_start:
{
lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; 
v___x_543_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_544_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__37, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__37_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__37);
v___x_545_ = lean_string_append(v___x_544_, v___x_543_);
return v___x_545_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__41(void){
_start:
{
uint8_t v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; 
v___x_549_ = 1;
v___x_550_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__40));
v___x_551_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_550_, v___x_549_);
return v___x_551_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__42(void){
_start:
{
lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; 
v___x_552_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__41, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__41_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__41);
v___x_553_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__4);
v___x_554_ = lean_string_append(v___x_553_, v___x_552_);
return v___x_554_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__43(void){
_start:
{
lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; 
v___x_555_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_556_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__42, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__42_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__42);
v___x_557_ = lean_string_append(v___x_556_, v___x_555_);
return v___x_557_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Firefox_instFromJsonProfileMeta_fromJson(lean_object* v_json_558_){
_start:
{
lean_object* v___x_559_; lean_object* v___y_560_; uint8_t v___y_561_; 
v___x_559_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__0(v_json_558_, v___x_559_);
v___y_560_ = _res.v0;
v___y_561_ = _res.v1;
}
if (v___y_561_ == 0)
{
lean_object* v___x_562_; lean_object* v___x_563_; uint8_t v_tag_564_; 
v___x_562_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__8, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__8_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__8);
v___x_563_ = lean_string_append(v___x_562_, v___y_560_);
lean_dec(v___y_560_);
v_tag_564_ = 0;
struct lean_results_1 _res = {v___x_563_, v_tag_564_};
return _res;
}
else
{
lean_object* v___x_565_; lean_object* v___y_566_; uint8_t v___y_567_; 
v___x_565_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__9));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__0(v_json_558_, v___x_565_);
v___y_566_ = _res.v0;
v___y_567_ = _res.v1;
}
if (v___y_567_ == 0)
{
lean_object* v___x_568_; lean_object* v___x_569_; uint8_t v_tag_570_; 
lean_dec(v___y_560_);
v___x_568_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__13, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__13_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__13);
v___x_569_ = lean_string_append(v___x_568_, v___y_566_);
lean_dec(v___y_566_);
v_tag_570_ = 0;
struct lean_results_1 _res = {v___x_569_, v_tag_570_};
return _res;
}
else
{
lean_object* v___x_571_; lean_object* v___y_572_; uint8_t v___y_573_; 
v___x_571_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__14));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__1(v_json_558_, v___x_571_);
v___y_572_ = _res.v0;
v___y_573_ = _res.v1;
}
if (v___y_573_ == 0)
{
lean_object* v___x_574_; lean_object* v___x_575_; uint8_t v_tag_576_; 
lean_dec(v___y_566_);
lean_dec(v___y_560_);
v___x_574_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__18, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__18_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__18);
v___x_575_ = lean_string_append(v___x_574_, v___y_572_);
lean_dec(v___y_572_);
v_tag_576_ = 0;
struct lean_results_1 _res = {v___x_575_, v_tag_576_};
return _res;
}
else
{
lean_object* v___x_577_; lean_object* v___y_578_; uint8_t v___y_579_; 
v___x_577_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__19));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(v_json_558_, v___x_577_);
v___y_578_ = _res.v0;
v___y_579_ = _res.v1;
}
if (v___y_579_ == 0)
{
lean_object* v___x_580_; lean_object* v___x_581_; uint8_t v_tag_582_; 
lean_dec(v___y_572_);
lean_dec(v___y_566_);
lean_dec(v___y_560_);
v___x_580_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__23, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__23_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__23);
v___x_581_ = lean_string_append(v___x_580_, v___y_578_);
lean_dec(v___y_578_);
v_tag_582_ = 0;
struct lean_results_1 _res = {v___x_581_, v_tag_582_};
return _res;
}
else
{
lean_object* v___x_583_; lean_object* v___y_584_; uint8_t v___y_585_; 
v___x_583_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__24));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(v_json_558_, v___x_583_);
v___y_584_ = _res.v0;
v___y_585_ = _res.v1;
}
if (v___y_585_ == 0)
{
lean_object* v___x_586_; lean_object* v___x_587_; uint8_t v_tag_588_; 
lean_dec(v___y_578_);
lean_dec(v___y_572_);
lean_dec(v___y_566_);
lean_dec(v___y_560_);
v___x_586_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__28, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__28_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__28);
v___x_587_ = lean_string_append(v___x_586_, v___y_584_);
lean_dec(v___y_584_);
v_tag_588_ = 0;
struct lean_results_1 _res = {v___x_587_, v_tag_588_};
return _res;
}
else
{
lean_object* v___x_589_; lean_object* v___y_590_; uint8_t v___y_591_; 
v___x_589_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__29));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(v_json_558_, v___x_589_);
v___y_590_ = _res.v0;
v___y_591_ = _res.v1;
}
if (v___y_591_ == 0)
{
lean_object* v___x_592_; lean_object* v___x_593_; uint8_t v_tag_594_; 
lean_dec(v___y_584_);
lean_dec(v___y_578_);
lean_dec(v___y_572_);
lean_dec(v___y_566_);
lean_dec(v___y_560_);
v___x_592_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__33, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__33_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__33);
v___x_593_ = lean_string_append(v___x_592_, v___y_590_);
lean_dec(v___y_590_);
v_tag_594_ = 0;
struct lean_results_1 _res = {v___x_593_, v_tag_594_};
return _res;
}
else
{
lean_object* v___x_595_; lean_object* v___y_596_; uint8_t v___y_597_; 
v___x_595_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__34));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(v_json_558_, v___x_595_);
v___y_596_ = _res.v0;
v___y_597_ = _res.v1;
}
if (v___y_597_ == 0)
{
lean_object* v___x_598_; lean_object* v___x_599_; uint8_t v_tag_600_; 
lean_dec(v___y_590_);
lean_dec(v___y_584_);
lean_dec(v___y_578_);
lean_dec(v___y_572_);
lean_dec(v___y_566_);
lean_dec(v___y_560_);
v___x_598_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__38, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__38_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__38);
v___x_599_ = lean_string_append(v___x_598_, v___y_596_);
lean_dec(v___y_596_);
v_tag_600_ = 0;
struct lean_results_1 _res = {v___x_599_, v_tag_600_};
return _res;
}
else
{
lean_object* v___x_601_; lean_object* v___y_602_; uint8_t v___y_603_; 
v___x_601_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__39));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__4(v_json_558_, v___x_601_);
v___y_602_ = _res.v0;
v___y_603_ = _res.v1;
}
if (v___y_603_ == 0)
{
lean_object* v___x_604_; lean_object* v___x_605_; uint8_t v_tag_606_; 
lean_dec(v___y_596_);
lean_dec(v___y_590_);
lean_dec(v___y_584_);
lean_dec(v___y_578_);
lean_dec(v___y_572_);
lean_dec(v___y_566_);
lean_dec(v___y_560_);
v___x_604_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__43, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__43_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__43);
v___x_605_ = lean_string_append(v___x_604_, v___y_602_);
lean_dec(v___y_602_);
v_tag_606_ = 0;
struct lean_results_1 _res = {v___x_605_, v_tag_606_};
return _res;
}
else
{
lean_object* v___x_607_; double v___x_608_; double v___x_609_; uint8_t v_tag_610_; 
v___x_607_ = lean_alloc_ctor(0, 6, 16);
lean_ctor_set(v___x_607_, 0, v___y_572_);
lean_ctor_set(v___x_607_, 1, v___y_578_);
lean_ctor_set(v___x_607_, 2, v___y_584_);
lean_ctor_set(v___x_607_, 3, v___y_590_);
lean_ctor_set(v___x_607_, 4, v___y_596_);
lean_ctor_set(v___x_607_, 5, v___y_602_);
v___x_608_ = lean_unbox_float(v___y_560_);
lean_dec(v___y_560_);
lean_ctor_set_float(v___x_607_, sizeof(void*)*6, v___x_608_);
v___x_609_ = lean_unbox_float(v___y_566_);
lean_dec(v___y_566_);
lean_ctor_set_float(v___x_607_, sizeof(void*)*6 + 8, v___x_609_);
v_tag_610_ = 1;
struct lean_results_1 _res = {v___x_607_, v_tag_610_};
return _res;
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
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonProfileMeta_fromJson___boxed(lean_object* v_json_611_){
_start:
{
lean_object* v_res_612_; 
{
struct lean_results_1 _res = l_Lean_Firefox_instFromJsonProfileMeta_fromJson(v_json_611_);
v_res_612_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_612_, 0, _res.v0);
}
lean_dec(v_json_611_);
return v_res_612_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__0_spec__0(size_t v_sz_615_, size_t v_i_616_, lean_object* v_bs_617_){
_start:
{
uint8_t v___x_618_; 
v___x_618_ = lean_usize_dec_lt(v_i_616_, v_sz_615_);
if (v___x_618_ == 0)
{
return v_bs_617_;
}
else
{
lean_object* v_v_619_; lean_object* v___x_620_; lean_object* v_bs_x27_621_; lean_object* v___x_622_; size_t v___x_623_; size_t v___x_624_; lean_object* v___x_625_; 
v_v_619_ = lean_array_uget(v_bs_617_, v_i_616_);
v___x_620_ = lean_unsigned_to_nat(0u);
v_bs_x27_621_ = lean_array_uset(v_bs_617_, v_i_616_, v___x_620_);
v___x_622_ = l_Lean_Firefox_instToJsonCategory_toJson(v_v_619_);
v___x_623_ = ((size_t)1ULL);
v___x_624_ = lean_usize_add(v_i_616_, v___x_623_);
v___x_625_ = lean_array_uset(v_bs_x27_621_, v_i_616_, v___x_622_);
v_i_616_ = v___x_624_;
v_bs_617_ = v___x_625_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__0_spec__0___boxed(lean_object* v_sz_627_, lean_object* v_i_628_, lean_object* v_bs_629_){
_start:
{
size_t v_sz_boxed_630_; size_t v_i_boxed_631_; lean_object* v_res_632_; 
v_sz_boxed_630_ = lean_unbox_usize(v_sz_627_);
lean_dec(v_sz_627_);
v_i_boxed_631_ = lean_unbox_usize(v_i_628_);
lean_dec(v_i_628_);
v_res_632_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__0_spec__0(v_sz_boxed_630_, v_i_boxed_631_, v_bs_629_);
return v_res_632_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__0(lean_object* v_a_633_){
_start:
{
size_t v_sz_634_; size_t v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; 
v_sz_634_ = lean_array_size(v_a_633_);
v___x_635_ = ((size_t)0ULL);
v___x_636_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__0_spec__0(v_sz_634_, v___x_635_, v_a_633_);
v___x_637_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_637_, 0, v___x_636_);
return v___x_637_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1_spec__2(size_t v_sz_638_, size_t v_i_639_, lean_object* v_bs_640_){
_start:
{
uint8_t v___x_641_; 
v___x_641_ = lean_usize_dec_lt(v_i_639_, v_sz_638_);
if (v___x_641_ == 0)
{
return v_bs_640_;
}
else
{
lean_object* v_v_642_; lean_object* v___x_643_; lean_object* v_bs_x27_644_; size_t v___x_645_; size_t v___x_646_; lean_object* v___x_647_; 
v_v_642_ = lean_array_uget(v_bs_640_, v_i_639_);
v___x_643_ = lean_unsigned_to_nat(0u);
v_bs_x27_644_ = lean_array_uset(v_bs_640_, v_i_639_, v___x_643_);
v___x_645_ = ((size_t)1ULL);
v___x_646_ = lean_usize_add(v_i_639_, v___x_645_);
v___x_647_ = lean_array_uset(v_bs_x27_644_, v_i_639_, v_v_642_);
v_i_639_ = v___x_646_;
v_bs_640_ = v___x_647_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1_spec__2___boxed(lean_object* v_sz_649_, lean_object* v_i_650_, lean_object* v_bs_651_){
_start:
{
size_t v_sz_boxed_652_; size_t v_i_boxed_653_; lean_object* v_res_654_; 
v_sz_boxed_652_ = lean_unbox_usize(v_sz_649_);
lean_dec(v_sz_649_);
v_i_boxed_653_ = lean_unbox_usize(v_i_650_);
lean_dec(v_i_650_);
v_res_654_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1_spec__2(v_sz_boxed_652_, v_i_boxed_653_, v_bs_651_);
return v_res_654_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1(lean_object* v_a_655_){
_start:
{
size_t v_sz_656_; size_t v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; 
v_sz_656_ = lean_array_size(v_a_655_);
v___x_657_ = ((size_t)0ULL);
v___x_658_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1_spec__2(v_sz_656_, v___x_657_, v_a_655_);
v___x_659_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_659_, 0, v___x_658_);
return v___x_659_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonProfileMeta_toJson(lean_object* v_x_660_){
_start:
{
double v_interval_661_; double v_startTime_662_; lean_object* v_categories_663_; lean_object* v_processType_664_; lean_object* v_product_665_; lean_object* v_preprocessedProfileVersion_666_; lean_object* v_markerSchema_667_; lean_object* v_sampleUnits_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; 
v_interval_661_ = lean_ctor_get_float(v_x_660_, sizeof(void*)*6);
v_startTime_662_ = lean_ctor_get_float(v_x_660_, sizeof(void*)*6 + 8);
v_categories_663_ = lean_ctor_get(v_x_660_, 0);
lean_inc_ref(v_categories_663_);
v_processType_664_ = lean_ctor_get(v_x_660_, 1);
lean_inc(v_processType_664_);
v_product_665_ = lean_ctor_get(v_x_660_, 2);
lean_inc_ref(v_product_665_);
v_preprocessedProfileVersion_666_ = lean_ctor_get(v_x_660_, 3);
lean_inc(v_preprocessedProfileVersion_666_);
v_markerSchema_667_ = lean_ctor_get(v_x_660_, 4);
lean_inc_ref(v_markerSchema_667_);
v_sampleUnits_668_ = lean_ctor_get(v_x_660_, 5);
lean_inc_ref(v_sampleUnits_668_);
lean_dec_ref(v_x_660_);
v___x_669_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__0));
v___x_670_ = l_Lean_Float_toJson(v_interval_661_);
v___x_671_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_671_, 0, v___x_669_);
lean_ctor_set(v___x_671_, 1, v___x_670_);
v___x_672_ = lean_box(0);
v___x_673_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_673_, 0, v___x_671_);
lean_ctor_set(v___x_673_, 1, v___x_672_);
v___x_674_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__9));
v___x_675_ = l_Lean_Float_toJson(v_startTime_662_);
v___x_676_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_676_, 0, v___x_674_);
lean_ctor_set(v___x_676_, 1, v___x_675_);
v___x_677_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_677_, 0, v___x_676_);
lean_ctor_set(v___x_677_, 1, v___x_672_);
v___x_678_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__14));
v___x_679_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__0(v_categories_663_);
v___x_680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_680_, 0, v___x_678_);
lean_ctor_set(v___x_680_, 1, v___x_679_);
v___x_681_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_681_, 0, v___x_680_);
lean_ctor_set(v___x_681_, 1, v___x_672_);
v___x_682_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__19));
v___x_683_ = l_Lean_JsonNumber_fromNat(v_processType_664_);
v___x_684_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_684_, 0, v___x_683_);
v___x_685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_685_, 0, v___x_682_);
lean_ctor_set(v___x_685_, 1, v___x_684_);
v___x_686_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_686_, 0, v___x_685_);
lean_ctor_set(v___x_686_, 1, v___x_672_);
v___x_687_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__24));
v___x_688_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_688_, 0, v_product_665_);
v___x_689_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_689_, 0, v___x_687_);
lean_ctor_set(v___x_689_, 1, v___x_688_);
v___x_690_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_690_, 0, v___x_689_);
lean_ctor_set(v___x_690_, 1, v___x_672_);
v___x_691_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__29));
v___x_692_ = l_Lean_JsonNumber_fromNat(v_preprocessedProfileVersion_666_);
v___x_693_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_693_, 0, v___x_692_);
v___x_694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_694_, 0, v___x_691_);
lean_ctor_set(v___x_694_, 1, v___x_693_);
v___x_695_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_695_, 0, v___x_694_);
lean_ctor_set(v___x_695_, 1, v___x_672_);
v___x_696_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__34));
v___x_697_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1(v_markerSchema_667_);
v___x_698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_698_, 0, v___x_696_);
lean_ctor_set(v___x_698_, 1, v___x_697_);
v___x_699_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_699_, 0, v___x_698_);
lean_ctor_set(v___x_699_, 1, v___x_672_);
v___x_700_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__39));
v___x_701_ = l_Lean_Firefox_instToJsonSampleUnits_toJson(v_sampleUnits_668_);
lean_dec_ref(v_sampleUnits_668_);
v___x_702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_702_, 0, v___x_700_);
lean_ctor_set(v___x_702_, 1, v___x_701_);
v___x_703_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_703_, 0, v___x_702_);
lean_ctor_set(v___x_703_, 1, v___x_672_);
v___x_704_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_704_, 0, v___x_703_);
lean_ctor_set(v___x_704_, 1, v___x_672_);
v___x_705_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_705_, 0, v___x_699_);
lean_ctor_set(v___x_705_, 1, v___x_704_);
v___x_706_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_706_, 0, v___x_695_);
lean_ctor_set(v___x_706_, 1, v___x_705_);
v___x_707_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_707_, 0, v___x_690_);
lean_ctor_set(v___x_707_, 1, v___x_706_);
v___x_708_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_708_, 0, v___x_686_);
lean_ctor_set(v___x_708_, 1, v___x_707_);
v___x_709_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_709_, 0, v___x_681_);
lean_ctor_set(v___x_709_, 1, v___x_708_);
v___x_710_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_710_, 0, v___x_677_);
lean_ctor_set(v___x_710_, 1, v___x_709_);
v___x_711_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_711_, 0, v___x_673_);
lean_ctor_set(v___x_711_, 1, v___x_710_);
v___x_712_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_713_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_711_, v___x_712_);
v___x_714_ = l_Lean_Json_mkObj(v___x_713_);
lean_dec(v___x_713_);
return v___x_714_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0_spec__0_spec__1(size_t v_sz_717_, size_t v_i_718_, lean_object* v_bs_719_){
_start:
{
uint8_t v___x_720_; 
v___x_720_ = lean_usize_dec_lt(v_i_718_, v_sz_717_);
if (v___x_720_ == 0)
{
uint8_t v_tag_721_; 
v_tag_721_ = 1;
struct lean_results_1 _res = {v_bs_719_, v_tag_721_};
return _res;
}
else
{
lean_object* v_v_722_; lean_object* v___y_723_; uint8_t v___y_724_; 
v_v_722_ = lean_array_uget_borrowed(v_bs_719_, v_i_718_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v_v_722_);
v___y_723_ = _res.v0;
v___y_724_ = _res.v1;
}
if (v___y_724_ == 0)
{
uint8_t v_tag_725_; 
lean_dec_ref(v_bs_719_);
v_tag_725_ = 0;
struct lean_results_1 _res = {v___y_723_, v_tag_725_};
return _res;
}
else
{
lean_object* v___x_726_; lean_object* v_bs_x27_727_; size_t v___x_728_; size_t v___x_729_; lean_object* v___x_730_; 
v___x_726_ = lean_unsigned_to_nat(0u);
v_bs_x27_727_ = lean_array_uset(v_bs_719_, v_i_718_, v___x_726_);
v___x_728_ = ((size_t)1ULL);
v___x_729_ = lean_usize_add(v_i_718_, v___x_728_);
v___x_730_ = lean_array_uset(v_bs_x27_727_, v_i_718_, v___y_723_);
v_i_718_ = v___x_729_;
v_bs_719_ = v___x_730_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0_spec__0_spec__1___boxed(lean_object* v_sz_733_, lean_object* v_i_734_, lean_object* v_bs_735_){
_start:
{
size_t v_sz_boxed_736_; size_t v_i_boxed_737_; lean_object* v_res_738_; 
v_sz_boxed_736_ = lean_unbox_usize(v_sz_733_);
lean_dec(v_sz_733_);
v_i_boxed_737_ = lean_unbox_usize(v_i_734_);
lean_dec(v_i_734_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0_spec__0_spec__1(v_sz_boxed_736_, v_i_boxed_737_, v_bs_735_);
v_res_738_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_738_, 0, _res.v0);
}
return v_res_738_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0_spec__0(lean_object* v_x_739_){
_start:
{
if (lean_obj_tag(v_x_739_) == 4)
{
lean_object* v_elems_740_; size_t v_sz_741_; size_t v___x_742_; 
v_elems_740_ = lean_ctor_get(v_x_739_, 0);
lean_inc_ref(v_elems_740_);
lean_dec_ref_known(v_x_739_, 1);
v_sz_741_ = lean_array_size(v_elems_740_);
v___x_742_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0_spec__0_spec__1(v_sz_741_, v___x_742_, v_elems_740_);
}
else
{
lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; uint8_t v_tag_751_; 
v___x_745_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_746_ = lean_unsigned_to_nat(80u);
v___x_747_ = l_Lean_Json_pretty(v_x_739_, v___x_746_);
v___x_748_ = lean_string_append(v___x_745_, v___x_747_);
lean_dec_ref(v___x_747_);
v___x_749_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_750_ = lean_string_append(v___x_748_, v___x_749_);
v_tag_751_ = 0;
struct lean_results_1 _res = {v___x_750_, v_tag_751_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0_spec__0___boxed(lean_object* v_x_752_){
_start:
{
lean_object* v_res_753_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0_spec__0(v_x_752_);
v_res_753_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_753_, 0, _res.v0);
}
return v_res_753_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(lean_object* v_j_754_, lean_object* v_k_755_){
_start:
{
lean_object* v___x_756_; 
v___x_756_ = l_Lean_Json_getObjValD(v_j_754_, v_k_755_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0_spec__0(v___x_756_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0___boxed(lean_object* v_j_759_, lean_object* v_k_760_){
_start:
{
lean_object* v_res_761_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(v_j_759_, v_k_760_);
v_res_761_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_761_, 0, _res.v0);
}
lean_dec_ref(v_k_760_);
lean_dec(v_j_759_);
return v_res_761_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__4(lean_object* v_x_764_){
_start:
{
if (lean_obj_tag(v_x_764_) == 0)
{
lean_object* v___x_765_; 
v___x_765_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__4___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_765_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_765_);
lean_dec_ref(v___x_765_);
return _res;
}
else
{
lean_object* v___y_766_; uint8_t v___y_767_; 
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v_x_764_);
v___y_766_ = _res.v0;
v___y_767_ = _res.v1;
}
if (v___y_767_ == 0)
{
uint8_t v_tag_768_; 
v_tag_768_ = 0;
struct lean_results_1 _res = {v___y_766_, v_tag_768_};
return _res;
}
else
{
lean_object* v___x_769_; uint8_t v_tag_770_; 
v___x_769_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_769_, 0, v___y_766_);
v_tag_770_ = 1;
struct lean_results_1 _res = {v___x_769_, v_tag_770_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__4___boxed(lean_object* v_x_771_){
_start:
{
lean_object* v_res_772_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__4(v_x_771_);
v_res_772_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_772_, 0, _res.v0);
}
lean_dec(v_x_771_);
return v_res_772_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__5(size_t v_sz_773_, size_t v_i_774_, lean_object* v_bs_775_){
_start:
{
uint8_t v___x_776_; 
v___x_776_ = lean_usize_dec_lt(v_i_774_, v_sz_773_);
if (v___x_776_ == 0)
{
uint8_t v_tag_777_; 
v_tag_777_ = 1;
struct lean_results_1 _res = {v_bs_775_, v_tag_777_};
return _res;
}
else
{
lean_object* v_v_778_; lean_object* v___y_779_; uint8_t v___y_780_; 
v_v_778_ = lean_array_uget_borrowed(v_bs_775_, v_i_774_);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__4(v_v_778_);
v___y_779_ = _res.v0;
v___y_780_ = _res.v1;
}
if (v___y_780_ == 0)
{
uint8_t v_tag_781_; 
lean_dec_ref(v_bs_775_);
v_tag_781_ = 0;
struct lean_results_1 _res = {v___y_779_, v_tag_781_};
return _res;
}
else
{
lean_object* v___x_782_; lean_object* v_bs_x27_783_; size_t v___x_784_; size_t v___x_785_; lean_object* v___x_786_; 
v___x_782_ = lean_unsigned_to_nat(0u);
v_bs_x27_783_ = lean_array_uset(v_bs_775_, v_i_774_, v___x_782_);
v___x_784_ = ((size_t)1ULL);
v___x_785_ = lean_usize_add(v_i_774_, v___x_784_);
v___x_786_ = lean_array_uset(v_bs_x27_783_, v_i_774_, v___y_779_);
v_i_774_ = v___x_785_;
v_bs_775_ = v___x_786_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__5___boxed(lean_object* v_sz_789_, lean_object* v_i_790_, lean_object* v_bs_791_){
_start:
{
size_t v_sz_boxed_792_; size_t v_i_boxed_793_; lean_object* v_res_794_; 
v_sz_boxed_792_ = lean_unbox_usize(v_sz_789_);
lean_dec(v_sz_789_);
v_i_boxed_793_ = lean_unbox_usize(v_i_790_);
lean_dec(v_i_790_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__5(v_sz_boxed_792_, v_i_boxed_793_, v_bs_791_);
v_res_794_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_794_, 0, _res.v0);
}
return v_res_794_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2(lean_object* v_x_795_){
_start:
{
if (lean_obj_tag(v_x_795_) == 4)
{
lean_object* v_elems_796_; size_t v_sz_797_; size_t v___x_798_; 
v_elems_796_ = lean_ctor_get(v_x_795_, 0);
lean_inc_ref(v_elems_796_);
lean_dec_ref_known(v_x_795_, 1);
v_sz_797_ = lean_array_size(v_elems_796_);
v___x_798_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2_spec__5(v_sz_797_, v___x_798_, v_elems_796_);
}
else
{
lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; uint8_t v_tag_807_; 
v___x_801_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_802_ = lean_unsigned_to_nat(80u);
v___x_803_ = l_Lean_Json_pretty(v_x_795_, v___x_802_);
v___x_804_ = lean_string_append(v___x_801_, v___x_803_);
lean_dec_ref(v___x_803_);
v___x_805_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_806_ = lean_string_append(v___x_804_, v___x_805_);
v_tag_807_ = 0;
struct lean_results_1 _res = {v___x_806_, v_tag_807_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2___boxed(lean_object* v_x_808_){
_start:
{
lean_object* v_res_809_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2(v_x_808_);
v_res_809_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_809_, 0, _res.v0);
}
return v_res_809_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(lean_object* v_j_810_, lean_object* v_k_811_){
_start:
{
lean_object* v___x_812_; 
v___x_812_ = l_Lean_Json_getObjValD(v_j_810_, v_k_811_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1_spec__2(v___x_812_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1___boxed(lean_object* v_j_815_, lean_object* v_k_816_){
_start:
{
lean_object* v_res_817_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(v_j_815_, v_k_816_);
v_res_817_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_817_, 0, _res.v0);
}
lean_dec_ref(v_k_816_);
lean_dec(v_j_815_);
return v_res_817_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__3(void){
_start:
{
uint8_t v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; 
v___x_824_ = 1;
v___x_825_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__2));
v___x_826_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_825_, v___x_824_);
return v___x_826_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4(void){
_start:
{
lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; 
v___x_827_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_828_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__3);
v___x_829_ = lean_string_append(v___x_828_, v___x_827_);
return v___x_829_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__6(void){
_start:
{
uint8_t v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; 
v___x_832_ = 1;
v___x_833_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__5));
v___x_834_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_833_, v___x_832_);
return v___x_834_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__7(void){
_start:
{
lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; 
v___x_835_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__6, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__6);
v___x_836_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4);
v___x_837_ = lean_string_append(v___x_836_, v___x_835_);
return v___x_837_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__8(void){
_start:
{
lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; 
v___x_838_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_839_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__7, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__7);
v___x_840_ = lean_string_append(v___x_839_, v___x_838_);
return v___x_840_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__11(void){
_start:
{
uint8_t v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; 
v___x_844_ = 1;
v___x_845_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__10));
v___x_846_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_845_, v___x_844_);
return v___x_846_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__12(void){
_start:
{
lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; 
v___x_847_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__11, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__11_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__11);
v___x_848_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4);
v___x_849_ = lean_string_append(v___x_848_, v___x_847_);
return v___x_849_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__13(void){
_start:
{
lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; 
v___x_850_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_851_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__12, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__12_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__12);
v___x_852_ = lean_string_append(v___x_851_, v___x_850_);
return v___x_852_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__16(void){
_start:
{
uint8_t v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; 
v___x_856_ = 1;
v___x_857_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__15));
v___x_858_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_857_, v___x_856_);
return v___x_858_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__17(void){
_start:
{
lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; 
v___x_859_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__16, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__16_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__16);
v___x_860_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4);
v___x_861_ = lean_string_append(v___x_860_, v___x_859_);
return v___x_861_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__18(void){
_start:
{
lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; 
v___x_862_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_863_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__17, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__17_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__17);
v___x_864_ = lean_string_append(v___x_863_, v___x_862_);
return v___x_864_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__21(void){
_start:
{
uint8_t v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; 
v___x_868_ = 1;
v___x_869_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__20));
v___x_870_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_869_, v___x_868_);
return v___x_870_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__22(void){
_start:
{
lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; 
v___x_871_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__21, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__21_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__21);
v___x_872_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4);
v___x_873_ = lean_string_append(v___x_872_, v___x_871_);
return v___x_873_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__23(void){
_start:
{
lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; 
v___x_874_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_875_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__22, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__22_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__22);
v___x_876_ = lean_string_append(v___x_875_, v___x_874_);
return v___x_876_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26(void){
_start:
{
uint8_t v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; 
v___x_880_ = 1;
v___x_881_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__25));
v___x_882_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_881_, v___x_880_);
return v___x_882_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__27(void){
_start:
{
lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; 
v___x_883_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26);
v___x_884_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__4);
v___x_885_ = lean_string_append(v___x_884_, v___x_883_);
return v___x_885_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__28(void){
_start:
{
lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; 
v___x_886_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_887_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__27, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__27_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__27);
v___x_888_ = lean_string_append(v___x_887_, v___x_886_);
return v___x_888_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Firefox_instFromJsonStackTable_fromJson(lean_object* v_json_889_){
_start:
{
lean_object* v___x_890_; lean_object* v___y_891_; uint8_t v___y_892_; 
v___x_890_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(v_json_889_, v___x_890_);
v___y_891_ = _res.v0;
v___y_892_ = _res.v1;
}
if (v___y_892_ == 0)
{
lean_object* v___x_893_; lean_object* v___x_894_; uint8_t v_tag_895_; 
v___x_893_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__8, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__8_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__8);
v___x_894_ = lean_string_append(v___x_893_, v___y_891_);
lean_dec(v___y_891_);
v_tag_895_ = 0;
struct lean_results_1 _res = {v___x_894_, v_tag_895_};
return _res;
}
else
{
lean_object* v___x_896_; lean_object* v___y_897_; uint8_t v___y_898_; 
v___x_896_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__9));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(v_json_889_, v___x_896_);
v___y_897_ = _res.v0;
v___y_898_ = _res.v1;
}
if (v___y_898_ == 0)
{
lean_object* v___x_899_; lean_object* v___x_900_; uint8_t v_tag_901_; 
lean_dec(v___y_891_);
v___x_899_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__13, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__13_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__13);
v___x_900_ = lean_string_append(v___x_899_, v___y_897_);
lean_dec(v___y_897_);
v_tag_901_ = 0;
struct lean_results_1 _res = {v___x_900_, v_tag_901_};
return _res;
}
else
{
lean_object* v___x_902_; lean_object* v___y_903_; uint8_t v___y_904_; 
v___x_902_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__14));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(v_json_889_, v___x_902_);
v___y_903_ = _res.v0;
v___y_904_ = _res.v1;
}
if (v___y_904_ == 0)
{
lean_object* v___x_905_; lean_object* v___x_906_; uint8_t v_tag_907_; 
lean_dec(v___y_897_);
lean_dec(v___y_891_);
v___x_905_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__18, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__18_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__18);
v___x_906_ = lean_string_append(v___x_905_, v___y_903_);
lean_dec(v___y_903_);
v_tag_907_ = 0;
struct lean_results_1 _res = {v___x_906_, v_tag_907_};
return _res;
}
else
{
lean_object* v___x_908_; lean_object* v___y_909_; uint8_t v___y_910_; 
v___x_908_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__19));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(v_json_889_, v___x_908_);
v___y_909_ = _res.v0;
v___y_910_ = _res.v1;
}
if (v___y_910_ == 0)
{
lean_object* v___x_911_; lean_object* v___x_912_; uint8_t v_tag_913_; 
lean_dec(v___y_903_);
lean_dec(v___y_897_);
lean_dec(v___y_891_);
v___x_911_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__23, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__23_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__23);
v___x_912_ = lean_string_append(v___x_911_, v___y_909_);
lean_dec(v___y_909_);
v_tag_913_ = 0;
struct lean_results_1 _res = {v___x_912_, v_tag_913_};
return _res;
}
else
{
lean_object* v___x_914_; lean_object* v___y_915_; uint8_t v___y_916_; 
v___x_914_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(v_json_889_, v___x_914_);
v___y_915_ = _res.v0;
v___y_916_ = _res.v1;
}
if (v___y_916_ == 0)
{
lean_object* v___x_917_; lean_object* v___x_918_; uint8_t v_tag_919_; 
lean_dec(v___y_909_);
lean_dec(v___y_903_);
lean_dec(v___y_897_);
lean_dec(v___y_891_);
v___x_917_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__28, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__28_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__28);
v___x_918_ = lean_string_append(v___x_917_, v___y_915_);
lean_dec(v___y_915_);
v_tag_919_ = 0;
struct lean_results_1 _res = {v___x_918_, v_tag_919_};
return _res;
}
else
{
lean_object* v___x_920_; uint8_t v_tag_921_; 
v___x_920_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_920_, 0, v___y_891_);
lean_ctor_set(v___x_920_, 1, v___y_897_);
lean_ctor_set(v___x_920_, 2, v___y_903_);
lean_ctor_set(v___x_920_, 3, v___y_909_);
lean_ctor_set(v___x_920_, 4, v___y_915_);
v_tag_921_ = 1;
struct lean_results_1 _res = {v___x_920_, v_tag_921_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonStackTable_fromJson___boxed(lean_object* v_json_922_){
_start:
{
lean_object* v_res_923_; 
{
struct lean_results_1 _res = l_Lean_Firefox_instFromJsonStackTable_fromJson(v_json_922_);
v_res_923_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_923_, 0, _res.v0);
}
lean_dec(v_json_922_);
return v_res_923_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1_spec__2(lean_object* v_x_926_){
_start:
{
if (!lean_is_scalar(v_x_926_))
{
lean_object* v_val_928_; lean_object* v___x_930_; uint8_t v_isShared_931_; uint8_t v_isSharedCheck_936_; 
v_val_928_ = lean_ctor_get(v_x_926_, 0);
v_isSharedCheck_936_ = !lean_is_exclusive(v_x_926_);
if (v_isSharedCheck_936_ == 0)
{
v___x_930_ = v_x_926_;
v_isShared_931_ = v_isSharedCheck_936_;
goto v_resetjp_929_;
}
else
{
lean_inc(v_val_928_);
lean_dec(v_x_926_);
v___x_930_ = lean_box(0);
v_isShared_931_ = v_isSharedCheck_936_;
goto v_resetjp_929_;
}
v_resetjp_929_:
{
lean_object* v___x_932_; lean_object* v___x_934_; 
v___x_932_ = l_Lean_JsonNumber_fromNat(v_val_928_);
if (v_isShared_931_ == 0)
{
lean_ctor_set_tag(v___x_930_, 2);
lean_ctor_set(v___x_930_, 0, v___x_932_);
v___x_934_ = v___x_930_;
goto v_reusejp_933_;
}
else
{
lean_object* v_reuseFailAlloc_935_; 
v_reuseFailAlloc_935_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_935_, 0, v___x_932_);
v___x_934_ = v_reuseFailAlloc_935_;
goto v_reusejp_933_;
}
v_reusejp_933_:
{
return v___x_934_;
}
}
}
else
{
lean_object* v___x_927_; 
v___x_927_ = lean_box(0);
return v___x_927_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1_spec__3(size_t v_sz_937_, size_t v_i_938_, lean_object* v_bs_939_){
_start:
{
uint8_t v___x_940_; 
v___x_940_ = lean_usize_dec_lt(v_i_938_, v_sz_937_);
if (v___x_940_ == 0)
{
return v_bs_939_;
}
else
{
lean_object* v_v_941_; lean_object* v___x_942_; lean_object* v_bs_x27_943_; lean_object* v___x_944_; size_t v___x_945_; size_t v___x_946_; lean_object* v___x_947_; 
v_v_941_ = lean_array_uget(v_bs_939_, v_i_938_);
v___x_942_ = lean_unsigned_to_nat(0u);
v_bs_x27_943_ = lean_array_uset(v_bs_939_, v_i_938_, v___x_942_);
v___x_944_ = l_Lean_Option_toJson___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1_spec__2(v_v_941_);
v___x_945_ = ((size_t)1ULL);
v___x_946_ = lean_usize_add(v_i_938_, v___x_945_);
v___x_947_ = lean_array_uset(v_bs_x27_943_, v_i_938_, v___x_944_);
v_i_938_ = v___x_946_;
v_bs_939_ = v___x_947_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1_spec__3___boxed(lean_object* v_sz_949_, lean_object* v_i_950_, lean_object* v_bs_951_){
_start:
{
size_t v_sz_boxed_952_; size_t v_i_boxed_953_; lean_object* v_res_954_; 
v_sz_boxed_952_ = lean_unbox_usize(v_sz_949_);
lean_dec(v_sz_949_);
v_i_boxed_953_ = lean_unbox_usize(v_i_950_);
lean_dec(v_i_950_);
v_res_954_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1_spec__3(v_sz_boxed_952_, v_i_boxed_953_, v_bs_951_);
return v_res_954_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(lean_object* v_a_955_){
_start:
{
size_t v_sz_956_; size_t v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; 
v_sz_956_ = lean_array_size(v_a_955_);
v___x_957_ = ((size_t)0ULL);
v___x_958_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1_spec__3(v_sz_956_, v___x_957_, v_a_955_);
v___x_959_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_959_, 0, v___x_958_);
return v___x_959_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0_spec__0(size_t v_sz_960_, size_t v_i_961_, lean_object* v_bs_962_){
_start:
{
uint8_t v___x_963_; 
v___x_963_ = lean_usize_dec_lt(v_i_961_, v_sz_960_);
if (v___x_963_ == 0)
{
return v_bs_962_;
}
else
{
lean_object* v_v_964_; lean_object* v___x_965_; lean_object* v_bs_x27_966_; lean_object* v___x_967_; lean_object* v___x_968_; size_t v___x_969_; size_t v___x_970_; lean_object* v___x_971_; 
v_v_964_ = lean_array_uget(v_bs_962_, v_i_961_);
v___x_965_ = lean_unsigned_to_nat(0u);
v_bs_x27_966_ = lean_array_uset(v_bs_962_, v_i_961_, v___x_965_);
v___x_967_ = l_Lean_JsonNumber_fromNat(v_v_964_);
v___x_968_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_968_, 0, v___x_967_);
v___x_969_ = ((size_t)1ULL);
v___x_970_ = lean_usize_add(v_i_961_, v___x_969_);
v___x_971_ = lean_array_uset(v_bs_x27_966_, v_i_961_, v___x_968_);
v_i_961_ = v___x_970_;
v_bs_962_ = v___x_971_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0_spec__0___boxed(lean_object* v_sz_973_, lean_object* v_i_974_, lean_object* v_bs_975_){
_start:
{
size_t v_sz_boxed_976_; size_t v_i_boxed_977_; lean_object* v_res_978_; 
v_sz_boxed_976_ = lean_unbox_usize(v_sz_973_);
lean_dec(v_sz_973_);
v_i_boxed_977_ = lean_unbox_usize(v_i_974_);
lean_dec(v_i_974_);
v_res_978_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0_spec__0(v_sz_boxed_976_, v_i_boxed_977_, v_bs_975_);
return v_res_978_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(lean_object* v_a_979_){
_start:
{
size_t v_sz_980_; size_t v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; 
v_sz_980_ = lean_array_size(v_a_979_);
v___x_981_ = ((size_t)0ULL);
v___x_982_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0_spec__0(v_sz_980_, v___x_981_, v_a_979_);
v___x_983_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_983_, 0, v___x_982_);
return v___x_983_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonStackTable_toJson(lean_object* v_x_984_){
_start:
{
lean_object* v_frame_985_; lean_object* v_category_986_; lean_object* v_subcategory_987_; lean_object* v_prefix_988_; lean_object* v_length_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; 
v_frame_985_ = lean_ctor_get(v_x_984_, 0);
lean_inc_ref(v_frame_985_);
v_category_986_ = lean_ctor_get(v_x_984_, 1);
lean_inc_ref(v_category_986_);
v_subcategory_987_ = lean_ctor_get(v_x_984_, 2);
lean_inc_ref(v_subcategory_987_);
v_prefix_988_ = lean_ctor_get(v_x_984_, 3);
lean_inc_ref(v_prefix_988_);
v_length_989_ = lean_ctor_get(v_x_984_, 4);
lean_inc(v_length_989_);
lean_dec_ref(v_x_984_);
v___x_990_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__0));
v___x_991_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(v_frame_985_);
v___x_992_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_992_, 0, v___x_990_);
lean_ctor_set(v___x_992_, 1, v___x_991_);
v___x_993_ = lean_box(0);
v___x_994_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_994_, 0, v___x_992_);
lean_ctor_set(v___x_994_, 1, v___x_993_);
v___x_995_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__9));
v___x_996_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(v_category_986_);
v___x_997_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_997_, 0, v___x_995_);
lean_ctor_set(v___x_997_, 1, v___x_996_);
v___x_998_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_998_, 0, v___x_997_);
lean_ctor_set(v___x_998_, 1, v___x_993_);
v___x_999_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__14));
v___x_1000_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(v_subcategory_987_);
v___x_1001_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1001_, 0, v___x_999_);
lean_ctor_set(v___x_1001_, 1, v___x_1000_);
v___x_1002_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1002_, 0, v___x_1001_);
lean_ctor_set(v___x_1002_, 1, v___x_993_);
v___x_1003_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__19));
v___x_1004_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(v_prefix_988_);
v___x_1005_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1005_, 0, v___x_1003_);
lean_ctor_set(v___x_1005_, 1, v___x_1004_);
v___x_1006_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1006_, 0, v___x_1005_);
lean_ctor_set(v___x_1006_, 1, v___x_993_);
v___x_1007_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_1008_ = l_Lean_JsonNumber_fromNat(v_length_989_);
v___x_1009_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1009_, 0, v___x_1008_);
v___x_1010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1010_, 0, v___x_1007_);
lean_ctor_set(v___x_1010_, 1, v___x_1009_);
v___x_1011_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1011_, 0, v___x_1010_);
lean_ctor_set(v___x_1011_, 1, v___x_993_);
v___x_1012_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1012_, 0, v___x_1011_);
lean_ctor_set(v___x_1012_, 1, v___x_993_);
v___x_1013_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1013_, 0, v___x_1006_);
lean_ctor_set(v___x_1013_, 1, v___x_1012_);
v___x_1014_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1014_, 0, v___x_1002_);
lean_ctor_set(v___x_1014_, 1, v___x_1013_);
v___x_1015_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1015_, 0, v___x_998_);
lean_ctor_set(v___x_1015_, 1, v___x_1014_);
v___x_1016_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1016_, 0, v___x_994_);
lean_ctor_set(v___x_1016_, 1, v___x_1015_);
v___x_1017_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_1018_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_1016_, v___x_1017_);
v___x_1019_ = l_Lean_Json_mkObj(v___x_1018_);
lean_dec(v___x_1018_);
return v___x_1019_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0_spec__0_spec__1(size_t v_sz_1022_, size_t v_i_1023_, lean_object* v_bs_1024_){
_start:
{
uint8_t v___x_1025_; 
v___x_1025_ = lean_usize_dec_lt(v_i_1023_, v_sz_1022_);
if (v___x_1025_ == 0)
{
uint8_t v_tag_1026_; 
v_tag_1026_ = 1;
struct lean_results_1 _res = {v_bs_1024_, v_tag_1026_};
return _res;
}
else
{
lean_object* v_v_1027_; lean_object* v___y_1028_; uint8_t v___y_1029_; 
v_v_1027_ = lean_array_uget_borrowed(v_bs_1024_, v_i_1023_);
lean_inc(v_v_1027_);
{
struct lean_results_1 _res = l_Lean_Float_fromJson_x3f(v_v_1027_);
v___y_1028_ = _res.v0;
v___y_1029_ = _res.v1;
}
if (v___y_1029_ == 0)
{
uint8_t v_tag_1030_; 
lean_dec_ref(v_bs_1024_);
v_tag_1030_ = 0;
struct lean_results_1 _res = {v___y_1028_, v_tag_1030_};
return _res;
}
else
{
lean_object* v___x_1031_; lean_object* v_bs_x27_1032_; size_t v___x_1033_; size_t v___x_1034_; lean_object* v___x_1035_; 
v___x_1031_ = lean_unsigned_to_nat(0u);
v_bs_x27_1032_ = lean_array_uset(v_bs_1024_, v_i_1023_, v___x_1031_);
v___x_1033_ = ((size_t)1ULL);
v___x_1034_ = lean_usize_add(v_i_1023_, v___x_1033_);
v___x_1035_ = lean_array_uset(v_bs_x27_1032_, v_i_1023_, v___y_1028_);
v_i_1023_ = v___x_1034_;
v_bs_1024_ = v___x_1035_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0_spec__0_spec__1___boxed(lean_object* v_sz_1038_, lean_object* v_i_1039_, lean_object* v_bs_1040_){
_start:
{
size_t v_sz_boxed_1041_; size_t v_i_boxed_1042_; lean_object* v_res_1043_; 
v_sz_boxed_1041_ = lean_unbox_usize(v_sz_1038_);
lean_dec(v_sz_1038_);
v_i_boxed_1042_ = lean_unbox_usize(v_i_1039_);
lean_dec(v_i_1039_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0_spec__0_spec__1(v_sz_boxed_1041_, v_i_boxed_1042_, v_bs_1040_);
v_res_1043_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1043_, 0, _res.v0);
}
return v_res_1043_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0_spec__0(lean_object* v_x_1044_){
_start:
{
if (lean_obj_tag(v_x_1044_) == 4)
{
lean_object* v_elems_1045_; size_t v_sz_1046_; size_t v___x_1047_; 
v_elems_1045_ = lean_ctor_get(v_x_1044_, 0);
lean_inc_ref(v_elems_1045_);
lean_dec_ref_known(v_x_1044_, 1);
v_sz_1046_ = lean_array_size(v_elems_1045_);
v___x_1047_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0_spec__0_spec__1(v_sz_1046_, v___x_1047_, v_elems_1045_);
}
else
{
lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; uint8_t v_tag_1056_; 
v___x_1050_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_1051_ = lean_unsigned_to_nat(80u);
v___x_1052_ = l_Lean_Json_pretty(v_x_1044_, v___x_1051_);
v___x_1053_ = lean_string_append(v___x_1050_, v___x_1052_);
lean_dec_ref(v___x_1052_);
v___x_1054_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_1055_ = lean_string_append(v___x_1053_, v___x_1054_);
v_tag_1056_ = 0;
struct lean_results_1 _res = {v___x_1055_, v_tag_1056_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0_spec__0___boxed(lean_object* v_x_1057_){
_start:
{
lean_object* v_res_1058_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0_spec__0(v_x_1057_);
v_res_1058_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1058_, 0, _res.v0);
}
return v_res_1058_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0(lean_object* v_j_1059_, lean_object* v_k_1060_){
_start:
{
lean_object* v___x_1061_; 
v___x_1061_ = l_Lean_Json_getObjValD(v_j_1059_, v_k_1060_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0_spec__0(v___x_1061_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0___boxed(lean_object* v_j_1064_, lean_object* v_k_1065_){
_start:
{
lean_object* v_res_1066_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0(v_j_1064_, v_k_1065_);
v_res_1066_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1066_, 0, _res.v0);
}
lean_dec_ref(v_k_1065_);
lean_dec(v_j_1064_);
return v_res_1066_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1_spec__2_spec__4(size_t v_sz_1067_, size_t v_i_1068_, lean_object* v_bs_1069_){
_start:
{
uint8_t v___x_1070_; 
v___x_1070_ = lean_usize_dec_lt(v_i_1068_, v_sz_1067_);
if (v___x_1070_ == 0)
{
uint8_t v_tag_1071_; 
v_tag_1071_ = 1;
struct lean_results_1 _res = {v_bs_1069_, v_tag_1071_};
return _res;
}
else
{
lean_object* v_v_1072_; lean_object* v___y_1073_; uint8_t v___y_1074_; 
v_v_1072_ = lean_array_uget_borrowed(v_bs_1069_, v_i_1068_);
lean_inc(v_v_1072_);
{
struct lean_results_1 _res = l_Lean_Float_fromJson_x3f(v_v_1072_);
v___y_1073_ = _res.v0;
v___y_1074_ = _res.v1;
}
if (v___y_1074_ == 0)
{
uint8_t v_tag_1075_; 
lean_dec_ref(v_bs_1069_);
v_tag_1075_ = 0;
struct lean_results_1 _res = {v___y_1073_, v_tag_1075_};
return _res;
}
else
{
lean_object* v___x_1076_; lean_object* v_bs_x27_1077_; size_t v___x_1078_; size_t v___x_1079_; lean_object* v___x_1080_; 
v___x_1076_ = lean_unsigned_to_nat(0u);
v_bs_x27_1077_ = lean_array_uset(v_bs_1069_, v_i_1068_, v___x_1076_);
v___x_1078_ = ((size_t)1ULL);
v___x_1079_ = lean_usize_add(v_i_1068_, v___x_1078_);
v___x_1080_ = lean_array_uset(v_bs_x27_1077_, v_i_1068_, v___y_1073_);
v_i_1068_ = v___x_1079_;
v_bs_1069_ = v___x_1080_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1_spec__2_spec__4___boxed(lean_object* v_sz_1083_, lean_object* v_i_1084_, lean_object* v_bs_1085_){
_start:
{
size_t v_sz_boxed_1086_; size_t v_i_boxed_1087_; lean_object* v_res_1088_; 
v_sz_boxed_1086_ = lean_unbox_usize(v_sz_1083_);
lean_dec(v_sz_1083_);
v_i_boxed_1087_ = lean_unbox_usize(v_i_1084_);
lean_dec(v_i_1084_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1_spec__2_spec__4(v_sz_boxed_1086_, v_i_boxed_1087_, v_bs_1085_);
v_res_1088_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1088_, 0, _res.v0);
}
return v_res_1088_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1_spec__2(lean_object* v_x_1089_){
_start:
{
if (lean_obj_tag(v_x_1089_) == 4)
{
lean_object* v_elems_1090_; size_t v_sz_1091_; size_t v___x_1092_; 
v_elems_1090_ = lean_ctor_get(v_x_1089_, 0);
lean_inc_ref(v_elems_1090_);
lean_dec_ref_known(v_x_1089_, 1);
v_sz_1091_ = lean_array_size(v_elems_1090_);
v___x_1092_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1_spec__2_spec__4(v_sz_1091_, v___x_1092_, v_elems_1090_);
}
else
{
lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; uint8_t v_tag_1101_; 
v___x_1095_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_1096_ = lean_unsigned_to_nat(80u);
v___x_1097_ = l_Lean_Json_pretty(v_x_1089_, v___x_1096_);
v___x_1098_ = lean_string_append(v___x_1095_, v___x_1097_);
lean_dec_ref(v___x_1097_);
v___x_1099_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_1100_ = lean_string_append(v___x_1098_, v___x_1099_);
v_tag_1101_ = 0;
struct lean_results_1 _res = {v___x_1100_, v_tag_1101_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1_spec__2___boxed(lean_object* v_x_1102_){
_start:
{
lean_object* v_res_1103_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1_spec__2(v_x_1102_);
v_res_1103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1103_, 0, _res.v0);
}
return v_res_1103_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1(lean_object* v_j_1104_, lean_object* v_k_1105_){
_start:
{
lean_object* v___x_1106_; 
v___x_1106_ = l_Lean_Json_getObjValD(v_j_1104_, v_k_1105_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1_spec__2(v___x_1106_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1___boxed(lean_object* v_j_1109_, lean_object* v_k_1110_){
_start:
{
lean_object* v_res_1111_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1(v_j_1109_, v_k_1110_);
v_res_1111_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1111_, 0, _res.v0);
}
lean_dec_ref(v_k_1110_);
lean_dec(v_j_1109_);
return v_res_1111_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__3(void){
_start:
{
uint8_t v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; 
v___x_1118_ = 1;
v___x_1119_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__2));
v___x_1120_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1119_, v___x_1118_);
return v___x_1120_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4(void){
_start:
{
lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; 
v___x_1121_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_1122_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__3);
v___x_1123_ = lean_string_append(v___x_1122_, v___x_1121_);
return v___x_1123_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__6(void){
_start:
{
uint8_t v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; 
v___x_1126_ = 1;
v___x_1127_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__5));
v___x_1128_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1127_, v___x_1126_);
return v___x_1128_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__7(void){
_start:
{
lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; 
v___x_1129_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__6, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__6);
v___x_1130_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4);
v___x_1131_ = lean_string_append(v___x_1130_, v___x_1129_);
return v___x_1131_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__8(void){
_start:
{
lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; 
v___x_1132_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1133_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__7, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__7);
v___x_1134_ = lean_string_append(v___x_1133_, v___x_1132_);
return v___x_1134_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__9(void){
_start:
{
lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; 
v___x_1135_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__6, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__6);
v___x_1136_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4);
v___x_1137_ = lean_string_append(v___x_1136_, v___x_1135_);
return v___x_1137_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__10(void){
_start:
{
lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; 
v___x_1138_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1139_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__9, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__9_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__9);
v___x_1140_ = lean_string_append(v___x_1139_, v___x_1138_);
return v___x_1140_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__13(void){
_start:
{
uint8_t v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; 
v___x_1144_ = 1;
v___x_1145_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__12));
v___x_1146_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1145_, v___x_1144_);
return v___x_1146_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__14(void){
_start:
{
lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; 
v___x_1147_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__13, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__13_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__13);
v___x_1148_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4);
v___x_1149_ = lean_string_append(v___x_1148_, v___x_1147_);
return v___x_1149_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__15(void){
_start:
{
lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; 
v___x_1150_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1151_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__14, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__14_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__14);
v___x_1152_ = lean_string_append(v___x_1151_, v___x_1150_);
return v___x_1152_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__18(void){
_start:
{
uint8_t v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; 
v___x_1156_ = 1;
v___x_1157_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__17));
v___x_1158_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1157_, v___x_1156_);
return v___x_1158_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__19(void){
_start:
{
lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; 
v___x_1159_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__18, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__18_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__18);
v___x_1160_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4);
v___x_1161_ = lean_string_append(v___x_1160_, v___x_1159_);
return v___x_1161_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__20(void){
_start:
{
lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; 
v___x_1162_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1163_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__19, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__19_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__19);
v___x_1164_ = lean_string_append(v___x_1163_, v___x_1162_);
return v___x_1164_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__21(void){
_start:
{
lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; 
v___x_1165_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__16, &l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__16_once, _init_l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__16);
v___x_1166_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4);
v___x_1167_ = lean_string_append(v___x_1166_, v___x_1165_);
return v___x_1167_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__22(void){
_start:
{
lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; 
v___x_1168_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1169_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__21, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__21_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__21);
v___x_1170_ = lean_string_append(v___x_1169_, v___x_1168_);
return v___x_1170_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__23(void){
_start:
{
lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; 
v___x_1171_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26);
v___x_1172_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__4);
v___x_1173_ = lean_string_append(v___x_1172_, v___x_1171_);
return v___x_1173_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__24(void){
_start:
{
lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; 
v___x_1174_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1175_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__23, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__23_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__23);
v___x_1176_ = lean_string_append(v___x_1175_, v___x_1174_);
return v___x_1176_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Firefox_instFromJsonSamplesTable_fromJson(lean_object* v_json_1177_){
_start:
{
lean_object* v___x_1178_; lean_object* v___y_1179_; uint8_t v___y_1180_; 
v___x_1178_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(v_json_1177_, v___x_1178_);
v___y_1179_ = _res.v0;
v___y_1180_ = _res.v1;
}
if (v___y_1180_ == 0)
{
lean_object* v___x_1181_; lean_object* v___x_1182_; uint8_t v_tag_1183_; 
v___x_1181_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__8, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__8_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__8);
v___x_1182_ = lean_string_append(v___x_1181_, v___y_1179_);
lean_dec(v___y_1179_);
v_tag_1183_ = 0;
struct lean_results_1 _res = {v___x_1182_, v_tag_1183_};
return _res;
}
else
{
lean_object* v___x_1184_; lean_object* v___y_1185_; uint8_t v___y_1186_; 
v___x_1184_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0(v_json_1177_, v___x_1184_);
v___y_1185_ = _res.v0;
v___y_1186_ = _res.v1;
}
if (v___y_1186_ == 0)
{
lean_object* v___x_1187_; lean_object* v___x_1188_; uint8_t v_tag_1189_; 
lean_dec(v___y_1179_);
v___x_1187_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__10, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__10_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__10);
v___x_1188_ = lean_string_append(v___x_1187_, v___y_1185_);
lean_dec(v___y_1185_);
v_tag_1189_ = 0;
struct lean_results_1 _res = {v___x_1188_, v_tag_1189_};
return _res;
}
else
{
lean_object* v___x_1190_; lean_object* v___y_1191_; uint8_t v___y_1192_; 
v___x_1190_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__11));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__0(v_json_1177_, v___x_1190_);
v___y_1191_ = _res.v0;
v___y_1192_ = _res.v1;
}
if (v___y_1192_ == 0)
{
lean_object* v___x_1193_; lean_object* v___x_1194_; uint8_t v_tag_1195_; 
lean_dec(v___y_1185_);
lean_dec(v___y_1179_);
v___x_1193_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__15, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__15_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__15);
v___x_1194_ = lean_string_append(v___x_1193_, v___y_1191_);
lean_dec(v___y_1191_);
v_tag_1195_ = 0;
struct lean_results_1 _res = {v___x_1194_, v_tag_1195_};
return _res;
}
else
{
lean_object* v___x_1196_; lean_object* v___y_1197_; uint8_t v___y_1198_; 
v___x_1196_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__16));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(v_json_1177_, v___x_1196_);
v___y_1197_ = _res.v0;
v___y_1198_ = _res.v1;
}
if (v___y_1198_ == 0)
{
lean_object* v___x_1199_; lean_object* v___x_1200_; uint8_t v_tag_1201_; 
lean_dec(v___y_1191_);
lean_dec(v___y_1185_);
lean_dec(v___y_1179_);
v___x_1199_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__20, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__20_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__20);
v___x_1200_ = lean_string_append(v___x_1199_, v___y_1197_);
lean_dec(v___y_1197_);
v_tag_1201_ = 0;
struct lean_results_1 _res = {v___x_1200_, v_tag_1201_};
return _res;
}
else
{
lean_object* v___x_1202_; lean_object* v___y_1203_; uint8_t v___y_1204_; 
v___x_1202_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__14));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonSamplesTable_fromJson_spec__1(v_json_1177_, v___x_1202_);
v___y_1203_ = _res.v0;
v___y_1204_ = _res.v1;
}
if (v___y_1204_ == 0)
{
lean_object* v___x_1205_; lean_object* v___x_1206_; uint8_t v_tag_1207_; 
lean_dec(v___y_1197_);
lean_dec(v___y_1191_);
lean_dec(v___y_1185_);
lean_dec(v___y_1179_);
v___x_1205_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__22, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__22_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__22);
v___x_1206_ = lean_string_append(v___x_1205_, v___y_1203_);
lean_dec(v___y_1203_);
v_tag_1207_ = 0;
struct lean_results_1 _res = {v___x_1206_, v_tag_1207_};
return _res;
}
else
{
lean_object* v___x_1208_; lean_object* v___y_1209_; uint8_t v___y_1210_; 
v___x_1208_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(v_json_1177_, v___x_1208_);
v___y_1209_ = _res.v0;
v___y_1210_ = _res.v1;
}
if (v___y_1210_ == 0)
{
lean_object* v___x_1211_; lean_object* v___x_1212_; uint8_t v_tag_1213_; 
lean_dec(v___y_1203_);
lean_dec(v___y_1197_);
lean_dec(v___y_1191_);
lean_dec(v___y_1185_);
lean_dec(v___y_1179_);
v___x_1211_ = lean_obj_once(&l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__24, &l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__24_once, _init_l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__24);
v___x_1212_ = lean_string_append(v___x_1211_, v___y_1209_);
lean_dec(v___y_1209_);
v_tag_1213_ = 0;
struct lean_results_1 _res = {v___x_1212_, v_tag_1213_};
return _res;
}
else
{
lean_object* v___x_1214_; uint8_t v_tag_1215_; 
v___x_1214_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1214_, 0, v___y_1179_);
lean_ctor_set(v___x_1214_, 1, v___y_1185_);
lean_ctor_set(v___x_1214_, 2, v___y_1191_);
lean_ctor_set(v___x_1214_, 3, v___y_1197_);
lean_ctor_set(v___x_1214_, 4, v___y_1203_);
lean_ctor_set(v___x_1214_, 5, v___y_1209_);
v_tag_1215_ = 1;
struct lean_results_1 _res = {v___x_1214_, v_tag_1215_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonSamplesTable_fromJson___boxed(lean_object* v_json_1216_){
_start:
{
lean_object* v_res_1217_; 
{
struct lean_results_1 _res = l_Lean_Firefox_instFromJsonSamplesTable_fromJson(v_json_1216_);
v_res_1217_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1217_, 0, _res.v0);
}
lean_dec(v_json_1216_);
return v_res_1217_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__1_spec__2(size_t v_sz_1220_, size_t v_i_1221_, lean_object* v_bs_1222_){
_start:
{
uint8_t v___x_1223_; 
v___x_1223_ = lean_usize_dec_lt(v_i_1221_, v_sz_1220_);
if (v___x_1223_ == 0)
{
return v_bs_1222_;
}
else
{
lean_object* v_v_1224_; lean_object* v___x_1225_; lean_object* v_bs_x27_1226_; double v___x_1227_; lean_object* v___x_1228_; size_t v___x_1229_; size_t v___x_1230_; lean_object* v___x_1231_; 
v_v_1224_ = lean_array_uget(v_bs_1222_, v_i_1221_);
v___x_1225_ = lean_unsigned_to_nat(0u);
v_bs_x27_1226_ = lean_array_uset(v_bs_1222_, v_i_1221_, v___x_1225_);
v___x_1227_ = lean_unbox_float(v_v_1224_);
lean_dec(v_v_1224_);
v___x_1228_ = l_Lean_Float_toJson(v___x_1227_);
v___x_1229_ = ((size_t)1ULL);
v___x_1230_ = lean_usize_add(v_i_1221_, v___x_1229_);
v___x_1231_ = lean_array_uset(v_bs_x27_1226_, v_i_1221_, v___x_1228_);
v_i_1221_ = v___x_1230_;
v_bs_1222_ = v___x_1231_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__1_spec__2___boxed(lean_object* v_sz_1233_, lean_object* v_i_1234_, lean_object* v_bs_1235_){
_start:
{
size_t v_sz_boxed_1236_; size_t v_i_boxed_1237_; lean_object* v_res_1238_; 
v_sz_boxed_1236_ = lean_unbox_usize(v_sz_1233_);
lean_dec(v_sz_1233_);
v_i_boxed_1237_ = lean_unbox_usize(v_i_1234_);
lean_dec(v_i_1234_);
v_res_1238_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__1_spec__2(v_sz_boxed_1236_, v_i_boxed_1237_, v_bs_1235_);
return v_res_1238_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__1(lean_object* v_a_1239_){
_start:
{
size_t v_sz_1240_; size_t v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; 
v_sz_1240_ = lean_array_size(v_a_1239_);
v___x_1241_ = ((size_t)0ULL);
v___x_1242_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__1_spec__2(v_sz_1240_, v___x_1241_, v_a_1239_);
v___x_1243_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1243_, 0, v___x_1242_);
return v___x_1243_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__0_spec__0(size_t v_sz_1244_, size_t v_i_1245_, lean_object* v_bs_1246_){
_start:
{
uint8_t v___x_1247_; 
v___x_1247_ = lean_usize_dec_lt(v_i_1245_, v_sz_1244_);
if (v___x_1247_ == 0)
{
return v_bs_1246_;
}
else
{
lean_object* v_v_1248_; lean_object* v___x_1249_; lean_object* v_bs_x27_1250_; double v___x_1251_; lean_object* v___x_1252_; size_t v___x_1253_; size_t v___x_1254_; lean_object* v___x_1255_; 
v_v_1248_ = lean_array_uget(v_bs_1246_, v_i_1245_);
v___x_1249_ = lean_unsigned_to_nat(0u);
v_bs_x27_1250_ = lean_array_uset(v_bs_1246_, v_i_1245_, v___x_1249_);
v___x_1251_ = lean_unbox_float(v_v_1248_);
lean_dec(v_v_1248_);
v___x_1252_ = l_Lean_Float_toJson(v___x_1251_);
v___x_1253_ = ((size_t)1ULL);
v___x_1254_ = lean_usize_add(v_i_1245_, v___x_1253_);
v___x_1255_ = lean_array_uset(v_bs_x27_1250_, v_i_1245_, v___x_1252_);
v_i_1245_ = v___x_1254_;
v_bs_1246_ = v___x_1255_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__0_spec__0___boxed(lean_object* v_sz_1257_, lean_object* v_i_1258_, lean_object* v_bs_1259_){
_start:
{
size_t v_sz_boxed_1260_; size_t v_i_boxed_1261_; lean_object* v_res_1262_; 
v_sz_boxed_1260_ = lean_unbox_usize(v_sz_1257_);
lean_dec(v_sz_1257_);
v_i_boxed_1261_ = lean_unbox_usize(v_i_1258_);
lean_dec(v_i_1258_);
v_res_1262_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__0_spec__0(v_sz_boxed_1260_, v_i_boxed_1261_, v_bs_1259_);
return v_res_1262_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__0(lean_object* v_a_1263_){
_start:
{
size_t v_sz_1264_; size_t v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; 
v_sz_1264_ = lean_array_size(v_a_1263_);
v___x_1265_ = ((size_t)0ULL);
v___x_1266_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__0_spec__0(v_sz_1264_, v___x_1265_, v_a_1263_);
v___x_1267_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1267_, 0, v___x_1266_);
return v___x_1267_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonSamplesTable_toJson(lean_object* v_x_1268_){
_start:
{
lean_object* v_stack_1269_; lean_object* v_time_1270_; lean_object* v_weight_1271_; lean_object* v_weightType_1272_; lean_object* v_threadCPUDelta_1273_; lean_object* v_length_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; 
v_stack_1269_ = lean_ctor_get(v_x_1268_, 0);
lean_inc_ref(v_stack_1269_);
v_time_1270_ = lean_ctor_get(v_x_1268_, 1);
lean_inc_ref(v_time_1270_);
v_weight_1271_ = lean_ctor_get(v_x_1268_, 2);
lean_inc_ref(v_weight_1271_);
v_weightType_1272_ = lean_ctor_get(v_x_1268_, 3);
lean_inc_ref(v_weightType_1272_);
v_threadCPUDelta_1273_ = lean_ctor_get(v_x_1268_, 4);
lean_inc_ref(v_threadCPUDelta_1273_);
v_length_1274_ = lean_ctor_get(v_x_1268_, 5);
lean_inc(v_length_1274_);
lean_dec_ref(v_x_1268_);
v___x_1275_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__0));
v___x_1276_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(v_stack_1269_);
v___x_1277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1277_, 0, v___x_1275_);
lean_ctor_set(v___x_1277_, 1, v___x_1276_);
v___x_1278_ = lean_box(0);
v___x_1279_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1279_, 0, v___x_1277_);
lean_ctor_set(v___x_1279_, 1, v___x_1278_);
v___x_1280_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__0));
v___x_1281_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__0(v_time_1270_);
v___x_1282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1282_, 0, v___x_1280_);
lean_ctor_set(v___x_1282_, 1, v___x_1281_);
v___x_1283_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1283_, 0, v___x_1282_);
lean_ctor_set(v___x_1283_, 1, v___x_1278_);
v___x_1284_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__11));
v___x_1285_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__0(v_weight_1271_);
v___x_1286_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1286_, 0, v___x_1284_);
lean_ctor_set(v___x_1286_, 1, v___x_1285_);
v___x_1287_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1287_, 0, v___x_1286_);
lean_ctor_set(v___x_1287_, 1, v___x_1278_);
v___x_1288_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSamplesTable_fromJson___closed__16));
v___x_1289_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1289_, 0, v_weightType_1272_);
v___x_1290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1290_, 0, v___x_1288_);
lean_ctor_set(v___x_1290_, 1, v___x_1289_);
v___x_1291_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1291_, 0, v___x_1290_);
lean_ctor_set(v___x_1291_, 1, v___x_1278_);
v___x_1292_ = ((lean_object*)(l_Lean_Firefox_instFromJsonSampleUnits_fromJson___closed__14));
v___x_1293_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonSamplesTable_toJson_spec__1(v_threadCPUDelta_1273_);
v___x_1294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1294_, 0, v___x_1292_);
lean_ctor_set(v___x_1294_, 1, v___x_1293_);
v___x_1295_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1295_, 0, v___x_1294_);
lean_ctor_set(v___x_1295_, 1, v___x_1278_);
v___x_1296_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_1297_ = l_Lean_JsonNumber_fromNat(v_length_1274_);
v___x_1298_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1298_, 0, v___x_1297_);
v___x_1299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1299_, 0, v___x_1296_);
lean_ctor_set(v___x_1299_, 1, v___x_1298_);
v___x_1300_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1300_, 0, v___x_1299_);
lean_ctor_set(v___x_1300_, 1, v___x_1278_);
v___x_1301_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1301_, 0, v___x_1300_);
lean_ctor_set(v___x_1301_, 1, v___x_1278_);
v___x_1302_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1302_, 0, v___x_1295_);
lean_ctor_set(v___x_1302_, 1, v___x_1301_);
v___x_1303_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1303_, 0, v___x_1291_);
lean_ctor_set(v___x_1303_, 1, v___x_1302_);
v___x_1304_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1304_, 0, v___x_1287_);
lean_ctor_set(v___x_1304_, 1, v___x_1303_);
v___x_1305_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1305_, 0, v___x_1283_);
lean_ctor_set(v___x_1305_, 1, v___x_1304_);
v___x_1306_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1306_, 0, v___x_1279_);
lean_ctor_set(v___x_1306_, 1, v___x_1305_);
v___x_1307_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_1308_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_1306_, v___x_1307_);
v___x_1309_ = l_Lean_Json_mkObj(v___x_1308_);
lean_dec(v___x_1308_);
return v___x_1309_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0_spec__0_spec__1(size_t v_sz_1312_, size_t v_i_1313_, lean_object* v_bs_1314_){
_start:
{
uint8_t v___x_1315_; 
v___x_1315_ = lean_usize_dec_lt(v_i_1313_, v_sz_1312_);
if (v___x_1315_ == 0)
{
uint8_t v_tag_1316_; 
v_tag_1316_ = 1;
struct lean_results_1 _res = {v_bs_1314_, v_tag_1316_};
return _res;
}
else
{
lean_object* v_v_1317_; lean_object* v___y_1318_; uint8_t v___y_1319_; 
v_v_1317_ = lean_array_uget_borrowed(v_bs_1314_, v_i_1313_);
{
struct lean_results_1 _res = l_Lean_Json_getInt_x3f(v_v_1317_);
v___y_1318_ = _res.v0;
v___y_1319_ = _res.v1;
}
if (v___y_1319_ == 0)
{
uint8_t v_tag_1320_; 
lean_dec_ref(v_bs_1314_);
v_tag_1320_ = 0;
struct lean_results_1 _res = {v___y_1318_, v_tag_1320_};
return _res;
}
else
{
lean_object* v___x_1321_; lean_object* v_bs_x27_1322_; size_t v___x_1323_; size_t v___x_1324_; lean_object* v___x_1325_; 
v___x_1321_ = lean_unsigned_to_nat(0u);
v_bs_x27_1322_ = lean_array_uset(v_bs_1314_, v_i_1313_, v___x_1321_);
v___x_1323_ = ((size_t)1ULL);
v___x_1324_ = lean_usize_add(v_i_1313_, v___x_1323_);
v___x_1325_ = lean_array_uset(v_bs_x27_1322_, v_i_1313_, v___y_1318_);
v_i_1313_ = v___x_1324_;
v_bs_1314_ = v___x_1325_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0_spec__0_spec__1___boxed(lean_object* v_sz_1328_, lean_object* v_i_1329_, lean_object* v_bs_1330_){
_start:
{
size_t v_sz_boxed_1331_; size_t v_i_boxed_1332_; lean_object* v_res_1333_; 
v_sz_boxed_1331_ = lean_unbox_usize(v_sz_1328_);
lean_dec(v_sz_1328_);
v_i_boxed_1332_ = lean_unbox_usize(v_i_1329_);
lean_dec(v_i_1329_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0_spec__0_spec__1(v_sz_boxed_1331_, v_i_boxed_1332_, v_bs_1330_);
v_res_1333_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1333_, 0, _res.v0);
}
return v_res_1333_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0_spec__0(lean_object* v_x_1334_){
_start:
{
if (lean_obj_tag(v_x_1334_) == 4)
{
lean_object* v_elems_1335_; size_t v_sz_1336_; size_t v___x_1337_; 
v_elems_1335_ = lean_ctor_get(v_x_1334_, 0);
lean_inc_ref(v_elems_1335_);
lean_dec_ref_known(v_x_1334_, 1);
v_sz_1336_ = lean_array_size(v_elems_1335_);
v___x_1337_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0_spec__0_spec__1(v_sz_1336_, v___x_1337_, v_elems_1335_);
}
else
{
lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; uint8_t v_tag_1346_; 
v___x_1340_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_1341_ = lean_unsigned_to_nat(80u);
v___x_1342_ = l_Lean_Json_pretty(v_x_1334_, v___x_1341_);
v___x_1343_ = lean_string_append(v___x_1340_, v___x_1342_);
lean_dec_ref(v___x_1342_);
v___x_1344_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_1345_ = lean_string_append(v___x_1343_, v___x_1344_);
v_tag_1346_ = 0;
struct lean_results_1 _res = {v___x_1345_, v_tag_1346_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0_spec__0___boxed(lean_object* v_x_1347_){
_start:
{
lean_object* v_res_1348_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0_spec__0(v_x_1347_);
v_res_1348_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1348_, 0, _res.v0);
}
return v_res_1348_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0(lean_object* v_j_1349_, lean_object* v_k_1350_){
_start:
{
lean_object* v___x_1351_; 
v___x_1351_ = l_Lean_Json_getObjValD(v_j_1349_, v_k_1350_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0_spec__0(v___x_1351_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0___boxed(lean_object* v_j_1354_, lean_object* v_k_1355_){
_start:
{
lean_object* v_res_1356_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0(v_j_1354_, v_k_1355_);
v_res_1356_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1356_, 0, _res.v0);
}
lean_dec_ref(v_k_1355_);
lean_dec(v_j_1354_);
return v_res_1356_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__2(void){
_start:
{
uint8_t v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; 
v___x_1362_ = 1;
v___x_1363_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__1));
v___x_1364_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1363_, v___x_1362_);
return v___x_1364_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3(void){
_start:
{
lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; 
v___x_1365_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_1366_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__2, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__2_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__2);
v___x_1367_ = lean_string_append(v___x_1366_, v___x_1365_);
return v___x_1367_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__4(void){
_start:
{
lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; 
v___x_1368_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9);
v___x_1369_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3);
v___x_1370_ = lean_string_append(v___x_1369_, v___x_1368_);
return v___x_1370_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__5(void){
_start:
{
lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; 
v___x_1371_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1372_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__4);
v___x_1373_ = lean_string_append(v___x_1372_, v___x_1371_);
return v___x_1373_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__8(void){
_start:
{
uint8_t v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; 
v___x_1377_ = 1;
v___x_1378_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__7));
v___x_1379_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1378_, v___x_1377_);
return v___x_1379_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__9(void){
_start:
{
lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; 
v___x_1380_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__8, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__8_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__8);
v___x_1381_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3);
v___x_1382_ = lean_string_append(v___x_1381_, v___x_1380_);
return v___x_1382_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__10(void){
_start:
{
lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; 
v___x_1383_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1384_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__9, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__9_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__9);
v___x_1385_ = lean_string_append(v___x_1384_, v___x_1383_);
return v___x_1385_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__13(void){
_start:
{
uint8_t v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; 
v___x_1389_ = 1;
v___x_1390_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__12));
v___x_1391_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1390_, v___x_1389_);
return v___x_1391_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__14(void){
_start:
{
lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; 
v___x_1392_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__13, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__13_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__13);
v___x_1393_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3);
v___x_1394_ = lean_string_append(v___x_1393_, v___x_1392_);
return v___x_1394_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__15(void){
_start:
{
lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; 
v___x_1395_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1396_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__14, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__14_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__14);
v___x_1397_ = lean_string_append(v___x_1396_, v___x_1395_);
return v___x_1397_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__18(void){
_start:
{
uint8_t v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; 
v___x_1401_ = 1;
v___x_1402_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__17));
v___x_1403_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1402_, v___x_1401_);
return v___x_1403_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__19(void){
_start:
{
lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; 
v___x_1404_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__18, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__18_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__18);
v___x_1405_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3);
v___x_1406_ = lean_string_append(v___x_1405_, v___x_1404_);
return v___x_1406_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__20(void){
_start:
{
lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; 
v___x_1407_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1408_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__19, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__19_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__19);
v___x_1409_ = lean_string_append(v___x_1408_, v___x_1407_);
return v___x_1409_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__23(void){
_start:
{
uint8_t v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; 
v___x_1413_ = 1;
v___x_1414_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__22));
v___x_1415_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1414_, v___x_1413_);
return v___x_1415_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__24(void){
_start:
{
lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; 
v___x_1416_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__23, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__23_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__23);
v___x_1417_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3);
v___x_1418_ = lean_string_append(v___x_1417_, v___x_1416_);
return v___x_1418_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__25(void){
_start:
{
lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; 
v___x_1419_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1420_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__24, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__24_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__24);
v___x_1421_ = lean_string_append(v___x_1420_, v___x_1419_);
return v___x_1421_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__28(void){
_start:
{
uint8_t v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; 
v___x_1425_ = 1;
v___x_1426_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__27));
v___x_1427_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1426_, v___x_1425_);
return v___x_1427_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__29(void){
_start:
{
lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; 
v___x_1428_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__28, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__28_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__28);
v___x_1429_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3);
v___x_1430_ = lean_string_append(v___x_1429_, v___x_1428_);
return v___x_1430_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__30(void){
_start:
{
lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; 
v___x_1431_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1432_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__29, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__29_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__29);
v___x_1433_ = lean_string_append(v___x_1432_, v___x_1431_);
return v___x_1433_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__33(void){
_start:
{
uint8_t v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; 
v___x_1437_ = 1;
v___x_1438_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__32));
v___x_1439_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1438_, v___x_1437_);
return v___x_1439_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__34(void){
_start:
{
lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; 
v___x_1440_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__33, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__33_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__33);
v___x_1441_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3);
v___x_1442_ = lean_string_append(v___x_1441_, v___x_1440_);
return v___x_1442_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__35(void){
_start:
{
lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; 
v___x_1443_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1444_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__34, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__34_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__34);
v___x_1445_ = lean_string_append(v___x_1444_, v___x_1443_);
return v___x_1445_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__36(void){
_start:
{
lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; 
v___x_1446_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26);
v___x_1447_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__3);
v___x_1448_ = lean_string_append(v___x_1447_, v___x_1446_);
return v___x_1448_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__37(void){
_start:
{
lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; 
v___x_1449_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1450_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__36, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__36_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__36);
v___x_1451_ = lean_string_append(v___x_1450_, v___x_1449_);
return v___x_1451_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Firefox_instFromJsonFuncTable_fromJson(lean_object* v_json_1452_){
_start:
{
lean_object* v___x_1453_; lean_object* v___y_1454_; uint8_t v___y_1455_; 
v___x_1453_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(v_json_1452_, v___x_1453_);
v___y_1454_ = _res.v0;
v___y_1455_ = _res.v1;
}
if (v___y_1455_ == 0)
{
lean_object* v___x_1456_; lean_object* v___x_1457_; uint8_t v_tag_1458_; 
v___x_1456_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__5, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__5_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__5);
v___x_1457_ = lean_string_append(v___x_1456_, v___y_1454_);
lean_dec(v___y_1454_);
v_tag_1458_ = 0;
struct lean_results_1 _res = {v___x_1457_, v_tag_1458_};
return _res;
}
else
{
lean_object* v___x_1459_; lean_object* v___y_1460_; uint8_t v___y_1461_; 
v___x_1459_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__6));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(v_json_1452_, v___x_1459_);
v___y_1460_ = _res.v0;
v___y_1461_ = _res.v1;
}
if (v___y_1461_ == 0)
{
lean_object* v___x_1462_; lean_object* v___x_1463_; uint8_t v_tag_1464_; 
lean_dec(v___y_1454_);
v___x_1462_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__10, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__10_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__10);
v___x_1463_ = lean_string_append(v___x_1462_, v___y_1460_);
lean_dec(v___y_1460_);
v_tag_1464_ = 0;
struct lean_results_1 _res = {v___x_1463_, v_tag_1464_};
return _res;
}
else
{
lean_object* v___x_1465_; lean_object* v___y_1466_; uint8_t v___y_1467_; 
v___x_1465_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__11));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(v_json_1452_, v___x_1465_);
v___y_1466_ = _res.v0;
v___y_1467_ = _res.v1;
}
if (v___y_1467_ == 0)
{
lean_object* v___x_1468_; lean_object* v___x_1469_; uint8_t v_tag_1470_; 
lean_dec(v___y_1460_);
lean_dec(v___y_1454_);
v___x_1468_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__15, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__15_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__15);
v___x_1469_ = lean_string_append(v___x_1468_, v___y_1466_);
lean_dec(v___y_1466_);
v_tag_1470_ = 0;
struct lean_results_1 _res = {v___x_1469_, v_tag_1470_};
return _res;
}
else
{
lean_object* v___x_1471_; lean_object* v___y_1472_; uint8_t v___y_1473_; 
v___x_1471_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__16));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0(v_json_1452_, v___x_1471_);
v___y_1472_ = _res.v0;
v___y_1473_ = _res.v1;
}
if (v___y_1473_ == 0)
{
lean_object* v___x_1474_; lean_object* v___x_1475_; uint8_t v_tag_1476_; 
lean_dec(v___y_1466_);
lean_dec(v___y_1460_);
lean_dec(v___y_1454_);
v___x_1474_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__20, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__20_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__20);
v___x_1475_ = lean_string_append(v___x_1474_, v___y_1472_);
lean_dec(v___y_1472_);
v_tag_1476_ = 0;
struct lean_results_1 _res = {v___x_1475_, v_tag_1476_};
return _res;
}
else
{
lean_object* v___x_1477_; lean_object* v___y_1478_; uint8_t v___y_1479_; 
v___x_1477_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__21));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(v_json_1452_, v___x_1477_);
v___y_1478_ = _res.v0;
v___y_1479_ = _res.v1;
}
if (v___y_1479_ == 0)
{
lean_object* v___x_1480_; lean_object* v___x_1481_; uint8_t v_tag_1482_; 
lean_dec(v___y_1472_);
lean_dec(v___y_1466_);
lean_dec(v___y_1460_);
lean_dec(v___y_1454_);
v___x_1480_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__25, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__25_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__25);
v___x_1481_ = lean_string_append(v___x_1480_, v___y_1478_);
lean_dec(v___y_1478_);
v_tag_1482_ = 0;
struct lean_results_1 _res = {v___x_1481_, v_tag_1482_};
return _res;
}
else
{
lean_object* v___x_1483_; lean_object* v___y_1484_; uint8_t v___y_1485_; 
v___x_1483_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__26));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(v_json_1452_, v___x_1483_);
v___y_1484_ = _res.v0;
v___y_1485_ = _res.v1;
}
if (v___y_1485_ == 0)
{
lean_object* v___x_1486_; lean_object* v___x_1487_; uint8_t v_tag_1488_; 
lean_dec(v___y_1478_);
lean_dec(v___y_1472_);
lean_dec(v___y_1466_);
lean_dec(v___y_1460_);
lean_dec(v___y_1454_);
v___x_1486_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__30, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__30_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__30);
v___x_1487_ = lean_string_append(v___x_1486_, v___y_1484_);
lean_dec(v___y_1484_);
v_tag_1488_ = 0;
struct lean_results_1 _res = {v___x_1487_, v_tag_1488_};
return _res;
}
else
{
lean_object* v___x_1489_; lean_object* v___y_1490_; uint8_t v___y_1491_; 
v___x_1489_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__31));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(v_json_1452_, v___x_1489_);
v___y_1490_ = _res.v0;
v___y_1491_ = _res.v1;
}
if (v___y_1491_ == 0)
{
lean_object* v___x_1492_; lean_object* v___x_1493_; uint8_t v_tag_1494_; 
lean_dec(v___y_1484_);
lean_dec(v___y_1478_);
lean_dec(v___y_1472_);
lean_dec(v___y_1466_);
lean_dec(v___y_1460_);
lean_dec(v___y_1454_);
v___x_1492_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__35, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__35_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__35);
v___x_1493_ = lean_string_append(v___x_1492_, v___y_1490_);
lean_dec(v___y_1490_);
v_tag_1494_ = 0;
struct lean_results_1 _res = {v___x_1493_, v_tag_1494_};
return _res;
}
else
{
lean_object* v___x_1495_; lean_object* v___y_1496_; uint8_t v___y_1497_; 
v___x_1495_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(v_json_1452_, v___x_1495_);
v___y_1496_ = _res.v0;
v___y_1497_ = _res.v1;
}
if (v___y_1497_ == 0)
{
lean_object* v___x_1498_; lean_object* v___x_1499_; uint8_t v_tag_1500_; 
lean_dec(v___y_1490_);
lean_dec(v___y_1484_);
lean_dec(v___y_1478_);
lean_dec(v___y_1472_);
lean_dec(v___y_1466_);
lean_dec(v___y_1460_);
lean_dec(v___y_1454_);
v___x_1498_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__37, &l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__37_once, _init_l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__37);
v___x_1499_ = lean_string_append(v___x_1498_, v___y_1496_);
lean_dec(v___y_1496_);
v_tag_1500_ = 0;
struct lean_results_1 _res = {v___x_1499_, v_tag_1500_};
return _res;
}
else
{
lean_object* v___x_1501_; uint8_t v_tag_1502_; 
v___x_1501_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_1501_, 0, v___y_1454_);
lean_ctor_set(v___x_1501_, 1, v___y_1460_);
lean_ctor_set(v___x_1501_, 2, v___y_1466_);
lean_ctor_set(v___x_1501_, 3, v___y_1472_);
lean_ctor_set(v___x_1501_, 4, v___y_1478_);
lean_ctor_set(v___x_1501_, 5, v___y_1484_);
lean_ctor_set(v___x_1501_, 6, v___y_1490_);
lean_ctor_set(v___x_1501_, 7, v___y_1496_);
v_tag_1502_ = 1;
struct lean_results_1 _res = {v___x_1501_, v_tag_1502_};
return _res;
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
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonFuncTable_fromJson___boxed(lean_object* v_json_1503_){
_start:
{
lean_object* v_res_1504_; 
{
struct lean_results_1 _res = l_Lean_Firefox_instFromJsonFuncTable_fromJson(v_json_1503_);
v_res_1504_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1504_, 0, _res.v0);
}
lean_dec(v_json_1503_);
return v_res_1504_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFuncTable_toJson_spec__0_spec__0(size_t v_sz_1507_, size_t v_i_1508_, lean_object* v_bs_1509_){
_start:
{
uint8_t v___x_1510_; 
v___x_1510_ = lean_usize_dec_lt(v_i_1508_, v_sz_1507_);
if (v___x_1510_ == 0)
{
return v_bs_1509_;
}
else
{
lean_object* v_v_1511_; lean_object* v___x_1512_; lean_object* v_bs_x27_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; size_t v___x_1516_; size_t v___x_1517_; lean_object* v___x_1518_; 
v_v_1511_ = lean_array_uget(v_bs_1509_, v_i_1508_);
v___x_1512_ = lean_unsigned_to_nat(0u);
v_bs_x27_1513_ = lean_array_uset(v_bs_1509_, v_i_1508_, v___x_1512_);
v___x_1514_ = l_Lean_JsonNumber_fromInt(v_v_1511_);
v___x_1515_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1515_, 0, v___x_1514_);
v___x_1516_ = ((size_t)1ULL);
v___x_1517_ = lean_usize_add(v_i_1508_, v___x_1516_);
v___x_1518_ = lean_array_uset(v_bs_x27_1513_, v_i_1508_, v___x_1515_);
v_i_1508_ = v___x_1517_;
v_bs_1509_ = v___x_1518_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFuncTable_toJson_spec__0_spec__0___boxed(lean_object* v_sz_1520_, lean_object* v_i_1521_, lean_object* v_bs_1522_){
_start:
{
size_t v_sz_boxed_1523_; size_t v_i_boxed_1524_; lean_object* v_res_1525_; 
v_sz_boxed_1523_ = lean_unbox_usize(v_sz_1520_);
lean_dec(v_sz_1520_);
v_i_boxed_1524_ = lean_unbox_usize(v_i_1521_);
lean_dec(v_i_1521_);
v_res_1525_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFuncTable_toJson_spec__0_spec__0(v_sz_boxed_1523_, v_i_boxed_1524_, v_bs_1522_);
return v_res_1525_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonFuncTable_toJson_spec__0(lean_object* v_a_1526_){
_start:
{
size_t v_sz_1527_; size_t v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; 
v_sz_1527_ = lean_array_size(v_a_1526_);
v___x_1528_ = ((size_t)0ULL);
v___x_1529_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFuncTable_toJson_spec__0_spec__0(v_sz_1527_, v___x_1528_, v_a_1526_);
v___x_1530_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1530_, 0, v___x_1529_);
return v___x_1530_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonFuncTable_toJson(lean_object* v_x_1531_){
_start:
{
lean_object* v_name_1532_; lean_object* v_isJS_1533_; lean_object* v_relevantForJS_1534_; lean_object* v_resource_1535_; lean_object* v_fileName_1536_; lean_object* v_lineNumber_1537_; lean_object* v_columnNumber_1538_; lean_object* v_length_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1584_; 
v_name_1532_ = lean_ctor_get(v_x_1531_, 0);
lean_inc_ref(v_name_1532_);
v_isJS_1533_ = lean_ctor_get(v_x_1531_, 1);
lean_inc_ref(v_isJS_1533_);
v_relevantForJS_1534_ = lean_ctor_get(v_x_1531_, 2);
lean_inc_ref(v_relevantForJS_1534_);
v_resource_1535_ = lean_ctor_get(v_x_1531_, 3);
lean_inc_ref(v_resource_1535_);
v_fileName_1536_ = lean_ctor_get(v_x_1531_, 4);
lean_inc_ref(v_fileName_1536_);
v_lineNumber_1537_ = lean_ctor_get(v_x_1531_, 5);
lean_inc_ref(v_lineNumber_1537_);
v_columnNumber_1538_ = lean_ctor_get(v_x_1531_, 6);
lean_inc_ref(v_columnNumber_1538_);
v_length_1539_ = lean_ctor_get(v_x_1531_, 7);
lean_inc(v_length_1539_);
lean_dec_ref(v_x_1531_);
v___x_1540_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0));
v___x_1541_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(v_name_1532_);
v___x_1542_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1542_, 0, v___x_1540_);
lean_ctor_set(v___x_1542_, 1, v___x_1541_);
v___x_1543_ = lean_box(0);
v___x_1544_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1544_, 0, v___x_1542_);
lean_ctor_set(v___x_1544_, 1, v___x_1543_);
v___x_1545_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__6));
v___x_1546_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1(v_isJS_1533_);
v___x_1547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1547_, 0, v___x_1545_);
lean_ctor_set(v___x_1547_, 1, v___x_1546_);
v___x_1548_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1548_, 0, v___x_1547_);
lean_ctor_set(v___x_1548_, 1, v___x_1543_);
v___x_1549_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__11));
v___x_1550_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1(v_relevantForJS_1534_);
v___x_1551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1551_, 0, v___x_1549_);
lean_ctor_set(v___x_1551_, 1, v___x_1550_);
v___x_1552_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1552_, 0, v___x_1551_);
lean_ctor_set(v___x_1552_, 1, v___x_1543_);
v___x_1553_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__16));
v___x_1554_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonFuncTable_toJson_spec__0(v_resource_1535_);
v___x_1555_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1555_, 0, v___x_1553_);
lean_ctor_set(v___x_1555_, 1, v___x_1554_);
v___x_1556_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1556_, 0, v___x_1555_);
lean_ctor_set(v___x_1556_, 1, v___x_1543_);
v___x_1557_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__21));
v___x_1558_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(v_fileName_1536_);
v___x_1559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1559_, 0, v___x_1557_);
lean_ctor_set(v___x_1559_, 1, v___x_1558_);
v___x_1560_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1560_, 0, v___x_1559_);
lean_ctor_set(v___x_1560_, 1, v___x_1543_);
v___x_1561_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__26));
v___x_1562_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(v_lineNumber_1537_);
v___x_1563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1563_, 0, v___x_1561_);
lean_ctor_set(v___x_1563_, 1, v___x_1562_);
v___x_1564_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1564_, 0, v___x_1563_);
lean_ctor_set(v___x_1564_, 1, v___x_1543_);
v___x_1565_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFuncTable_fromJson___closed__31));
v___x_1566_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(v_columnNumber_1538_);
v___x_1567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1567_, 0, v___x_1565_);
lean_ctor_set(v___x_1567_, 1, v___x_1566_);
v___x_1568_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1568_, 0, v___x_1567_);
lean_ctor_set(v___x_1568_, 1, v___x_1543_);
v___x_1569_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_1570_ = l_Lean_JsonNumber_fromNat(v_length_1539_);
v___x_1571_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1571_, 0, v___x_1570_);
v___x_1572_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1572_, 0, v___x_1569_);
lean_ctor_set(v___x_1572_, 1, v___x_1571_);
v___x_1573_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1573_, 0, v___x_1572_);
lean_ctor_set(v___x_1573_, 1, v___x_1543_);
v___x_1574_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1574_, 0, v___x_1573_);
lean_ctor_set(v___x_1574_, 1, v___x_1543_);
v___x_1575_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1575_, 0, v___x_1568_);
lean_ctor_set(v___x_1575_, 1, v___x_1574_);
v___x_1576_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1576_, 0, v___x_1564_);
lean_ctor_set(v___x_1576_, 1, v___x_1575_);
v___x_1577_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1577_, 0, v___x_1560_);
lean_ctor_set(v___x_1577_, 1, v___x_1576_);
v___x_1578_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1578_, 0, v___x_1556_);
lean_ctor_set(v___x_1578_, 1, v___x_1577_);
v___x_1579_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1579_, 0, v___x_1552_);
lean_ctor_set(v___x_1579_, 1, v___x_1578_);
v___x_1580_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1580_, 0, v___x_1548_);
lean_ctor_set(v___x_1580_, 1, v___x_1579_);
v___x_1581_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1581_, 0, v___x_1544_);
lean_ctor_set(v___x_1581_, 1, v___x_1580_);
v___x_1582_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_1583_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_1581_, v___x_1582_);
v___x_1584_ = l_Lean_Json_mkObj(v___x_1583_);
lean_dec(v___x_1583_);
return v___x_1584_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__1(lean_object* v_x_1589_){
_start:
{
if (lean_obj_tag(v_x_1589_) == 0)
{
lean_object* v___x_1590_; 
v___x_1590_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__1___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1590_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1590_);
lean_dec_ref(v___x_1590_);
return _res;
}
else
{
lean_object* v___x_1591_; uint8_t v_tag_1592_; 
v___x_1591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1591_, 0, v_x_1589_);
v_tag_1592_ = 1;
struct lean_results_1 _res = {v___x_1591_, v_tag_1592_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__1___boxed(lean_object* v_x_1593_){
_start:
{
lean_object* v_res_1594_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__1(v_x_1593_);
v_res_1594_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1594_, 0, _res.v0);
}
return v_res_1594_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__2(size_t v_sz_1595_, size_t v_i_1596_, lean_object* v_bs_1597_){
_start:
{
uint8_t v___x_1598_; 
v___x_1598_ = lean_usize_dec_lt(v_i_1596_, v_sz_1595_);
if (v___x_1598_ == 0)
{
uint8_t v_tag_1599_; 
v_tag_1599_ = 1;
struct lean_results_1 _res = {v_bs_1597_, v_tag_1599_};
return _res;
}
else
{
lean_object* v_v_1600_; lean_object* v___y_1601_; uint8_t v___y_1602_; 
v_v_1600_ = lean_array_uget_borrowed(v_bs_1597_, v_i_1596_);
lean_inc(v_v_1600_);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__1(v_v_1600_);
v___y_1601_ = _res.v0;
v___y_1602_ = _res.v1;
}
if (v___y_1602_ == 0)
{
uint8_t v_tag_1603_; 
lean_dec_ref(v_bs_1597_);
v_tag_1603_ = 0;
struct lean_results_1 _res = {v___y_1601_, v_tag_1603_};
return _res;
}
else
{
lean_object* v___x_1604_; lean_object* v_bs_x27_1605_; size_t v___x_1606_; size_t v___x_1607_; lean_object* v___x_1608_; 
v___x_1604_ = lean_unsigned_to_nat(0u);
v_bs_x27_1605_ = lean_array_uset(v_bs_1597_, v_i_1596_, v___x_1604_);
v___x_1606_ = ((size_t)1ULL);
v___x_1607_ = lean_usize_add(v_i_1596_, v___x_1606_);
v___x_1608_ = lean_array_uset(v_bs_x27_1605_, v_i_1596_, v___y_1601_);
v_i_1596_ = v___x_1607_;
v_bs_1597_ = v___x_1608_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__2___boxed(lean_object* v_sz_1611_, lean_object* v_i_1612_, lean_object* v_bs_1613_){
_start:
{
size_t v_sz_boxed_1614_; size_t v_i_boxed_1615_; lean_object* v_res_1616_; 
v_sz_boxed_1614_ = lean_unbox_usize(v_sz_1611_);
lean_dec(v_sz_1611_);
v_i_boxed_1615_ = lean_unbox_usize(v_i_1612_);
lean_dec(v_i_1612_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__2(v_sz_boxed_1614_, v_i_boxed_1615_, v_bs_1613_);
v_res_1616_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1616_, 0, _res.v0);
}
return v_res_1616_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0(lean_object* v_x_1617_){
_start:
{
if (lean_obj_tag(v_x_1617_) == 4)
{
lean_object* v_elems_1618_; size_t v_sz_1619_; size_t v___x_1620_; 
v_elems_1618_ = lean_ctor_get(v_x_1617_, 0);
lean_inc_ref(v_elems_1618_);
lean_dec_ref_known(v_x_1617_, 1);
v_sz_1619_ = lean_array_size(v_elems_1618_);
v___x_1620_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0_spec__2(v_sz_1619_, v___x_1620_, v_elems_1618_);
}
else
{
lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; uint8_t v_tag_1629_; 
v___x_1623_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_1624_ = lean_unsigned_to_nat(80u);
v___x_1625_ = l_Lean_Json_pretty(v_x_1617_, v___x_1624_);
v___x_1626_ = lean_string_append(v___x_1623_, v___x_1625_);
lean_dec_ref(v___x_1625_);
v___x_1627_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_1628_ = lean_string_append(v___x_1626_, v___x_1627_);
v_tag_1629_ = 0;
struct lean_results_1 _res = {v___x_1628_, v_tag_1629_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0___boxed(lean_object* v_x_1630_){
_start:
{
lean_object* v_res_1631_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0(v_x_1630_);
v_res_1631_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1631_, 0, _res.v0);
}
return v_res_1631_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0(lean_object* v_j_1632_, lean_object* v_k_1633_){
_start:
{
lean_object* v___x_1634_; 
v___x_1634_ = l_Lean_Json_getObjValD(v_j_1632_, v_k_1633_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0_spec__0(v___x_1634_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0___boxed(lean_object* v_j_1637_, lean_object* v_k_1638_){
_start:
{
lean_object* v_res_1639_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0(v_j_1637_, v_k_1638_);
v_res_1639_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1639_, 0, _res.v0);
}
lean_dec_ref(v_k_1638_);
lean_dec(v_j_1637_);
return v_res_1639_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__3(void){
_start:
{
uint8_t v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; 
v___x_1646_ = 1;
v___x_1647_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__2));
v___x_1648_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1647_, v___x_1646_);
return v___x_1648_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4(void){
_start:
{
lean_object* v___x_1649_; lean_object* v___x_1650_; lean_object* v___x_1651_; 
v___x_1649_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_1650_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__3);
v___x_1651_ = lean_string_append(v___x_1650_, v___x_1649_);
return v___x_1651_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__6(void){
_start:
{
uint8_t v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; 
v___x_1654_ = 1;
v___x_1655_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__5));
v___x_1656_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1655_, v___x_1654_);
return v___x_1656_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__7(void){
_start:
{
lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; 
v___x_1657_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__6, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__6);
v___x_1658_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_1659_ = lean_string_append(v___x_1658_, v___x_1657_);
return v___x_1659_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__8(void){
_start:
{
lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; 
v___x_1660_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1661_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__7, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__7);
v___x_1662_ = lean_string_append(v___x_1661_, v___x_1660_);
return v___x_1662_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__11(void){
_start:
{
uint8_t v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; 
v___x_1666_ = 1;
v___x_1667_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__10));
v___x_1668_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1667_, v___x_1666_);
return v___x_1668_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__12(void){
_start:
{
lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; 
v___x_1669_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__11, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__11_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__11);
v___x_1670_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_1671_ = lean_string_append(v___x_1670_, v___x_1669_);
return v___x_1671_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__13(void){
_start:
{
lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; 
v___x_1672_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1673_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__12, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__12_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__12);
v___x_1674_ = lean_string_append(v___x_1673_, v___x_1672_);
return v___x_1674_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__14(void){
_start:
{
lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; 
v___x_1675_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__11, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__11_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__11);
v___x_1676_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_1677_ = lean_string_append(v___x_1676_, v___x_1675_);
return v___x_1677_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__15(void){
_start:
{
lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; 
v___x_1678_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1679_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__14, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__14_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__14);
v___x_1680_ = lean_string_append(v___x_1679_, v___x_1678_);
return v___x_1680_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__16(void){
_start:
{
lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; 
v___x_1681_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__16, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__16_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__16);
v___x_1682_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_1683_ = lean_string_append(v___x_1682_, v___x_1681_);
return v___x_1683_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__17(void){
_start:
{
lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; 
v___x_1684_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1685_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__16, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__16_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__16);
v___x_1686_ = lean_string_append(v___x_1685_, v___x_1684_);
return v___x_1686_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__20(void){
_start:
{
uint8_t v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; 
v___x_1690_ = 1;
v___x_1691_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__19));
v___x_1692_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1691_, v___x_1690_);
return v___x_1692_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__21(void){
_start:
{
lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; 
v___x_1693_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__20, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__20_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__20);
v___x_1694_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_1695_ = lean_string_append(v___x_1694_, v___x_1693_);
return v___x_1695_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__22(void){
_start:
{
lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; 
v___x_1696_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1697_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__21, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__21_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__21);
v___x_1698_ = lean_string_append(v___x_1697_, v___x_1696_);
return v___x_1698_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__25(void){
_start:
{
uint8_t v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; 
v___x_1702_ = 1;
v___x_1703_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__24));
v___x_1704_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1703_, v___x_1702_);
return v___x_1704_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__26(void){
_start:
{
lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; 
v___x_1705_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__25, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__25_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__25);
v___x_1706_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_1707_ = lean_string_append(v___x_1706_, v___x_1705_);
return v___x_1707_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__27(void){
_start:
{
lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; 
v___x_1708_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1709_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__26, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__26_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__26);
v___x_1710_ = lean_string_append(v___x_1709_, v___x_1708_);
return v___x_1710_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__30(void){
_start:
{
uint8_t v___x_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; 
v___x_1714_ = 1;
v___x_1715_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__29));
v___x_1716_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1715_, v___x_1714_);
return v___x_1716_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__31(void){
_start:
{
lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; 
v___x_1717_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__30, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__30_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__30);
v___x_1718_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_1719_ = lean_string_append(v___x_1718_, v___x_1717_);
return v___x_1719_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__32(void){
_start:
{
lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; 
v___x_1720_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1721_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__31, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__31_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__31);
v___x_1722_ = lean_string_append(v___x_1721_, v___x_1720_);
return v___x_1722_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__35(void){
_start:
{
uint8_t v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; 
v___x_1726_ = 1;
v___x_1727_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__34));
v___x_1728_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1727_, v___x_1726_);
return v___x_1728_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__36(void){
_start:
{
lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; 
v___x_1729_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__35, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__35_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__35);
v___x_1730_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_1731_ = lean_string_append(v___x_1730_, v___x_1729_);
return v___x_1731_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__37(void){
_start:
{
lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; 
v___x_1732_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1733_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__36, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__36_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__36);
v___x_1734_ = lean_string_append(v___x_1733_, v___x_1732_);
return v___x_1734_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__40(void){
_start:
{
uint8_t v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; 
v___x_1738_ = 1;
v___x_1739_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__39));
v___x_1740_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1739_, v___x_1738_);
return v___x_1740_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__41(void){
_start:
{
lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; 
v___x_1741_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__40, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__40_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__40);
v___x_1742_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_1743_ = lean_string_append(v___x_1742_, v___x_1741_);
return v___x_1743_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__42(void){
_start:
{
lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; 
v___x_1744_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1745_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__41, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__41_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__41);
v___x_1746_ = lean_string_append(v___x_1745_, v___x_1744_);
return v___x_1746_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__45(void){
_start:
{
uint8_t v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; 
v___x_1750_ = 1;
v___x_1751_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__44));
v___x_1752_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1751_, v___x_1750_);
return v___x_1752_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__46(void){
_start:
{
lean_object* v___x_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; 
v___x_1753_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__45, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__45_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__45);
v___x_1754_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_1755_ = lean_string_append(v___x_1754_, v___x_1753_);
return v___x_1755_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__47(void){
_start:
{
lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; 
v___x_1756_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1757_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__46, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__46_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__46);
v___x_1758_ = lean_string_append(v___x_1757_, v___x_1756_);
return v___x_1758_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__48(void){
_start:
{
lean_object* v___x_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; 
v___x_1759_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26);
v___x_1760_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__4);
v___x_1761_ = lean_string_append(v___x_1760_, v___x_1759_);
return v___x_1761_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__49(void){
_start:
{
lean_object* v___x_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; 
v___x_1762_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_1763_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__48, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__48_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__48);
v___x_1764_ = lean_string_append(v___x_1763_, v___x_1762_);
return v___x_1764_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Firefox_instFromJsonFrameTable_fromJson(lean_object* v_json_1765_){
_start:
{
lean_object* v___x_1766_; lean_object* v___y_1767_; uint8_t v___y_1768_; 
v___x_1766_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFuncTable_fromJson_spec__0(v_json_1765_, v___x_1766_);
v___y_1767_ = _res.v0;
v___y_1768_ = _res.v1;
}
if (v___y_1768_ == 0)
{
lean_object* v___x_1769_; lean_object* v___x_1770_; uint8_t v_tag_1771_; 
v___x_1769_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__8, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__8_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__8);
v___x_1770_ = lean_string_append(v___x_1769_, v___y_1767_);
lean_dec(v___y_1767_);
v_tag_1771_ = 0;
struct lean_results_1 _res = {v___x_1770_, v_tag_1771_};
return _res;
}
else
{
lean_object* v___x_1772_; lean_object* v___y_1773_; uint8_t v___y_1774_; 
v___x_1772_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__9));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(v_json_1765_, v___x_1772_);
v___y_1773_ = _res.v0;
v___y_1774_ = _res.v1;
}
if (v___y_1774_ == 0)
{
lean_object* v___x_1775_; lean_object* v___x_1776_; uint8_t v_tag_1777_; 
lean_dec(v___y_1767_);
v___x_1775_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__13, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__13_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__13);
v___x_1776_ = lean_string_append(v___x_1775_, v___y_1773_);
lean_dec(v___y_1773_);
v_tag_1777_ = 0;
struct lean_results_1 _res = {v___x_1776_, v_tag_1777_};
return _res;
}
else
{
lean_object* v___x_1778_; lean_object* v___y_1779_; uint8_t v___y_1780_; 
v___x_1778_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__9));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(v_json_1765_, v___x_1778_);
v___y_1779_ = _res.v0;
v___y_1780_ = _res.v1;
}
if (v___y_1780_ == 0)
{
lean_object* v___x_1781_; lean_object* v___x_1782_; uint8_t v_tag_1783_; 
lean_dec(v___y_1773_);
lean_dec(v___y_1767_);
v___x_1781_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__15, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__15_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__15);
v___x_1782_ = lean_string_append(v___x_1781_, v___y_1779_);
lean_dec(v___y_1779_);
v_tag_1783_ = 0;
struct lean_results_1 _res = {v___x_1782_, v_tag_1783_};
return _res;
}
else
{
lean_object* v___x_1784_; lean_object* v___y_1785_; uint8_t v___y_1786_; 
v___x_1784_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__14));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(v_json_1765_, v___x_1784_);
v___y_1785_ = _res.v0;
v___y_1786_ = _res.v1;
}
if (v___y_1786_ == 0)
{
lean_object* v___x_1787_; lean_object* v___x_1788_; uint8_t v_tag_1789_; 
lean_dec(v___y_1779_);
lean_dec(v___y_1773_);
lean_dec(v___y_1767_);
v___x_1787_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__17, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__17_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__17);
v___x_1788_ = lean_string_append(v___x_1787_, v___y_1785_);
lean_dec(v___y_1785_);
v_tag_1789_ = 0;
struct lean_results_1 _res = {v___x_1788_, v_tag_1789_};
return _res;
}
else
{
lean_object* v___x_1790_; lean_object* v___y_1791_; uint8_t v___y_1792_; 
v___x_1790_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__18));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__0(v_json_1765_, v___x_1790_);
v___y_1791_ = _res.v0;
v___y_1792_ = _res.v1;
}
if (v___y_1792_ == 0)
{
lean_object* v___x_1793_; lean_object* v___x_1794_; uint8_t v_tag_1795_; 
lean_dec(v___y_1785_);
lean_dec(v___y_1779_);
lean_dec(v___y_1773_);
lean_dec(v___y_1767_);
v___x_1793_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__22, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__22_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__22);
v___x_1794_ = lean_string_append(v___x_1793_, v___y_1791_);
lean_dec(v___y_1791_);
v_tag_1795_ = 0;
struct lean_results_1 _res = {v___x_1794_, v_tag_1795_};
return _res;
}
else
{
lean_object* v___x_1796_; lean_object* v___y_1797_; uint8_t v___y_1798_; 
v___x_1796_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__23));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0(v_json_1765_, v___x_1796_);
v___y_1797_ = _res.v0;
v___y_1798_ = _res.v1;
}
if (v___y_1798_ == 0)
{
lean_object* v___x_1799_; lean_object* v___x_1800_; uint8_t v_tag_1801_; 
lean_dec(v___y_1791_);
lean_dec(v___y_1785_);
lean_dec(v___y_1779_);
lean_dec(v___y_1773_);
lean_dec(v___y_1767_);
v___x_1799_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__27, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__27_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__27);
v___x_1800_ = lean_string_append(v___x_1799_, v___y_1797_);
lean_dec(v___y_1797_);
v_tag_1801_ = 0;
struct lean_results_1 _res = {v___x_1800_, v_tag_1801_};
return _res;
}
else
{
lean_object* v___x_1802_; lean_object* v___y_1803_; uint8_t v___y_1804_; 
v___x_1802_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__28));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0(v_json_1765_, v___x_1802_);
v___y_1803_ = _res.v0;
v___y_1804_ = _res.v1;
}
if (v___y_1804_ == 0)
{
lean_object* v___x_1805_; lean_object* v___x_1806_; uint8_t v_tag_1807_; 
lean_dec(v___y_1797_);
lean_dec(v___y_1791_);
lean_dec(v___y_1785_);
lean_dec(v___y_1779_);
lean_dec(v___y_1773_);
lean_dec(v___y_1767_);
v___x_1805_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__32, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__32_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__32);
v___x_1806_ = lean_string_append(v___x_1805_, v___y_1803_);
lean_dec(v___y_1803_);
v_tag_1807_ = 0;
struct lean_results_1 _res = {v___x_1806_, v_tag_1807_};
return _res;
}
else
{
lean_object* v___x_1808_; lean_object* v___y_1809_; uint8_t v___y_1810_; 
v___x_1808_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__33));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonFrameTable_fromJson_spec__0(v_json_1765_, v___x_1808_);
v___y_1809_ = _res.v0;
v___y_1810_ = _res.v1;
}
if (v___y_1810_ == 0)
{
lean_object* v___x_1811_; lean_object* v___x_1812_; uint8_t v_tag_1813_; 
lean_dec(v___y_1803_);
lean_dec(v___y_1797_);
lean_dec(v___y_1791_);
lean_dec(v___y_1785_);
lean_dec(v___y_1779_);
lean_dec(v___y_1773_);
lean_dec(v___y_1767_);
v___x_1811_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__37, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__37_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__37);
v___x_1812_ = lean_string_append(v___x_1811_, v___y_1809_);
lean_dec(v___y_1809_);
v_tag_1813_ = 0;
struct lean_results_1 _res = {v___x_1812_, v_tag_1813_};
return _res;
}
else
{
lean_object* v___x_1814_; lean_object* v___y_1815_; uint8_t v___y_1816_; 
v___x_1814_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__38));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(v_json_1765_, v___x_1814_);
v___y_1815_ = _res.v0;
v___y_1816_ = _res.v1;
}
if (v___y_1816_ == 0)
{
lean_object* v___x_1817_; lean_object* v___x_1818_; uint8_t v_tag_1819_; 
lean_dec(v___y_1809_);
lean_dec(v___y_1803_);
lean_dec(v___y_1797_);
lean_dec(v___y_1791_);
lean_dec(v___y_1785_);
lean_dec(v___y_1779_);
lean_dec(v___y_1773_);
lean_dec(v___y_1767_);
v___x_1817_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__42, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__42_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__42);
v___x_1818_ = lean_string_append(v___x_1817_, v___y_1815_);
lean_dec(v___y_1815_);
v_tag_1819_ = 0;
struct lean_results_1 _res = {v___x_1818_, v_tag_1819_};
return _res;
}
else
{
lean_object* v___x_1820_; lean_object* v___y_1821_; uint8_t v___y_1822_; 
v___x_1820_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__43));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonStackTable_fromJson_spec__1(v_json_1765_, v___x_1820_);
v___y_1821_ = _res.v0;
v___y_1822_ = _res.v1;
}
if (v___y_1822_ == 0)
{
lean_object* v___x_1823_; lean_object* v___x_1824_; uint8_t v_tag_1825_; 
lean_dec(v___y_1815_);
lean_dec(v___y_1809_);
lean_dec(v___y_1803_);
lean_dec(v___y_1797_);
lean_dec(v___y_1791_);
lean_dec(v___y_1785_);
lean_dec(v___y_1779_);
lean_dec(v___y_1773_);
lean_dec(v___y_1767_);
v___x_1823_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__47, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__47_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__47);
v___x_1824_ = lean_string_append(v___x_1823_, v___y_1821_);
lean_dec(v___y_1821_);
v_tag_1825_ = 0;
struct lean_results_1 _res = {v___x_1824_, v_tag_1825_};
return _res;
}
else
{
lean_object* v___x_1826_; lean_object* v___y_1827_; uint8_t v___y_1828_; 
v___x_1826_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(v_json_1765_, v___x_1826_);
v___y_1827_ = _res.v0;
v___y_1828_ = _res.v1;
}
if (v___y_1828_ == 0)
{
lean_object* v___x_1829_; lean_object* v___x_1830_; uint8_t v_tag_1831_; 
lean_dec(v___y_1821_);
lean_dec(v___y_1815_);
lean_dec(v___y_1809_);
lean_dec(v___y_1803_);
lean_dec(v___y_1797_);
lean_dec(v___y_1791_);
lean_dec(v___y_1785_);
lean_dec(v___y_1779_);
lean_dec(v___y_1773_);
lean_dec(v___y_1767_);
v___x_1829_ = lean_obj_once(&l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__49, &l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__49_once, _init_l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__49);
v___x_1830_ = lean_string_append(v___x_1829_, v___y_1827_);
lean_dec(v___y_1827_);
v_tag_1831_ = 0;
struct lean_results_1 _res = {v___x_1830_, v_tag_1831_};
return _res;
}
else
{
lean_object* v___x_1832_; uint8_t v_tag_1833_; 
v___x_1832_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1832_, 0, v___y_1767_);
lean_ctor_set(v___x_1832_, 1, v___y_1773_);
lean_ctor_set(v___x_1832_, 2, v___y_1779_);
lean_ctor_set(v___x_1832_, 3, v___y_1785_);
lean_ctor_set(v___x_1832_, 4, v___y_1791_);
lean_ctor_set(v___x_1832_, 5, v___y_1797_);
lean_ctor_set(v___x_1832_, 6, v___y_1803_);
lean_ctor_set(v___x_1832_, 7, v___y_1809_);
lean_ctor_set(v___x_1832_, 8, v___y_1815_);
lean_ctor_set(v___x_1832_, 9, v___y_1821_);
lean_ctor_set(v___x_1832_, 10, v___y_1827_);
v_tag_1833_ = 1;
struct lean_results_1 _res = {v___x_1832_, v_tag_1833_};
return _res;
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
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonFrameTable_fromJson___boxed(lean_object* v_json_1834_){
_start:
{
lean_object* v_res_1835_; 
{
struct lean_results_1 _res = l_Lean_Firefox_instFromJsonFrameTable_fromJson(v_json_1834_);
v_res_1835_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1835_, 0, _res.v0);
}
lean_dec(v_json_1834_);
return v_res_1835_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__0(lean_object* v_x_1838_){
_start:
{
if (!lean_is_scalar(v_x_1838_))
{
lean_object* v_val_1840_; 
v_val_1840_ = lean_ctor_get(v_x_1838_, 0);
lean_inc(v_val_1840_);
return v_val_1840_;
}
else
{
lean_object* v___x_1839_; 
v___x_1839_ = lean_box(0);
return v___x_1839_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__0___boxed(lean_object* v_x_1841_){
_start:
{
lean_object* v_res_1842_; 
v_res_1842_ = l_Lean_Option_toJson___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__0(v_x_1841_);
lean_dec(v_x_1841_);
return v_res_1842_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__1(size_t v_sz_1843_, size_t v_i_1844_, lean_object* v_bs_1845_){
_start:
{
uint8_t v___x_1846_; 
v___x_1846_ = lean_usize_dec_lt(v_i_1844_, v_sz_1843_);
if (v___x_1846_ == 0)
{
return v_bs_1845_;
}
else
{
lean_object* v_v_1847_; lean_object* v___x_1848_; lean_object* v_bs_x27_1849_; lean_object* v___x_1850_; size_t v___x_1851_; size_t v___x_1852_; lean_object* v___x_1853_; 
v_v_1847_ = lean_array_uget(v_bs_1845_, v_i_1844_);
v___x_1848_ = lean_unsigned_to_nat(0u);
v_bs_x27_1849_ = lean_array_uset(v_bs_1845_, v_i_1844_, v___x_1848_);
v___x_1850_ = l_Lean_Option_toJson___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__0(v_v_1847_);
lean_dec(v_v_1847_);
v___x_1851_ = ((size_t)1ULL);
v___x_1852_ = lean_usize_add(v_i_1844_, v___x_1851_);
v___x_1853_ = lean_array_uset(v_bs_x27_1849_, v_i_1844_, v___x_1850_);
v_i_1844_ = v___x_1852_;
v_bs_1845_ = v___x_1853_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__1___boxed(lean_object* v_sz_1855_, lean_object* v_i_1856_, lean_object* v_bs_1857_){
_start:
{
size_t v_sz_boxed_1858_; size_t v_i_boxed_1859_; lean_object* v_res_1860_; 
v_sz_boxed_1858_ = lean_unbox_usize(v_sz_1855_);
lean_dec(v_sz_1855_);
v_i_boxed_1859_ = lean_unbox_usize(v_i_1856_);
lean_dec(v_i_1856_);
v_res_1860_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__1(v_sz_boxed_1858_, v_i_boxed_1859_, v_bs_1857_);
return v_res_1860_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0(lean_object* v_a_1861_){
_start:
{
size_t v_sz_1862_; size_t v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; 
v_sz_1862_ = lean_array_size(v_a_1861_);
v___x_1863_ = ((size_t)0ULL);
v___x_1864_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0_spec__1(v_sz_1862_, v___x_1863_, v_a_1861_);
v___x_1865_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1865_, 0, v___x_1864_);
return v___x_1865_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonFrameTable_toJson(lean_object* v_x_1866_){
_start:
{
lean_object* v_address_1867_; lean_object* v_inlineDepth_1868_; lean_object* v_category_1869_; lean_object* v_subcategory_1870_; lean_object* v_func_1871_; lean_object* v_nativeSymbol_1872_; lean_object* v_innerWindowID_1873_; lean_object* v_implementation_1874_; lean_object* v_line_1875_; lean_object* v_column_1876_; lean_object* v_length_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; 
v_address_1867_ = lean_ctor_get(v_x_1866_, 0);
lean_inc_ref(v_address_1867_);
v_inlineDepth_1868_ = lean_ctor_get(v_x_1866_, 1);
lean_inc_ref(v_inlineDepth_1868_);
v_category_1869_ = lean_ctor_get(v_x_1866_, 2);
lean_inc_ref(v_category_1869_);
v_subcategory_1870_ = lean_ctor_get(v_x_1866_, 3);
lean_inc_ref(v_subcategory_1870_);
v_func_1871_ = lean_ctor_get(v_x_1866_, 4);
lean_inc_ref(v_func_1871_);
v_nativeSymbol_1872_ = lean_ctor_get(v_x_1866_, 5);
lean_inc_ref(v_nativeSymbol_1872_);
v_innerWindowID_1873_ = lean_ctor_get(v_x_1866_, 6);
lean_inc_ref(v_innerWindowID_1873_);
v_implementation_1874_ = lean_ctor_get(v_x_1866_, 7);
lean_inc_ref(v_implementation_1874_);
v_line_1875_ = lean_ctor_get(v_x_1866_, 8);
lean_inc_ref(v_line_1875_);
v_column_1876_ = lean_ctor_get(v_x_1866_, 9);
lean_inc_ref(v_column_1876_);
v_length_1877_ = lean_ctor_get(v_x_1866_, 10);
lean_inc(v_length_1877_);
lean_dec_ref(v_x_1866_);
v___x_1878_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__0));
v___x_1879_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonFuncTable_toJson_spec__0(v_address_1867_);
v___x_1880_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1880_, 0, v___x_1878_);
lean_ctor_set(v___x_1880_, 1, v___x_1879_);
v___x_1881_ = lean_box(0);
v___x_1882_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1882_, 0, v___x_1880_);
lean_ctor_set(v___x_1882_, 1, v___x_1881_);
v___x_1883_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__9));
v___x_1884_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(v_inlineDepth_1868_);
v___x_1885_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1885_, 0, v___x_1883_);
lean_ctor_set(v___x_1885_, 1, v___x_1884_);
v___x_1886_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1886_, 0, v___x_1885_);
lean_ctor_set(v___x_1886_, 1, v___x_1881_);
v___x_1887_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__9));
v___x_1888_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(v_category_1869_);
v___x_1889_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1889_, 0, v___x_1887_);
lean_ctor_set(v___x_1889_, 1, v___x_1888_);
v___x_1890_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1890_, 0, v___x_1889_);
lean_ctor_set(v___x_1890_, 1, v___x_1881_);
v___x_1891_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__14));
v___x_1892_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(v_subcategory_1870_);
v___x_1893_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1893_, 0, v___x_1891_);
lean_ctor_set(v___x_1893_, 1, v___x_1892_);
v___x_1894_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1894_, 0, v___x_1893_);
lean_ctor_set(v___x_1894_, 1, v___x_1881_);
v___x_1895_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__18));
v___x_1896_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__0(v_func_1871_);
v___x_1897_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1897_, 0, v___x_1895_);
lean_ctor_set(v___x_1897_, 1, v___x_1896_);
v___x_1898_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1898_, 0, v___x_1897_);
lean_ctor_set(v___x_1898_, 1, v___x_1881_);
v___x_1899_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__23));
v___x_1900_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0(v_nativeSymbol_1872_);
v___x_1901_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1901_, 0, v___x_1899_);
lean_ctor_set(v___x_1901_, 1, v___x_1900_);
v___x_1902_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1902_, 0, v___x_1901_);
lean_ctor_set(v___x_1902_, 1, v___x_1881_);
v___x_1903_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__28));
v___x_1904_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0(v_innerWindowID_1873_);
v___x_1905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1905_, 0, v___x_1903_);
lean_ctor_set(v___x_1905_, 1, v___x_1904_);
v___x_1906_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1906_, 0, v___x_1905_);
lean_ctor_set(v___x_1906_, 1, v___x_1881_);
v___x_1907_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__33));
v___x_1908_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonFrameTable_toJson_spec__0(v_implementation_1874_);
v___x_1909_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1909_, 0, v___x_1907_);
lean_ctor_set(v___x_1909_, 1, v___x_1908_);
v___x_1910_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1910_, 0, v___x_1909_);
lean_ctor_set(v___x_1910_, 1, v___x_1881_);
v___x_1911_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__38));
v___x_1912_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(v_line_1875_);
v___x_1913_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1913_, 0, v___x_1911_);
lean_ctor_set(v___x_1913_, 1, v___x_1912_);
v___x_1914_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1914_, 0, v___x_1913_);
lean_ctor_set(v___x_1914_, 1, v___x_1881_);
v___x_1915_ = ((lean_object*)(l_Lean_Firefox_instFromJsonFrameTable_fromJson___closed__43));
v___x_1916_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonStackTable_toJson_spec__1(v_column_1876_);
v___x_1917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1917_, 0, v___x_1915_);
lean_ctor_set(v___x_1917_, 1, v___x_1916_);
v___x_1918_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1918_, 0, v___x_1917_);
lean_ctor_set(v___x_1918_, 1, v___x_1881_);
v___x_1919_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_1920_ = l_Lean_JsonNumber_fromNat(v_length_1877_);
v___x_1921_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1921_, 0, v___x_1920_);
v___x_1922_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1922_, 0, v___x_1919_);
lean_ctor_set(v___x_1922_, 1, v___x_1921_);
v___x_1923_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1923_, 0, v___x_1922_);
lean_ctor_set(v___x_1923_, 1, v___x_1881_);
v___x_1924_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1924_, 0, v___x_1923_);
lean_ctor_set(v___x_1924_, 1, v___x_1881_);
v___x_1925_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1925_, 0, v___x_1918_);
lean_ctor_set(v___x_1925_, 1, v___x_1924_);
v___x_1926_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1926_, 0, v___x_1914_);
lean_ctor_set(v___x_1926_, 1, v___x_1925_);
v___x_1927_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1927_, 0, v___x_1910_);
lean_ctor_set(v___x_1927_, 1, v___x_1926_);
v___x_1928_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1928_, 0, v___x_1906_);
lean_ctor_set(v___x_1928_, 1, v___x_1927_);
v___x_1929_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1929_, 0, v___x_1902_);
lean_ctor_set(v___x_1929_, 1, v___x_1928_);
v___x_1930_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1930_, 0, v___x_1898_);
lean_ctor_set(v___x_1930_, 1, v___x_1929_);
v___x_1931_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1931_, 0, v___x_1894_);
lean_ctor_set(v___x_1931_, 1, v___x_1930_);
v___x_1932_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1932_, 0, v___x_1890_);
lean_ctor_set(v___x_1932_, 1, v___x_1931_);
v___x_1933_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1933_, 0, v___x_1886_);
lean_ctor_set(v___x_1933_, 1, v___x_1932_);
v___x_1934_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1934_, 0, v___x_1882_);
lean_ctor_set(v___x_1934_, 1, v___x_1933_);
v___x_1935_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_1936_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_1934_, v___x_1935_);
v___x_1937_ = l_Lean_Json_mkObj(v___x_1936_);
lean_dec(v___x_1936_);
return v___x_1937_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_FrameTable_push(lean_object* v_t_1947_, lean_object* v_e_1948_){
_start:
{
lean_object* v_address_1949_; lean_object* v_inlineDepth_1950_; lean_object* v_category_1951_; lean_object* v_subcategory_1952_; lean_object* v_func_1953_; lean_object* v_nativeSymbol_1954_; lean_object* v_innerWindowID_1955_; lean_object* v_implementation_1956_; lean_object* v_line_1957_; lean_object* v_column_1958_; lean_object* v_length_1959_; lean_object* v___x_1961_; uint8_t v_isShared_1962_; uint8_t v_isSharedCheck_1988_; 
v_address_1949_ = lean_ctor_get(v_t_1947_, 0);
v_inlineDepth_1950_ = lean_ctor_get(v_t_1947_, 1);
v_category_1951_ = lean_ctor_get(v_t_1947_, 2);
v_subcategory_1952_ = lean_ctor_get(v_t_1947_, 3);
v_func_1953_ = lean_ctor_get(v_t_1947_, 4);
v_nativeSymbol_1954_ = lean_ctor_get(v_t_1947_, 5);
v_innerWindowID_1955_ = lean_ctor_get(v_t_1947_, 6);
v_implementation_1956_ = lean_ctor_get(v_t_1947_, 7);
v_line_1957_ = lean_ctor_get(v_t_1947_, 8);
v_column_1958_ = lean_ctor_get(v_t_1947_, 9);
v_length_1959_ = lean_ctor_get(v_t_1947_, 10);
v_isSharedCheck_1988_ = !lean_is_exclusive(v_t_1947_);
if (v_isSharedCheck_1988_ == 0)
{
v___x_1961_ = v_t_1947_;
v_isShared_1962_ = v_isSharedCheck_1988_;
goto v_resetjp_1960_;
}
else
{
lean_inc(v_length_1959_);
lean_inc(v_column_1958_);
lean_inc(v_line_1957_);
lean_inc(v_implementation_1956_);
lean_inc(v_innerWindowID_1955_);
lean_inc(v_nativeSymbol_1954_);
lean_inc(v_func_1953_);
lean_inc(v_subcategory_1952_);
lean_inc(v_category_1951_);
lean_inc(v_inlineDepth_1950_);
lean_inc(v_address_1949_);
lean_dec(v_t_1947_);
v___x_1961_ = lean_box(0);
v_isShared_1962_ = v_isSharedCheck_1988_;
goto v_resetjp_1960_;
}
v_resetjp_1960_:
{
lean_object* v_address_1963_; lean_object* v_inlineDepth_1964_; lean_object* v_category_1965_; lean_object* v_subcategory_1966_; lean_object* v_func_1967_; lean_object* v_nativeSymbol_1968_; lean_object* v_innerWindowID_1969_; lean_object* v_implementation_1970_; lean_object* v_line_1971_; lean_object* v_column_1972_; lean_object* v___x_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1986_; 
v_address_1963_ = lean_ctor_get(v_e_1948_, 0);
lean_inc(v_address_1963_);
v_inlineDepth_1964_ = lean_ctor_get(v_e_1948_, 1);
lean_inc(v_inlineDepth_1964_);
v_category_1965_ = lean_ctor_get(v_e_1948_, 2);
lean_inc(v_category_1965_);
v_subcategory_1966_ = lean_ctor_get(v_e_1948_, 3);
lean_inc(v_subcategory_1966_);
v_func_1967_ = lean_ctor_get(v_e_1948_, 4);
lean_inc(v_func_1967_);
v_nativeSymbol_1968_ = lean_ctor_get(v_e_1948_, 5);
lean_inc(v_nativeSymbol_1968_);
v_innerWindowID_1969_ = lean_ctor_get(v_e_1948_, 6);
lean_inc(v_innerWindowID_1969_);
v_implementation_1970_ = lean_ctor_get(v_e_1948_, 7);
lean_inc(v_implementation_1970_);
v_line_1971_ = lean_ctor_get(v_e_1948_, 8);
lean_inc(v_line_1971_);
v_column_1972_ = lean_ctor_get(v_e_1948_, 9);
lean_inc(v_column_1972_);
lean_dec_ref(v_e_1948_);
v___x_1973_ = lean_array_push(v_address_1949_, v_address_1963_);
v___x_1974_ = lean_array_push(v_inlineDepth_1950_, v_inlineDepth_1964_);
v___x_1975_ = lean_array_push(v_category_1951_, v_category_1965_);
v___x_1976_ = lean_array_push(v_subcategory_1952_, v_subcategory_1966_);
v___x_1977_ = lean_array_push(v_func_1953_, v_func_1967_);
v___x_1978_ = lean_array_push(v_nativeSymbol_1954_, v_nativeSymbol_1968_);
v___x_1979_ = lean_array_push(v_innerWindowID_1955_, v_innerWindowID_1969_);
v___x_1980_ = lean_array_push(v_implementation_1956_, v_implementation_1970_);
v___x_1981_ = lean_array_push(v_line_1957_, v_line_1971_);
v___x_1982_ = lean_array_push(v_column_1958_, v_column_1972_);
v___x_1983_ = lean_unsigned_to_nat(1u);
v___x_1984_ = lean_nat_add(v_length_1959_, v___x_1983_);
lean_dec(v_length_1959_);
if (v_isShared_1962_ == 0)
{
lean_ctor_set(v___x_1961_, 10, v___x_1984_);
lean_ctor_set(v___x_1961_, 9, v___x_1982_);
lean_ctor_set(v___x_1961_, 8, v___x_1981_);
lean_ctor_set(v___x_1961_, 7, v___x_1980_);
lean_ctor_set(v___x_1961_, 6, v___x_1979_);
lean_ctor_set(v___x_1961_, 5, v___x_1978_);
lean_ctor_set(v___x_1961_, 4, v___x_1977_);
lean_ctor_set(v___x_1961_, 3, v___x_1976_);
lean_ctor_set(v___x_1961_, 2, v___x_1975_);
lean_ctor_set(v___x_1961_, 1, v___x_1974_);
lean_ctor_set(v___x_1961_, 0, v___x_1973_);
v___x_1986_ = v___x_1961_;
goto v_reusejp_1985_;
}
else
{
lean_object* v_reuseFailAlloc_1987_; 
v_reuseFailAlloc_1987_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1987_, 0, v___x_1973_);
lean_ctor_set(v_reuseFailAlloc_1987_, 1, v___x_1974_);
lean_ctor_set(v_reuseFailAlloc_1987_, 2, v___x_1975_);
lean_ctor_set(v_reuseFailAlloc_1987_, 3, v___x_1976_);
lean_ctor_set(v_reuseFailAlloc_1987_, 4, v___x_1977_);
lean_ctor_set(v_reuseFailAlloc_1987_, 5, v___x_1978_);
lean_ctor_set(v_reuseFailAlloc_1987_, 6, v___x_1979_);
lean_ctor_set(v_reuseFailAlloc_1987_, 7, v___x_1980_);
lean_ctor_set(v_reuseFailAlloc_1987_, 8, v___x_1981_);
lean_ctor_set(v_reuseFailAlloc_1987_, 9, v___x_1982_);
lean_ctor_set(v_reuseFailAlloc_1987_, 10, v___x_1984_);
v___x_1986_ = v_reuseFailAlloc_1987_;
goto v_reusejp_1985_;
}
v_reusejp_1985_:
{
return v___x_1986_;
}
}
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__3(void){
_start:
{
uint8_t v___x_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; 
v___x_1995_ = 1;
v___x_1996_ = ((lean_object*)(l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__2));
v___x_1997_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1996_, v___x_1995_);
return v___x_1997_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4(void){
_start:
{
lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; 
v___x_1998_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_1999_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__3);
v___x_2000_ = lean_string_append(v___x_1999_, v___x_1998_);
return v___x_2000_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__6(void){
_start:
{
uint8_t v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; 
v___x_2003_ = 1;
v___x_2004_ = ((lean_object*)(l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__5));
v___x_2005_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2004_, v___x_2003_);
return v___x_2005_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__7(void){
_start:
{
lean_object* v___x_2006_; lean_object* v___x_2007_; lean_object* v___x_2008_; 
v___x_2006_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__6, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__6);
v___x_2007_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4);
v___x_2008_ = lean_string_append(v___x_2007_, v___x_2006_);
return v___x_2008_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__8(void){
_start:
{
lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; 
v___x_2009_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2010_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__7, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__7);
v___x_2011_ = lean_string_append(v___x_2010_, v___x_2009_);
return v___x_2011_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__9(void){
_start:
{
lean_object* v___x_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; 
v___x_2012_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9);
v___x_2013_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4);
v___x_2014_ = lean_string_append(v___x_2013_, v___x_2012_);
return v___x_2014_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__10(void){
_start:
{
lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; 
v___x_2015_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2016_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__9, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__9_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__9);
v___x_2017_ = lean_string_append(v___x_2016_, v___x_2015_);
return v___x_2017_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__11(void){
_start:
{
lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; 
v___x_2018_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26);
v___x_2019_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__4);
v___x_2020_ = lean_string_append(v___x_2019_, v___x_2018_);
return v___x_2020_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__12(void){
_start:
{
lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; 
v___x_2021_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2022_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__11, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__11_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__11);
v___x_2023_ = lean_string_append(v___x_2022_, v___x_2021_);
return v___x_2023_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson(lean_object* v_json_2024_){
_start:
{
lean_object* v___x_2025_; lean_object* v___y_2026_; uint8_t v___y_2027_; 
v___x_2025_ = ((lean_object*)(l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(v_json_2024_, v___x_2025_);
v___y_2026_ = _res.v0;
v___y_2027_ = _res.v1;
}
if (v___y_2027_ == 0)
{
lean_object* v___x_2028_; lean_object* v___x_2029_; uint8_t v_tag_2030_; 
v___x_2028_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__8, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__8_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__8);
v___x_2029_ = lean_string_append(v___x_2028_, v___y_2026_);
lean_dec(v___y_2026_);
v_tag_2030_ = 0;
struct lean_results_1 _res = {v___x_2029_, v_tag_2030_};
return _res;
}
else
{
lean_object* v___x_2031_; lean_object* v___y_2032_; uint8_t v___y_2033_; 
v___x_2031_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(v_json_2024_, v___x_2031_);
v___y_2032_ = _res.v0;
v___y_2033_ = _res.v1;
}
if (v___y_2033_ == 0)
{
lean_object* v___x_2034_; lean_object* v___x_2035_; uint8_t v_tag_2036_; 
lean_dec(v___y_2026_);
v___x_2034_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__10, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__10_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__10);
v___x_2035_ = lean_string_append(v___x_2034_, v___y_2032_);
lean_dec(v___y_2032_);
v_tag_2036_ = 0;
struct lean_results_1 _res = {v___x_2035_, v_tag_2036_};
return _res;
}
else
{
lean_object* v___x_2037_; lean_object* v___y_2038_; uint8_t v___y_2039_; 
v___x_2037_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(v_json_2024_, v___x_2037_);
v___y_2038_ = _res.v0;
v___y_2039_ = _res.v1;
}
if (v___y_2039_ == 0)
{
lean_object* v___x_2040_; lean_object* v___x_2041_; uint8_t v_tag_2042_; 
lean_dec(v___y_2032_);
lean_dec(v___y_2026_);
v___x_2040_ = lean_obj_once(&l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__12, &l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__12_once, _init_l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__12);
v___x_2041_ = lean_string_append(v___x_2040_, v___y_2038_);
lean_dec(v___y_2038_);
v_tag_2042_ = 0;
struct lean_results_1 _res = {v___x_2041_, v_tag_2042_};
return _res;
}
else
{
lean_object* v___x_2043_; uint8_t v_tag_2044_; 
v___x_2043_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2043_, 0, v___y_2026_);
lean_ctor_set(v___x_2043_, 1, v___y_2032_);
lean_ctor_set(v___x_2043_, 2, v___y_2038_);
v_tag_2044_ = 1;
struct lean_results_1 _res = {v___x_2043_, v_tag_2044_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___boxed(lean_object* v_json_2045_){
_start:
{
lean_object* v_res_2046_; 
{
struct lean_results_1 _res = l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson(v_json_2045_);
v_res_2046_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2046_, 0, _res.v0);
}
lean_dec(v_json_2045_);
return v_res_2046_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonRawMarkerTable_toJson(lean_object* v_x_2049_){
_start:
{
lean_object* v_data_2050_; lean_object* v_name_2051_; lean_object* v_length_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; lean_object* v___x_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; lean_object* v___x_2058_; lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; 
v_data_2050_ = lean_ctor_get(v_x_2049_, 0);
lean_inc_ref(v_data_2050_);
v_name_2051_ = lean_ctor_get(v_x_2049_, 1);
lean_inc_ref(v_name_2051_);
v_length_2052_ = lean_ctor_get(v_x_2049_, 2);
lean_inc(v_length_2052_);
lean_dec_ref(v_x_2049_);
v___x_2053_ = ((lean_object*)(l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson___closed__0));
v___x_2054_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1(v_data_2050_);
v___x_2055_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2055_, 0, v___x_2053_);
lean_ctor_set(v___x_2055_, 1, v___x_2054_);
v___x_2056_ = lean_box(0);
v___x_2057_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2057_, 0, v___x_2055_);
lean_ctor_set(v___x_2057_, 1, v___x_2056_);
v___x_2058_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0));
v___x_2059_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1(v_name_2051_);
v___x_2060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2060_, 0, v___x_2058_);
lean_ctor_set(v___x_2060_, 1, v___x_2059_);
v___x_2061_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2061_, 0, v___x_2060_);
lean_ctor_set(v___x_2061_, 1, v___x_2056_);
v___x_2062_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_2063_ = l_Lean_JsonNumber_fromNat(v_length_2052_);
v___x_2064_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2064_, 0, v___x_2063_);
v___x_2065_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2065_, 0, v___x_2062_);
lean_ctor_set(v___x_2065_, 1, v___x_2064_);
v___x_2066_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2066_, 0, v___x_2065_);
lean_ctor_set(v___x_2066_, 1, v___x_2056_);
v___x_2067_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2067_, 0, v___x_2066_);
lean_ctor_set(v___x_2067_, 1, v___x_2056_);
v___x_2068_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2068_, 0, v___x_2061_);
lean_ctor_set(v___x_2068_, 1, v___x_2067_);
v___x_2069_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2069_, 0, v___x_2057_);
lean_ctor_set(v___x_2069_, 1, v___x_2068_);
v___x_2070_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_2071_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_2069_, v___x_2070_);
v___x_2072_ = l_Lean_Json_mkObj(v___x_2071_);
lean_dec(v___x_2071_);
return v___x_2072_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__3(void){
_start:
{
uint8_t v___x_2081_; lean_object* v___x_2082_; lean_object* v___x_2083_; 
v___x_2081_ = 1;
v___x_2082_ = ((lean_object*)(l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__2));
v___x_2083_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2082_, v___x_2081_);
return v___x_2083_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__4(void){
_start:
{
lean_object* v___x_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; 
v___x_2084_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_2085_ = lean_obj_once(&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__3, &l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__3);
v___x_2086_ = lean_string_append(v___x_2085_, v___x_2084_);
return v___x_2086_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__6(void){
_start:
{
uint8_t v___x_2089_; lean_object* v___x_2090_; lean_object* v___x_2091_; 
v___x_2089_ = 1;
v___x_2090_ = ((lean_object*)(l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__5));
v___x_2091_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2090_, v___x_2089_);
return v___x_2091_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__7(void){
_start:
{
lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; 
v___x_2092_ = lean_obj_once(&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__6, &l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__6);
v___x_2093_ = lean_obj_once(&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__4);
v___x_2094_ = lean_string_append(v___x_2093_, v___x_2092_);
return v___x_2094_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__8(void){
_start:
{
lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; 
v___x_2095_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2096_ = lean_obj_once(&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__7, &l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__7);
v___x_2097_ = lean_string_append(v___x_2096_, v___x_2095_);
return v___x_2097_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__9(void){
_start:
{
lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; 
v___x_2098_ = lean_obj_once(&l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26, &l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26_once, _init_l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__26);
v___x_2099_ = lean_obj_once(&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__4, &l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__4);
v___x_2100_ = lean_string_append(v___x_2099_, v___x_2098_);
return v___x_2100_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__10(void){
_start:
{
lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; 
v___x_2101_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2102_ = lean_obj_once(&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__9, &l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__9_once, _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__9);
v___x_2103_ = lean_string_append(v___x_2102_, v___x_2101_);
return v___x_2103_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Firefox_instFromJsonResourceTable_fromJson(lean_object* v_json_2104_){
_start:
{
lean_object* v___x_2105_; lean_object* v___y_2106_; uint8_t v___y_2107_; 
v___x_2105_ = ((lean_object*)(l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(v_json_2104_, v___x_2105_);
v___y_2106_ = _res.v0;
v___y_2107_ = _res.v1;
}
if (v___y_2107_ == 0)
{
lean_object* v___x_2108_; lean_object* v___x_2109_; uint8_t v_tag_2110_; 
v___x_2108_ = lean_obj_once(&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__8, &l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__8_once, _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__8);
v___x_2109_ = lean_string_append(v___x_2108_, v___y_2106_);
lean_dec(v___y_2106_);
v_tag_2110_ = 0;
struct lean_results_1 _res = {v___x_2109_, v_tag_2110_};
return _res;
}
else
{
lean_object* v___x_2111_; lean_object* v___y_2112_; uint8_t v___y_2113_; 
v___x_2111_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__2(v_json_2104_, v___x_2111_);
v___y_2112_ = _res.v0;
v___y_2113_ = _res.v1;
}
if (v___y_2113_ == 0)
{
lean_object* v___x_2114_; lean_object* v___x_2115_; uint8_t v_tag_2116_; 
lean_dec(v___y_2106_);
v___x_2114_ = lean_obj_once(&l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__10, &l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__10_once, _init_l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__10);
v___x_2115_ = lean_string_append(v___x_2114_, v___y_2112_);
lean_dec(v___y_2112_);
v_tag_2116_ = 0;
struct lean_results_1 _res = {v___x_2115_, v_tag_2116_};
return _res;
}
else
{
lean_object* v___x_2117_; uint8_t v_tag_2118_; 
v___x_2117_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2117_, 0, v___y_2106_);
lean_ctor_set(v___x_2117_, 1, v___y_2112_);
v_tag_2118_ = 1;
struct lean_results_1 _res = {v___x_2117_, v_tag_2118_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonResourceTable_fromJson___boxed(lean_object* v_json_2119_){
_start:
{
lean_object* v_res_2120_; 
{
struct lean_results_1 _res = l_Lean_Firefox_instFromJsonResourceTable_fromJson(v_json_2119_);
v_res_2120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2120_, 0, _res.v0);
}
lean_dec(v_json_2119_);
return v_res_2120_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonResourceTable_toJson(lean_object* v_x_2123_){
_start:
{
lean_object* v_type_2124_; lean_object* v_length_2125_; lean_object* v___x_2127_; uint8_t v_isShared_2128_; uint8_t v_isSharedCheck_2146_; 
v_type_2124_ = lean_ctor_get(v_x_2123_, 0);
v_length_2125_ = lean_ctor_get(v_x_2123_, 1);
v_isSharedCheck_2146_ = !lean_is_exclusive(v_x_2123_);
if (v_isSharedCheck_2146_ == 0)
{
v___x_2127_ = v_x_2123_;
v_isShared_2128_ = v_isSharedCheck_2146_;
goto v_resetjp_2126_;
}
else
{
lean_inc(v_length_2125_);
lean_inc(v_type_2124_);
lean_dec(v_x_2123_);
v___x_2127_ = lean_box(0);
v_isShared_2128_ = v_isSharedCheck_2146_;
goto v_resetjp_2126_;
}
v_resetjp_2126_:
{
lean_object* v___x_2129_; lean_object* v___x_2130_; lean_object* v___x_2132_; 
v___x_2129_ = ((lean_object*)(l_Lean_Firefox_instFromJsonResourceTable_fromJson___closed__0));
v___x_2130_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1(v_type_2124_);
if (v_isShared_2128_ == 0)
{
lean_ctor_set(v___x_2127_, 1, v___x_2130_);
lean_ctor_set(v___x_2127_, 0, v___x_2129_);
v___x_2132_ = v___x_2127_;
goto v_reusejp_2131_;
}
else
{
lean_object* v_reuseFailAlloc_2145_; 
v_reuseFailAlloc_2145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2145_, 0, v___x_2129_);
lean_ctor_set(v_reuseFailAlloc_2145_, 1, v___x_2130_);
v___x_2132_ = v_reuseFailAlloc_2145_;
goto v_reusejp_2131_;
}
v_reusejp_2131_:
{
lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; 
v___x_2133_ = lean_box(0);
v___x_2134_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2134_, 0, v___x_2132_);
lean_ctor_set(v___x_2134_, 1, v___x_2133_);
v___x_2135_ = ((lean_object*)(l_Lean_Firefox_instFromJsonStackTable_fromJson___closed__24));
v___x_2136_ = l_Lean_JsonNumber_fromNat(v_length_2125_);
v___x_2137_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2137_, 0, v___x_2136_);
v___x_2138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2138_, 0, v___x_2135_);
lean_ctor_set(v___x_2138_, 1, v___x_2137_);
v___x_2139_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2139_, 0, v___x_2138_);
lean_ctor_set(v___x_2139_, 1, v___x_2133_);
v___x_2140_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2140_, 0, v___x_2139_);
lean_ctor_set(v___x_2140_, 1, v___x_2133_);
v___x_2141_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2141_, 0, v___x_2134_);
lean_ctor_set(v___x_2141_, 1, v___x_2140_);
v___x_2142_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_2143_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_2141_, v___x_2142_);
v___x_2144_ = l_Lean_Json_mkObj(v___x_2143_);
lean_dec(v___x_2143_);
return v___x_2144_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__0(lean_object* v_j_2149_, lean_object* v_k_2150_){
_start:
{
lean_object* v___x_2151_; lean_object* v___y_2152_; uint8_t v___y_2153_; 
v___x_2151_ = l_Lean_Json_getObjValD(v_j_2149_, v_k_2150_);
{
struct lean_results_1 _res = l_Lean_Json_getBool_x3f(v___x_2151_);
v___y_2152_ = _res.v0;
v___y_2153_ = _res.v1;
}
lean_dec(v___x_2151_);
struct lean_results_1 _res = {v___y_2152_, v___y_2153_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__0___boxed(lean_object* v_j_2154_, lean_object* v_k_2155_){
_start:
{
lean_object* v_res_2156_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__0(v_j_2154_, v_k_2155_);
v_res_2156_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2156_, 0, _res.v0);
}
lean_dec_ref(v_k_2155_);
lean_dec(v_j_2154_);
return v_res_2156_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__1(lean_object* v_j_2157_, lean_object* v_k_2158_){
_start:
{
lean_object* v___x_2159_; lean_object* v___y_2160_; uint8_t v___y_2161_; 
v___x_2159_ = l_Lean_Json_getObjValD(v_j_2157_, v_k_2158_);
{
struct lean_results_1 _res = l_Lean_Firefox_instFromJsonSamplesTable_fromJson(v___x_2159_);
v___y_2160_ = _res.v0;
v___y_2161_ = _res.v1;
}
lean_dec(v___x_2159_);
struct lean_results_1 _res = {v___y_2160_, v___y_2161_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__1___boxed(lean_object* v_j_2162_, lean_object* v_k_2163_){
_start:
{
lean_object* v_res_2164_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__1(v_j_2162_, v_k_2163_);
v_res_2164_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2164_, 0, _res.v0);
}
lean_dec_ref(v_k_2163_);
lean_dec(v_j_2162_);
return v_res_2164_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__2(lean_object* v_j_2165_, lean_object* v_k_2166_){
_start:
{
lean_object* v___x_2167_; lean_object* v___y_2168_; uint8_t v___y_2169_; 
v___x_2167_ = l_Lean_Json_getObjValD(v_j_2165_, v_k_2166_);
{
struct lean_results_1 _res = l_Lean_Firefox_instFromJsonRawMarkerTable_fromJson(v___x_2167_);
v___y_2168_ = _res.v0;
v___y_2169_ = _res.v1;
}
lean_dec(v___x_2167_);
struct lean_results_1 _res = {v___y_2168_, v___y_2169_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__2___boxed(lean_object* v_j_2170_, lean_object* v_k_2171_){
_start:
{
lean_object* v_res_2172_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__2(v_j_2170_, v_k_2171_);
v_res_2172_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2172_, 0, _res.v0);
}
lean_dec_ref(v_k_2171_);
lean_dec(v_j_2170_);
return v_res_2172_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__3(lean_object* v_j_2173_, lean_object* v_k_2174_){
_start:
{
lean_object* v___x_2175_; lean_object* v___y_2176_; uint8_t v___y_2177_; 
v___x_2175_ = l_Lean_Json_getObjValD(v_j_2173_, v_k_2174_);
{
struct lean_results_1 _res = l_Lean_Firefox_instFromJsonStackTable_fromJson(v___x_2175_);
v___y_2176_ = _res.v0;
v___y_2177_ = _res.v1;
}
lean_dec(v___x_2175_);
struct lean_results_1 _res = {v___y_2176_, v___y_2177_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__3___boxed(lean_object* v_j_2178_, lean_object* v_k_2179_){
_start:
{
lean_object* v_res_2180_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__3(v_j_2178_, v_k_2179_);
v_res_2180_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2180_, 0, _res.v0);
}
lean_dec_ref(v_k_2179_);
lean_dec(v_j_2178_);
return v_res_2180_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__4(lean_object* v_j_2181_, lean_object* v_k_2182_){
_start:
{
lean_object* v___x_2183_; lean_object* v___y_2184_; uint8_t v___y_2185_; 
v___x_2183_ = l_Lean_Json_getObjValD(v_j_2181_, v_k_2182_);
{
struct lean_results_1 _res = l_Lean_Firefox_instFromJsonFrameTable_fromJson(v___x_2183_);
v___y_2184_ = _res.v0;
v___y_2185_ = _res.v1;
}
lean_dec(v___x_2183_);
struct lean_results_1 _res = {v___y_2184_, v___y_2185_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__4___boxed(lean_object* v_j_2186_, lean_object* v_k_2187_){
_start:
{
lean_object* v_res_2188_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__4(v_j_2186_, v_k_2187_);
v_res_2188_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2188_, 0, _res.v0);
}
lean_dec_ref(v_k_2187_);
lean_dec(v_j_2186_);
return v_res_2188_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__5(lean_object* v_j_2189_, lean_object* v_k_2190_){
_start:
{
lean_object* v___x_2191_; lean_object* v___y_2192_; uint8_t v___y_2193_; 
v___x_2191_ = l_Lean_Json_getObjValD(v_j_2189_, v_k_2190_);
{
struct lean_results_1 _res = l_Lean_Firefox_instFromJsonResourceTable_fromJson(v___x_2191_);
v___y_2192_ = _res.v0;
v___y_2193_ = _res.v1;
}
lean_dec(v___x_2191_);
struct lean_results_1 _res = {v___y_2192_, v___y_2193_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__5___boxed(lean_object* v_j_2194_, lean_object* v_k_2195_){
_start:
{
lean_object* v_res_2196_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__5(v_j_2194_, v_k_2195_);
v_res_2196_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2196_, 0, _res.v0);
}
lean_dec_ref(v_k_2195_);
lean_dec(v_j_2194_);
return v_res_2196_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__6(lean_object* v_j_2197_, lean_object* v_k_2198_){
_start:
{
lean_object* v___x_2199_; lean_object* v___y_2200_; uint8_t v___y_2201_; 
v___x_2199_ = l_Lean_Json_getObjValD(v_j_2197_, v_k_2198_);
{
struct lean_results_1 _res = l_Lean_Firefox_instFromJsonFuncTable_fromJson(v___x_2199_);
v___y_2200_ = _res.v0;
v___y_2201_ = _res.v1;
}
lean_dec(v___x_2199_);
struct lean_results_1 _res = {v___y_2200_, v___y_2201_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__6___boxed(lean_object* v_j_2202_, lean_object* v_k_2203_){
_start:
{
lean_object* v_res_2204_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__6(v_j_2202_, v_k_2203_);
v_res_2204_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2204_, 0, _res.v0);
}
lean_dec_ref(v_k_2203_);
lean_dec(v_j_2202_);
return v_res_2204_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__2(void){
_start:
{
uint8_t v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; 
v___x_2210_ = 1;
v___x_2211_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__1));
v___x_2212_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2211_, v___x_2210_);
return v___x_2212_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3(void){
_start:
{
lean_object* v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; 
v___x_2213_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_2214_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__2, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__2_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__2);
v___x_2215_ = lean_string_append(v___x_2214_, v___x_2213_);
return v___x_2215_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__4(void){
_start:
{
lean_object* v___x_2216_; lean_object* v___x_2217_; lean_object* v___x_2218_; 
v___x_2216_ = lean_obj_once(&l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9, &l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9_once, _init_l_Lean_Firefox_instFromJsonCategory_fromJson___closed__9);
v___x_2217_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2218_ = lean_string_append(v___x_2217_, v___x_2216_);
return v___x_2218_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__5(void){
_start:
{
lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; 
v___x_2219_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2220_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__4, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__4);
v___x_2221_ = lean_string_append(v___x_2220_, v___x_2219_);
return v___x_2221_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__6(void){
_start:
{
lean_object* v___x_2222_; lean_object* v___x_2223_; lean_object* v___x_2224_; 
v___x_2222_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__21, &l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__21_once, _init_l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__21);
v___x_2223_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2224_ = lean_string_append(v___x_2223_, v___x_2222_);
return v___x_2224_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__7(void){
_start:
{
lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; 
v___x_2225_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2226_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__6, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__6);
v___x_2227_ = lean_string_append(v___x_2226_, v___x_2225_);
return v___x_2227_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__10(void){
_start:
{
uint8_t v___x_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; 
v___x_2231_ = 1;
v___x_2232_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__9));
v___x_2233_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2232_, v___x_2231_);
return v___x_2233_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__11(void){
_start:
{
lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; 
v___x_2234_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__10, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__10_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__10);
v___x_2235_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2236_ = lean_string_append(v___x_2235_, v___x_2234_);
return v___x_2236_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__12(void){
_start:
{
lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; 
v___x_2237_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2238_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__11, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__11_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__11);
v___x_2239_ = lean_string_append(v___x_2238_, v___x_2237_);
return v___x_2239_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__15(void){
_start:
{
uint8_t v___x_2243_; lean_object* v___x_2244_; lean_object* v___x_2245_; 
v___x_2243_ = 1;
v___x_2244_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__14));
v___x_2245_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2244_, v___x_2243_);
return v___x_2245_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__16(void){
_start:
{
lean_object* v___x_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; 
v___x_2246_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__15, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__15_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__15);
v___x_2247_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2248_ = lean_string_append(v___x_2247_, v___x_2246_);
return v___x_2248_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__17(void){
_start:
{
lean_object* v___x_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; 
v___x_2249_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2250_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__16, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__16_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__16);
v___x_2251_ = lean_string_append(v___x_2250_, v___x_2249_);
return v___x_2251_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__20(void){
_start:
{
uint8_t v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; 
v___x_2255_ = 1;
v___x_2256_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__19));
v___x_2257_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2256_, v___x_2255_);
return v___x_2257_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__21(void){
_start:
{
lean_object* v___x_2258_; lean_object* v___x_2259_; lean_object* v___x_2260_; 
v___x_2258_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__20, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__20_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__20);
v___x_2259_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2260_ = lean_string_append(v___x_2259_, v___x_2258_);
return v___x_2260_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__22(void){
_start:
{
lean_object* v___x_2261_; lean_object* v___x_2262_; lean_object* v___x_2263_; 
v___x_2261_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2262_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__21, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__21_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__21);
v___x_2263_ = lean_string_append(v___x_2262_, v___x_2261_);
return v___x_2263_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__25(void){
_start:
{
uint8_t v___x_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; 
v___x_2267_ = 1;
v___x_2268_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__24));
v___x_2269_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2268_, v___x_2267_);
return v___x_2269_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__26(void){
_start:
{
lean_object* v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; 
v___x_2270_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__25, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__25_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__25);
v___x_2271_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2272_ = lean_string_append(v___x_2271_, v___x_2270_);
return v___x_2272_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__27(void){
_start:
{
lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; 
v___x_2273_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2274_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__26, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__26_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__26);
v___x_2275_ = lean_string_append(v___x_2274_, v___x_2273_);
return v___x_2275_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__30(void){
_start:
{
uint8_t v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; 
v___x_2279_ = 1;
v___x_2280_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__29));
v___x_2281_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2280_, v___x_2279_);
return v___x_2281_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__31(void){
_start:
{
lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; 
v___x_2282_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__30, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__30_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__30);
v___x_2283_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2284_ = lean_string_append(v___x_2283_, v___x_2282_);
return v___x_2284_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__32(void){
_start:
{
lean_object* v___x_2285_; lean_object* v___x_2286_; lean_object* v___x_2287_; 
v___x_2285_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2286_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__31, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__31_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__31);
v___x_2287_ = lean_string_append(v___x_2286_, v___x_2285_);
return v___x_2287_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__35(void){
_start:
{
uint8_t v___x_2291_; lean_object* v___x_2292_; lean_object* v___x_2293_; 
v___x_2291_ = 1;
v___x_2292_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__34));
v___x_2293_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2292_, v___x_2291_);
return v___x_2293_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__36(void){
_start:
{
lean_object* v___x_2294_; lean_object* v___x_2295_; lean_object* v___x_2296_; 
v___x_2294_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__35, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__35_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__35);
v___x_2295_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2296_ = lean_string_append(v___x_2295_, v___x_2294_);
return v___x_2296_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__37(void){
_start:
{
lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; 
v___x_2297_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2298_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__36, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__36_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__36);
v___x_2299_ = lean_string_append(v___x_2298_, v___x_2297_);
return v___x_2299_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__40(void){
_start:
{
uint8_t v___x_2303_; lean_object* v___x_2304_; lean_object* v___x_2305_; 
v___x_2303_ = 1;
v___x_2304_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__39));
v___x_2305_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2304_, v___x_2303_);
return v___x_2305_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__41(void){
_start:
{
lean_object* v___x_2306_; lean_object* v___x_2307_; lean_object* v___x_2308_; 
v___x_2306_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__40, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__40_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__40);
v___x_2307_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2308_ = lean_string_append(v___x_2307_, v___x_2306_);
return v___x_2308_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__42(void){
_start:
{
lean_object* v___x_2309_; lean_object* v___x_2310_; lean_object* v___x_2311_; 
v___x_2309_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2310_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__41, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__41_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__41);
v___x_2311_ = lean_string_append(v___x_2310_, v___x_2309_);
return v___x_2311_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__45(void){
_start:
{
uint8_t v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; 
v___x_2315_ = 1;
v___x_2316_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__44));
v___x_2317_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2316_, v___x_2315_);
return v___x_2317_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__46(void){
_start:
{
lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; 
v___x_2318_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__45, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__45_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__45);
v___x_2319_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2320_ = lean_string_append(v___x_2319_, v___x_2318_);
return v___x_2320_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__47(void){
_start:
{
lean_object* v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; 
v___x_2321_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2322_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__46, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__46_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__46);
v___x_2323_ = lean_string_append(v___x_2322_, v___x_2321_);
return v___x_2323_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__50(void){
_start:
{
uint8_t v___x_2327_; lean_object* v___x_2328_; lean_object* v___x_2329_; 
v___x_2327_ = 1;
v___x_2328_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__49));
v___x_2329_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2328_, v___x_2327_);
return v___x_2329_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__51(void){
_start:
{
lean_object* v___x_2330_; lean_object* v___x_2331_; lean_object* v___x_2332_; 
v___x_2330_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__50, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__50_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__50);
v___x_2331_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__3, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__3);
v___x_2332_ = lean_string_append(v___x_2331_, v___x_2330_);
return v___x_2332_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__52(void){
_start:
{
lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; 
v___x_2333_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2334_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__51, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__51_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__51);
v___x_2335_ = lean_string_append(v___x_2334_, v___x_2333_);
return v___x_2335_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Firefox_instFromJsonThread_fromJson(lean_object* v_json_2336_){
_start:
{
lean_object* v___x_2337_; lean_object* v___y_2338_; uint8_t v___y_2339_; 
v___x_2337_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(v_json_2336_, v___x_2337_);
v___y_2338_ = _res.v0;
v___y_2339_ = _res.v1;
}
if (v___y_2339_ == 0)
{
lean_object* v___x_2340_; lean_object* v___x_2341_; uint8_t v_tag_2342_; 
v___x_2340_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__5, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__5_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__5);
v___x_2341_ = lean_string_append(v___x_2340_, v___y_2338_);
lean_dec(v___y_2338_);
v_tag_2342_ = 0;
struct lean_results_1 _res = {v___x_2341_, v_tag_2342_};
return _res;
}
else
{
lean_object* v___x_2343_; lean_object* v___y_2344_; uint8_t v___y_2345_; 
v___x_2343_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__19));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__1(v_json_2336_, v___x_2343_);
v___y_2344_ = _res.v0;
v___y_2345_ = _res.v1;
}
if (v___y_2345_ == 0)
{
lean_object* v___x_2346_; lean_object* v___x_2347_; uint8_t v_tag_2348_; 
lean_dec(v___y_2338_);
v___x_2346_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__7, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__7);
v___x_2347_ = lean_string_append(v___x_2346_, v___y_2344_);
lean_dec(v___y_2344_);
v_tag_2348_ = 0;
struct lean_results_1 _res = {v___x_2347_, v_tag_2348_};
return _res;
}
else
{
lean_object* v___x_2349_; lean_object* v___y_2350_; uint8_t v___y_2351_; 
v___x_2349_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__8));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__0(v_json_2336_, v___x_2349_);
v___y_2350_ = _res.v0;
v___y_2351_ = _res.v1;
}
if (v___y_2351_ == 0)
{
lean_object* v___x_2352_; lean_object* v___x_2353_; uint8_t v_tag_2354_; 
lean_dec(v___y_2344_);
lean_dec(v___y_2338_);
v___x_2352_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__12, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__12_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__12);
v___x_2353_ = lean_string_append(v___x_2352_, v___y_2350_);
lean_dec(v___y_2350_);
v_tag_2354_ = 0;
struct lean_results_1 _res = {v___x_2353_, v_tag_2354_};
return _res;
}
else
{
lean_object* v___x_2355_; lean_object* v___y_2356_; uint8_t v___y_2357_; 
v___x_2355_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__13));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__1(v_json_2336_, v___x_2355_);
v___y_2356_ = _res.v0;
v___y_2357_ = _res.v1;
}
if (v___y_2357_ == 0)
{
lean_object* v___x_2358_; lean_object* v___x_2359_; uint8_t v_tag_2360_; 
lean_dec(v___y_2350_);
lean_dec(v___y_2344_);
lean_dec(v___y_2338_);
v___x_2358_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__17, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__17_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__17);
v___x_2359_ = lean_string_append(v___x_2358_, v___y_2356_);
lean_dec(v___y_2356_);
v_tag_2360_ = 0;
struct lean_results_1 _res = {v___x_2359_, v_tag_2360_};
return _res;
}
else
{
lean_object* v___x_2361_; lean_object* v___y_2362_; uint8_t v___y_2363_; 
v___x_2361_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__18));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__2(v_json_2336_, v___x_2361_);
v___y_2362_ = _res.v0;
v___y_2363_ = _res.v1;
}
if (v___y_2363_ == 0)
{
lean_object* v___x_2364_; lean_object* v___x_2365_; uint8_t v_tag_2366_; 
lean_dec(v___y_2356_);
lean_dec(v___y_2350_);
lean_dec(v___y_2344_);
lean_dec(v___y_2338_);
v___x_2364_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__22, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__22_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__22);
v___x_2365_ = lean_string_append(v___x_2364_, v___y_2362_);
lean_dec(v___y_2362_);
v_tag_2366_ = 0;
struct lean_results_1 _res = {v___x_2365_, v_tag_2366_};
return _res;
}
else
{
lean_object* v___x_2367_; lean_object* v___y_2368_; uint8_t v___y_2369_; 
v___x_2367_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__23));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__3(v_json_2336_, v___x_2367_);
v___y_2368_ = _res.v0;
v___y_2369_ = _res.v1;
}
if (v___y_2369_ == 0)
{
lean_object* v___x_2370_; lean_object* v___x_2371_; uint8_t v_tag_2372_; 
lean_dec(v___y_2362_);
lean_dec(v___y_2356_);
lean_dec(v___y_2350_);
lean_dec(v___y_2344_);
lean_dec(v___y_2338_);
v___x_2370_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__27, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__27_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__27);
v___x_2371_ = lean_string_append(v___x_2370_, v___y_2368_);
lean_dec(v___y_2368_);
v_tag_2372_ = 0;
struct lean_results_1 _res = {v___x_2371_, v_tag_2372_};
return _res;
}
else
{
lean_object* v___x_2373_; lean_object* v___y_2374_; uint8_t v___y_2375_; 
v___x_2373_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__28));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__4(v_json_2336_, v___x_2373_);
v___y_2374_ = _res.v0;
v___y_2375_ = _res.v1;
}
if (v___y_2375_ == 0)
{
lean_object* v___x_2376_; lean_object* v___x_2377_; uint8_t v_tag_2378_; 
lean_dec(v___y_2368_);
lean_dec(v___y_2362_);
lean_dec(v___y_2356_);
lean_dec(v___y_2350_);
lean_dec(v___y_2344_);
lean_dec(v___y_2338_);
v___x_2376_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__32, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__32_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__32);
v___x_2377_ = lean_string_append(v___x_2376_, v___y_2374_);
lean_dec(v___y_2374_);
v_tag_2378_ = 0;
struct lean_results_1 _res = {v___x_2377_, v_tag_2378_};
return _res;
}
else
{
lean_object* v___x_2379_; lean_object* v___y_2380_; uint8_t v___y_2381_; 
v___x_2379_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__33));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__5(v_json_2336_, v___x_2379_);
v___y_2380_ = _res.v0;
v___y_2381_ = _res.v1;
}
if (v___y_2381_ == 0)
{
lean_object* v___x_2382_; lean_object* v___x_2383_; uint8_t v_tag_2384_; 
lean_dec(v___y_2374_);
lean_dec(v___y_2368_);
lean_dec(v___y_2362_);
lean_dec(v___y_2356_);
lean_dec(v___y_2350_);
lean_dec(v___y_2344_);
lean_dec(v___y_2338_);
v___x_2382_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__37, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__37_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__37);
v___x_2383_ = lean_string_append(v___x_2382_, v___y_2380_);
lean_dec(v___y_2380_);
v_tag_2384_ = 0;
struct lean_results_1 _res = {v___x_2383_, v_tag_2384_};
return _res;
}
else
{
lean_object* v___x_2385_; lean_object* v___y_2386_; uint8_t v___y_2387_; 
v___x_2385_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__38));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__5(v_json_2336_, v___x_2385_);
v___y_2386_ = _res.v0;
v___y_2387_ = _res.v1;
}
if (v___y_2387_ == 0)
{
lean_object* v___x_2388_; lean_object* v___x_2389_; uint8_t v_tag_2390_; 
lean_dec(v___y_2380_);
lean_dec(v___y_2374_);
lean_dec(v___y_2368_);
lean_dec(v___y_2362_);
lean_dec(v___y_2356_);
lean_dec(v___y_2350_);
lean_dec(v___y_2344_);
lean_dec(v___y_2338_);
v___x_2388_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__42, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__42_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__42);
v___x_2389_ = lean_string_append(v___x_2388_, v___y_2386_);
lean_dec(v___y_2386_);
v_tag_2390_ = 0;
struct lean_results_1 _res = {v___x_2389_, v_tag_2390_};
return _res;
}
else
{
lean_object* v___x_2391_; lean_object* v___y_2392_; uint8_t v___y_2393_; 
v___x_2391_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__43));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2(v_json_2336_, v___x_2391_);
v___y_2392_ = _res.v0;
v___y_2393_ = _res.v1;
}
if (v___y_2393_ == 0)
{
lean_object* v___x_2394_; lean_object* v___x_2395_; uint8_t v_tag_2396_; 
lean_dec(v___y_2386_);
lean_dec(v___y_2380_);
lean_dec(v___y_2374_);
lean_dec(v___y_2368_);
lean_dec(v___y_2362_);
lean_dec(v___y_2356_);
lean_dec(v___y_2350_);
lean_dec(v___y_2344_);
lean_dec(v___y_2338_);
v___x_2394_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__47, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__47_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__47);
v___x_2395_ = lean_string_append(v___x_2394_, v___y_2392_);
lean_dec(v___y_2392_);
v_tag_2396_ = 0;
struct lean_results_1 _res = {v___x_2395_, v_tag_2396_};
return _res;
}
else
{
lean_object* v___x_2397_; lean_object* v___y_2398_; uint8_t v___y_2399_; 
v___x_2397_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__48));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonThread_fromJson_spec__6(v_json_2336_, v___x_2397_);
v___y_2398_ = _res.v0;
v___y_2399_ = _res.v1;
}
if (v___y_2399_ == 0)
{
lean_object* v___x_2400_; lean_object* v___x_2401_; uint8_t v_tag_2402_; 
lean_dec(v___y_2392_);
lean_dec(v___y_2386_);
lean_dec(v___y_2380_);
lean_dec(v___y_2374_);
lean_dec(v___y_2368_);
lean_dec(v___y_2362_);
lean_dec(v___y_2356_);
lean_dec(v___y_2350_);
lean_dec(v___y_2344_);
lean_dec(v___y_2338_);
v___x_2400_ = lean_obj_once(&l_Lean_Firefox_instFromJsonThread_fromJson___closed__52, &l_Lean_Firefox_instFromJsonThread_fromJson___closed__52_once, _init_l_Lean_Firefox_instFromJsonThread_fromJson___closed__52);
v___x_2401_ = lean_string_append(v___x_2400_, v___y_2398_);
lean_dec(v___y_2398_);
v_tag_2402_ = 0;
struct lean_results_1 _res = {v___x_2401_, v_tag_2402_};
return _res;
}
else
{
lean_object* v___x_2403_; uint8_t v___x_2404_; uint8_t v_tag_2405_; 
v___x_2403_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v___x_2403_, 0, v___y_2338_);
lean_ctor_set(v___x_2403_, 1, v___y_2344_);
lean_ctor_set(v___x_2403_, 2, v___y_2356_);
lean_ctor_set(v___x_2403_, 3, v___y_2362_);
lean_ctor_set(v___x_2403_, 4, v___y_2368_);
lean_ctor_set(v___x_2403_, 5, v___y_2374_);
lean_ctor_set(v___x_2403_, 6, v___y_2380_);
lean_ctor_set(v___x_2403_, 7, v___y_2386_);
lean_ctor_set(v___x_2403_, 8, v___y_2392_);
lean_ctor_set(v___x_2403_, 9, v___y_2398_);
v___x_2404_ = lean_unbox(v___y_2350_);
lean_dec(v___y_2350_);
lean_ctor_set_uint8(v___x_2403_, sizeof(void*)*10, v___x_2404_);
v_tag_2405_ = 1;
struct lean_results_1 _res = {v___x_2403_, v_tag_2405_};
return _res;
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
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonThread_fromJson___boxed(lean_object* v_json_2406_){
_start:
{
lean_object* v_res_2407_; 
{
struct lean_results_1 _res = l_Lean_Firefox_instFromJsonThread_fromJson(v_json_2406_);
v_res_2407_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2407_, 0, _res.v0);
}
lean_dec(v_json_2406_);
return v_res_2407_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonThread_toJson(lean_object* v_x_2410_){
_start:
{
lean_object* v_name_2411_; lean_object* v_processType_2412_; uint8_t v_isMainThread_2413_; lean_object* v_samples_2414_; lean_object* v_markers_2415_; lean_object* v_stackTable_2416_; lean_object* v_frameTable_2417_; lean_object* v_resourceTable_2418_; lean_object* v_nativeSymbols_2419_; lean_object* v_stringArray_2420_; lean_object* v_funcTable_2421_; lean_object* v___x_2422_; lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v___x_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; lean_object* v___x_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; lean_object* v___x_2436_; lean_object* v___x_2437_; lean_object* v___x_2438_; lean_object* v___x_2439_; lean_object* v___x_2440_; lean_object* v___x_2441_; lean_object* v___x_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2450_; lean_object* v___x_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; lean_object* v___x_2454_; lean_object* v___x_2455_; lean_object* v___x_2456_; lean_object* v___x_2457_; lean_object* v___x_2458_; lean_object* v___x_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; lean_object* v___x_2480_; 
v_name_2411_ = lean_ctor_get(v_x_2410_, 0);
lean_inc_ref(v_name_2411_);
v_processType_2412_ = lean_ctor_get(v_x_2410_, 1);
lean_inc_ref(v_processType_2412_);
v_isMainThread_2413_ = lean_ctor_get_uint8(v_x_2410_, sizeof(void*)*10);
v_samples_2414_ = lean_ctor_get(v_x_2410_, 2);
lean_inc_ref(v_samples_2414_);
v_markers_2415_ = lean_ctor_get(v_x_2410_, 3);
lean_inc_ref(v_markers_2415_);
v_stackTable_2416_ = lean_ctor_get(v_x_2410_, 4);
lean_inc_ref(v_stackTable_2416_);
v_frameTable_2417_ = lean_ctor_get(v_x_2410_, 5);
lean_inc_ref(v_frameTable_2417_);
v_resourceTable_2418_ = lean_ctor_get(v_x_2410_, 6);
lean_inc_ref(v_resourceTable_2418_);
v_nativeSymbols_2419_ = lean_ctor_get(v_x_2410_, 7);
lean_inc_ref(v_nativeSymbols_2419_);
v_stringArray_2420_ = lean_ctor_get(v_x_2410_, 8);
lean_inc_ref(v_stringArray_2420_);
v_funcTable_2421_ = lean_ctor_get(v_x_2410_, 9);
lean_inc_ref(v_funcTable_2421_);
lean_dec_ref(v_x_2410_);
v___x_2422_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__0));
v___x_2423_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2423_, 0, v_name_2411_);
v___x_2424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2424_, 0, v___x_2422_);
lean_ctor_set(v___x_2424_, 1, v___x_2423_);
v___x_2425_ = lean_box(0);
v___x_2426_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2426_, 0, v___x_2424_);
lean_ctor_set(v___x_2426_, 1, v___x_2425_);
v___x_2427_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfileMeta_fromJson___closed__19));
v___x_2428_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2428_, 0, v_processType_2412_);
v___x_2429_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2429_, 0, v___x_2427_);
lean_ctor_set(v___x_2429_, 1, v___x_2428_);
v___x_2430_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2430_, 0, v___x_2429_);
lean_ctor_set(v___x_2430_, 1, v___x_2425_);
v___x_2431_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__8));
v___x_2432_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_2432_, 0, v_isMainThread_2413_);
v___x_2433_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2433_, 0, v___x_2431_);
lean_ctor_set(v___x_2433_, 1, v___x_2432_);
v___x_2434_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2434_, 0, v___x_2433_);
lean_ctor_set(v___x_2434_, 1, v___x_2425_);
v___x_2435_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__13));
v___x_2436_ = l_Lean_Firefox_instToJsonSamplesTable_toJson(v_samples_2414_);
v___x_2437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2437_, 0, v___x_2435_);
lean_ctor_set(v___x_2437_, 1, v___x_2436_);
v___x_2438_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2438_, 0, v___x_2437_);
lean_ctor_set(v___x_2438_, 1, v___x_2425_);
v___x_2439_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__18));
v___x_2440_ = l_Lean_Firefox_instToJsonRawMarkerTable_toJson(v_markers_2415_);
v___x_2441_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2441_, 0, v___x_2439_);
lean_ctor_set(v___x_2441_, 1, v___x_2440_);
v___x_2442_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2442_, 0, v___x_2441_);
lean_ctor_set(v___x_2442_, 1, v___x_2425_);
v___x_2443_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__23));
v___x_2444_ = l_Lean_Firefox_instToJsonStackTable_toJson(v_stackTable_2416_);
v___x_2445_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2445_, 0, v___x_2443_);
lean_ctor_set(v___x_2445_, 1, v___x_2444_);
v___x_2446_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2446_, 0, v___x_2445_);
lean_ctor_set(v___x_2446_, 1, v___x_2425_);
v___x_2447_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__28));
v___x_2448_ = l_Lean_Firefox_instToJsonFrameTable_toJson(v_frameTable_2417_);
v___x_2449_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2449_, 0, v___x_2447_);
lean_ctor_set(v___x_2449_, 1, v___x_2448_);
v___x_2450_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2450_, 0, v___x_2449_);
lean_ctor_set(v___x_2450_, 1, v___x_2425_);
v___x_2451_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__33));
v___x_2452_ = l_Lean_Firefox_instToJsonResourceTable_toJson(v_resourceTable_2418_);
v___x_2453_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2453_, 0, v___x_2451_);
lean_ctor_set(v___x_2453_, 1, v___x_2452_);
v___x_2454_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2454_, 0, v___x_2453_);
lean_ctor_set(v___x_2454_, 1, v___x_2425_);
v___x_2455_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__38));
v___x_2456_ = l_Lean_Firefox_instToJsonResourceTable_toJson(v_nativeSymbols_2419_);
v___x_2457_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2457_, 0, v___x_2455_);
lean_ctor_set(v___x_2457_, 1, v___x_2456_);
v___x_2458_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2458_, 0, v___x_2457_);
lean_ctor_set(v___x_2458_, 1, v___x_2425_);
v___x_2459_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__43));
v___x_2460_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonCategory_toJson_spec__0(v_stringArray_2420_);
v___x_2461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2461_, 0, v___x_2459_);
lean_ctor_set(v___x_2461_, 1, v___x_2460_);
v___x_2462_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2462_, 0, v___x_2461_);
lean_ctor_set(v___x_2462_, 1, v___x_2425_);
v___x_2463_ = ((lean_object*)(l_Lean_Firefox_instFromJsonThread_fromJson___closed__48));
v___x_2464_ = l_Lean_Firefox_instToJsonFuncTable_toJson(v_funcTable_2421_);
v___x_2465_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2465_, 0, v___x_2463_);
lean_ctor_set(v___x_2465_, 1, v___x_2464_);
v___x_2466_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2466_, 0, v___x_2465_);
lean_ctor_set(v___x_2466_, 1, v___x_2425_);
v___x_2467_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2467_, 0, v___x_2466_);
lean_ctor_set(v___x_2467_, 1, v___x_2425_);
v___x_2468_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2468_, 0, v___x_2462_);
lean_ctor_set(v___x_2468_, 1, v___x_2467_);
v___x_2469_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2469_, 0, v___x_2458_);
lean_ctor_set(v___x_2469_, 1, v___x_2468_);
v___x_2470_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2470_, 0, v___x_2454_);
lean_ctor_set(v___x_2470_, 1, v___x_2469_);
v___x_2471_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2471_, 0, v___x_2450_);
lean_ctor_set(v___x_2471_, 1, v___x_2470_);
v___x_2472_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2472_, 0, v___x_2446_);
lean_ctor_set(v___x_2472_, 1, v___x_2471_);
v___x_2473_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2473_, 0, v___x_2442_);
lean_ctor_set(v___x_2473_, 1, v___x_2472_);
v___x_2474_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2474_, 0, v___x_2438_);
lean_ctor_set(v___x_2474_, 1, v___x_2473_);
v___x_2475_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2475_, 0, v___x_2434_);
lean_ctor_set(v___x_2475_, 1, v___x_2474_);
v___x_2476_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2476_, 0, v___x_2430_);
lean_ctor_set(v___x_2476_, 1, v___x_2475_);
v___x_2477_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2477_, 0, v___x_2426_);
lean_ctor_set(v___x_2477_, 1, v___x_2476_);
v___x_2478_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_2479_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_2477_, v___x_2478_);
v___x_2480_ = l_Lean_Json_mkObj(v___x_2479_);
lean_dec(v___x_2479_);
return v___x_2480_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__0(lean_object* v_j_2483_, lean_object* v_k_2484_){
_start:
{
lean_object* v___x_2485_; lean_object* v___y_2486_; uint8_t v___y_2487_; 
v___x_2485_ = l_Lean_Json_getObjValD(v_j_2483_, v_k_2484_);
{
struct lean_results_1 _res = l_Lean_Firefox_instFromJsonProfileMeta_fromJson(v___x_2485_);
v___y_2486_ = _res.v0;
v___y_2487_ = _res.v1;
}
lean_dec(v___x_2485_);
struct lean_results_1 _res = {v___y_2486_, v___y_2487_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__0___boxed(lean_object* v_j_2488_, lean_object* v_k_2489_){
_start:
{
lean_object* v_res_2490_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__0(v_j_2488_, v_k_2489_);
v_res_2490_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2490_, 0, _res.v0);
}
lean_dec_ref(v_k_2489_);
lean_dec(v_j_2488_);
return v_res_2490_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1_spec__1_spec__2(size_t v_sz_2491_, size_t v_i_2492_, lean_object* v_bs_2493_){
_start:
{
uint8_t v___x_2494_; 
v___x_2494_ = lean_usize_dec_lt(v_i_2492_, v_sz_2491_);
if (v___x_2494_ == 0)
{
uint8_t v_tag_2495_; 
v_tag_2495_ = 1;
struct lean_results_1 _res = {v_bs_2493_, v_tag_2495_};
return _res;
}
else
{
lean_object* v_v_2496_; lean_object* v___y_2497_; uint8_t v___y_2498_; 
v_v_2496_ = lean_array_uget_borrowed(v_bs_2493_, v_i_2492_);
{
struct lean_results_1 _res = l_Lean_Firefox_instFromJsonThread_fromJson(v_v_2496_);
v___y_2497_ = _res.v0;
v___y_2498_ = _res.v1;
}
if (v___y_2498_ == 0)
{
uint8_t v_tag_2499_; 
lean_dec_ref(v_bs_2493_);
v_tag_2499_ = 0;
struct lean_results_1 _res = {v___y_2497_, v_tag_2499_};
return _res;
}
else
{
lean_object* v___x_2500_; lean_object* v_bs_x27_2501_; size_t v___x_2502_; size_t v___x_2503_; lean_object* v___x_2504_; 
v___x_2500_ = lean_unsigned_to_nat(0u);
v_bs_x27_2501_ = lean_array_uset(v_bs_2493_, v_i_2492_, v___x_2500_);
v___x_2502_ = ((size_t)1ULL);
v___x_2503_ = lean_usize_add(v_i_2492_, v___x_2502_);
v___x_2504_ = lean_array_uset(v_bs_x27_2501_, v_i_2492_, v___y_2497_);
v_i_2492_ = v___x_2503_;
v_bs_2493_ = v___x_2504_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1_spec__1_spec__2___boxed(lean_object* v_sz_2507_, lean_object* v_i_2508_, lean_object* v_bs_2509_){
_start:
{
size_t v_sz_boxed_2510_; size_t v_i_boxed_2511_; lean_object* v_res_2512_; 
v_sz_boxed_2510_ = lean_unbox_usize(v_sz_2507_);
lean_dec(v_sz_2507_);
v_i_boxed_2511_ = lean_unbox_usize(v_i_2508_);
lean_dec(v_i_2508_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1_spec__1_spec__2(v_sz_boxed_2510_, v_i_boxed_2511_, v_bs_2509_);
v_res_2512_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2512_, 0, _res.v0);
}
return v_res_2512_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1_spec__1(lean_object* v_x_2513_){
_start:
{
if (lean_obj_tag(v_x_2513_) == 4)
{
lean_object* v_elems_2514_; size_t v_sz_2515_; size_t v___x_2516_; 
v_elems_2514_ = lean_ctor_get(v_x_2513_, 0);
lean_inc_ref(v_elems_2514_);
lean_dec_ref_known(v_x_2513_, 1);
v_sz_2515_ = lean_array_size(v_elems_2514_);
v___x_2516_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1_spec__1_spec__2(v_sz_2515_, v___x_2516_, v_elems_2514_);
}
else
{
lean_object* v___x_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; uint8_t v_tag_2525_; 
v___x_2519_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__0));
v___x_2520_ = lean_unsigned_to_nat(80u);
v___x_2521_ = l_Lean_Json_pretty(v_x_2513_, v___x_2520_);
v___x_2522_ = lean_string_append(v___x_2519_, v___x_2521_);
lean_dec_ref(v___x_2521_);
v___x_2523_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonCategory_fromJson_spec__2_spec__2___closed__1));
v___x_2524_ = lean_string_append(v___x_2522_, v___x_2523_);
v_tag_2525_ = 0;
struct lean_results_1 _res = {v___x_2524_, v_tag_2525_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1_spec__1___boxed(lean_object* v_x_2526_){
_start:
{
lean_object* v_res_2527_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1_spec__1(v_x_2526_);
v_res_2527_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2527_, 0, _res.v0);
}
return v_res_2527_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1(lean_object* v_j_2528_, lean_object* v_k_2529_){
_start:
{
lean_object* v___x_2530_; 
v___x_2530_ = l_Lean_Json_getObjValD(v_j_2528_, v_k_2529_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1_spec__1(v___x_2530_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1___boxed(lean_object* v_j_2533_, lean_object* v_k_2534_){
_start:
{
lean_object* v_res_2535_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1(v_j_2533_, v_k_2534_);
v_res_2535_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2535_, 0, _res.v0);
}
lean_dec_ref(v_k_2534_);
lean_dec(v_j_2533_);
return v_res_2535_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__3(void){
_start:
{
uint8_t v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; 
v___x_2542_ = 1;
v___x_2543_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__2));
v___x_2544_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2543_, v___x_2542_);
return v___x_2544_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4(void){
_start:
{
lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; 
v___x_2545_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__6));
v___x_2546_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__3, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__3_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__3);
v___x_2547_ = lean_string_append(v___x_2546_, v___x_2545_);
return v___x_2547_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__6(void){
_start:
{
uint8_t v___x_2550_; lean_object* v___x_2551_; lean_object* v___x_2552_; 
v___x_2550_ = 1;
v___x_2551_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__5));
v___x_2552_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2551_, v___x_2550_);
return v___x_2552_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__7(void){
_start:
{
lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; 
v___x_2553_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__6, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__6_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__6);
v___x_2554_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4);
v___x_2555_ = lean_string_append(v___x_2554_, v___x_2553_);
return v___x_2555_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__8(void){
_start:
{
lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; 
v___x_2556_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2557_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__7, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__7_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__7);
v___x_2558_ = lean_string_append(v___x_2557_, v___x_2556_);
return v___x_2558_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__11(void){
_start:
{
uint8_t v___x_2562_; lean_object* v___x_2563_; lean_object* v___x_2564_; 
v___x_2562_ = 1;
v___x_2563_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__10));
v___x_2564_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2563_, v___x_2562_);
return v___x_2564_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__12(void){
_start:
{
lean_object* v___x_2565_; lean_object* v___x_2566_; lean_object* v___x_2567_; 
v___x_2565_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__11, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__11_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__11);
v___x_2566_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4);
v___x_2567_ = lean_string_append(v___x_2566_, v___x_2565_);
return v___x_2567_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__13(void){
_start:
{
lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; 
v___x_2568_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2569_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__12, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__12_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__12);
v___x_2570_ = lean_string_append(v___x_2569_, v___x_2568_);
return v___x_2570_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__16(void){
_start:
{
uint8_t v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; 
v___x_2574_ = 1;
v___x_2575_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__15));
v___x_2576_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2575_, v___x_2574_);
return v___x_2576_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__17(void){
_start:
{
lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; 
v___x_2577_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__16, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__16_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__16);
v___x_2578_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__4);
v___x_2579_ = lean_string_append(v___x_2578_, v___x_2577_);
return v___x_2579_;
}
}
static lean_object* _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__18(void){
_start:
{
lean_object* v___x_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; 
v___x_2580_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_2581_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__17, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__17_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__17);
v___x_2582_ = lean_string_append(v___x_2581_, v___x_2580_);
return v___x_2582_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Firefox_instFromJsonProfile_fromJson(lean_object* v_json_2583_){
_start:
{
lean_object* v___x_2584_; lean_object* v___y_2585_; uint8_t v___y_2586_; 
v___x_2584_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__0(v_json_2583_, v___x_2584_);
v___y_2585_ = _res.v0;
v___y_2586_ = _res.v1;
}
if (v___y_2586_ == 0)
{
lean_object* v___x_2587_; lean_object* v___x_2588_; uint8_t v_tag_2589_; 
v___x_2587_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__8, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__8_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__8);
v___x_2588_ = lean_string_append(v___x_2587_, v___y_2585_);
lean_dec(v___y_2585_);
v_tag_2589_ = 0;
struct lean_results_1 _res = {v___x_2588_, v_tag_2589_};
return _res;
}
else
{
lean_object* v___x_2590_; lean_object* v___y_2591_; uint8_t v___y_2592_; 
v___x_2590_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__9));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfileMeta_fromJson_spec__3(v_json_2583_, v___x_2590_);
v___y_2591_ = _res.v0;
v___y_2592_ = _res.v1;
}
if (v___y_2592_ == 0)
{
lean_object* v___x_2593_; lean_object* v___x_2594_; uint8_t v_tag_2595_; 
lean_dec(v___y_2585_);
v___x_2593_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__13, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__13_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__13);
v___x_2594_ = lean_string_append(v___x_2593_, v___y_2591_);
lean_dec(v___y_2591_);
v_tag_2595_ = 0;
struct lean_results_1 _res = {v___x_2594_, v_tag_2595_};
return _res;
}
else
{
lean_object* v___x_2596_; lean_object* v___y_2597_; uint8_t v___y_2598_; 
v___x_2596_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__14));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Firefox_instFromJsonProfile_fromJson_spec__1(v_json_2583_, v___x_2596_);
v___y_2597_ = _res.v0;
v___y_2598_ = _res.v1;
}
if (v___y_2598_ == 0)
{
lean_object* v___x_2599_; lean_object* v___x_2600_; uint8_t v_tag_2601_; 
lean_dec(v___y_2591_);
lean_dec(v___y_2585_);
v___x_2599_ = lean_obj_once(&l_Lean_Firefox_instFromJsonProfile_fromJson___closed__18, &l_Lean_Firefox_instFromJsonProfile_fromJson___closed__18_once, _init_l_Lean_Firefox_instFromJsonProfile_fromJson___closed__18);
v___x_2600_ = lean_string_append(v___x_2599_, v___y_2597_);
lean_dec(v___y_2597_);
v_tag_2601_ = 0;
struct lean_results_1 _res = {v___x_2600_, v_tag_2601_};
return _res;
}
else
{
lean_object* v___x_2602_; uint8_t v_tag_2603_; 
v___x_2602_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2602_, 0, v___y_2585_);
lean_ctor_set(v___x_2602_, 1, v___y_2591_);
lean_ctor_set(v___x_2602_, 2, v___y_2597_);
v_tag_2603_ = 1;
struct lean_results_1 _res = {v___x_2602_, v_tag_2603_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instFromJsonProfile_fromJson___boxed(lean_object* v_json_2604_){
_start:
{
lean_object* v_res_2605_; 
{
struct lean_results_1 _res = l_Lean_Firefox_instFromJsonProfile_fromJson(v_json_2604_);
v_res_2605_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2605_, 0, _res.v0);
}
lean_dec(v_json_2604_);
return v_res_2605_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfile_toJson_spec__0_spec__0(size_t v_sz_2608_, size_t v_i_2609_, lean_object* v_bs_2610_){
_start:
{
uint8_t v___x_2611_; 
v___x_2611_ = lean_usize_dec_lt(v_i_2609_, v_sz_2608_);
if (v___x_2611_ == 0)
{
return v_bs_2610_;
}
else
{
lean_object* v_v_2612_; lean_object* v___x_2613_; lean_object* v_bs_x27_2614_; lean_object* v___x_2615_; size_t v___x_2616_; size_t v___x_2617_; lean_object* v___x_2618_; 
v_v_2612_ = lean_array_uget(v_bs_2610_, v_i_2609_);
v___x_2613_ = lean_unsigned_to_nat(0u);
v_bs_x27_2614_ = lean_array_uset(v_bs_2610_, v_i_2609_, v___x_2613_);
v___x_2615_ = l_Lean_Firefox_instToJsonThread_toJson(v_v_2612_);
v___x_2616_ = ((size_t)1ULL);
v___x_2617_ = lean_usize_add(v_i_2609_, v___x_2616_);
v___x_2618_ = lean_array_uset(v_bs_x27_2614_, v_i_2609_, v___x_2615_);
v_i_2609_ = v___x_2617_;
v_bs_2610_ = v___x_2618_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfile_toJson_spec__0_spec__0___boxed(lean_object* v_sz_2620_, lean_object* v_i_2621_, lean_object* v_bs_2622_){
_start:
{
size_t v_sz_boxed_2623_; size_t v_i_boxed_2624_; lean_object* v_res_2625_; 
v_sz_boxed_2623_ = lean_unbox_usize(v_sz_2620_);
lean_dec(v_sz_2620_);
v_i_boxed_2624_ = lean_unbox_usize(v_i_2621_);
lean_dec(v_i_2621_);
v_res_2625_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfile_toJson_spec__0_spec__0(v_sz_boxed_2623_, v_i_boxed_2624_, v_bs_2622_);
return v_res_2625_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfile_toJson_spec__0(lean_object* v_a_2626_){
_start:
{
size_t v_sz_2627_; size_t v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; 
v_sz_2627_ = lean_array_size(v_a_2626_);
v___x_2628_ = ((size_t)0ULL);
v___x_2629_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfile_toJson_spec__0_spec__0(v_sz_2627_, v___x_2628_, v_a_2626_);
v___x_2630_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2630_, 0, v___x_2629_);
return v___x_2630_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_instToJsonProfile_toJson(lean_object* v_x_2631_){
_start:
{
lean_object* v_meta_2632_; lean_object* v_libs_2633_; lean_object* v_threads_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; lean_object* v___x_2653_; 
v_meta_2632_ = lean_ctor_get(v_x_2631_, 0);
lean_inc_ref(v_meta_2632_);
v_libs_2633_ = lean_ctor_get(v_x_2631_, 1);
lean_inc_ref(v_libs_2633_);
v_threads_2634_ = lean_ctor_get(v_x_2631_, 2);
lean_inc_ref(v_threads_2634_);
lean_dec_ref(v_x_2631_);
v___x_2635_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__0));
v___x_2636_ = l_Lean_Firefox_instToJsonProfileMeta_toJson(v_meta_2632_);
v___x_2637_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2637_, 0, v___x_2635_);
lean_ctor_set(v___x_2637_, 1, v___x_2636_);
v___x_2638_ = lean_box(0);
v___x_2639_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2639_, 0, v___x_2637_);
lean_ctor_set(v___x_2639_, 1, v___x_2638_);
v___x_2640_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__9));
v___x_2641_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfileMeta_toJson_spec__1(v_libs_2633_);
v___x_2642_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2642_, 0, v___x_2640_);
lean_ctor_set(v___x_2642_, 1, v___x_2641_);
v___x_2643_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2643_, 0, v___x_2642_);
lean_ctor_set(v___x_2643_, 1, v___x_2638_);
v___x_2644_ = ((lean_object*)(l_Lean_Firefox_instFromJsonProfile_fromJson___closed__14));
v___x_2645_ = l_Lean_Array_toJson___at___00Lean_Firefox_instToJsonProfile_toJson_spec__0(v_threads_2634_);
v___x_2646_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2646_, 0, v___x_2644_);
lean_ctor_set(v___x_2646_, 1, v___x_2645_);
v___x_2647_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2647_, 0, v___x_2646_);
lean_ctor_set(v___x_2647_, 1, v___x_2638_);
v___x_2648_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2648_, 0, v___x_2647_);
lean_ctor_set(v___x_2648_, 1, v___x_2638_);
v___x_2649_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2649_, 0, v___x_2643_);
lean_ctor_set(v___x_2649_, 1, v___x_2648_);
v___x_2650_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2650_, 0, v___x_2639_);
lean_ctor_set(v___x_2650_, 1, v___x_2649_);
v___x_2651_ = ((lean_object*)(l_Lean_Firefox_instToJsonCategory_toJson___closed__0));
v___x_2652_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Firefox_instToJsonCategory_toJson_spec__1(v___x_2650_, v___x_2651_);
v___x_2653_ = l_Lean_Json_mkObj(v___x_2652_);
lean_dec(v___x_2652_);
return v___x_2653_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f(lean_object* v_x_2725_){
_start:
{
switch(lean_ptr_tag(v_x_2725_))
{
case 10:
{
lean_object* v_data_2726_; lean_object* v_children_2727_; double v_startTime_2728_; double v___x_2729_; uint8_t v___x_2730_; 
v_data_2726_ = lean_ctor_get(v_x_2725_, 0);
v_children_2727_ = lean_ctor_get(v_x_2725_, 2);
v_startTime_2728_ = lean_ctor_get_float(v_data_2726_, sizeof(void*)*3);
v___x_2729_ = lean_float_of_bits(0ULL);
v___x_2730_ = lean_float_beq(v_startTime_2728_, v___x_2729_);
if (v___x_2730_ == 0)
{
lean_object* v___x_2731_; lean_object* v___x_2732_; 
v___x_2731_ = lean_box_float(v_startTime_2728_);
v___x_2732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2732_, 0, v___x_2731_);
return v___x_2732_;
}
else
{
lean_object* v___x_2733_; lean_object* v___x_2734_; size_t v_sz_2735_; size_t v___x_2736_; lean_object* v___x_2737_; lean_object* v_fst_2738_; 
v___x_2733_ = lean_box(0);
v___x_2734_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f_spec__0___closed__0));
v_sz_2735_ = lean_array_size(v_children_2727_);
v___x_2736_ = ((size_t)0ULL);
v___x_2737_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f_spec__0(v_children_2727_, v_sz_2735_, v___x_2736_, v___x_2734_);
v_fst_2738_ = lean_ctor_get(v___x_2737_, 0);
lean_inc(v_fst_2738_);
lean_dec_ref(v___x_2737_);
if (!lean_is_scalar(v_fst_2738_))
{
lean_object* v_val_2739_; 
v_val_2739_ = lean_ctor_get(v_fst_2738_, 0);
lean_inc(v_val_2739_);
lean_dec_ref_known(v_fst_2738_, 1);
if (lean_obj_tag(v_val_2739_) == 1)
{
return v_val_2739_;
}
else
{
lean_dec(v_val_2739_);
return v___x_2733_;
}
}
else
{
return v___x_2733_;
}
}
}
case 4:
{
lean_object* v_a_2740_; 
v_a_2740_ = lean_ctor_get(v_x_2725_, 1);
v_x_2725_ = v_a_2740_;
goto _start;
}
default: 
{
lean_object* v___x_2742_; 
v___x_2742_ = lean_box(0);
return v___x_2742_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f_spec__0(lean_object* v_as_2743_, size_t v_sz_2744_, size_t v_i_2745_, lean_object* v_b_2746_){
_start:
{
uint8_t v___x_2747_; 
v___x_2747_ = lean_usize_dec_lt(v_i_2745_, v_sz_2744_);
if (v___x_2747_ == 0)
{
lean_inc_ref(v_b_2746_);
return v_b_2746_;
}
else
{
lean_object* v___x_2748_; lean_object* v_a_2749_; lean_object* v___x_2750_; 
v___x_2748_ = lean_box(0);
v_a_2749_ = lean_array_uget_borrowed(v_as_2743_, v_i_2745_);
v___x_2750_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f(v_a_2749_);
if (!lean_is_scalar(v___x_2750_))
{
lean_object* v___x_2755_; lean_object* v___x_2756_; 
v___x_2755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2755_, 0, v___x_2750_);
v___x_2756_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2756_, 0, v___x_2755_);
lean_ctor_set(v___x_2756_, 1, v___x_2748_);
return v___x_2756_;
}
else
{
lean_object* v___x_2751_; size_t v___x_2752_; size_t v___x_2753_; 
v___x_2751_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f_spec__0___closed__0));
v___x_2752_ = ((size_t)1ULL);
v___x_2753_ = lean_usize_add(v_i_2745_, v___x_2752_);
v_i_2745_ = v___x_2753_;
v_b_2746_ = v___x_2751_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f_spec__0___boxed(lean_object* v_as_2757_, lean_object* v_sz_2758_, lean_object* v_i_2759_, lean_object* v_b_2760_){
_start:
{
size_t v_sz_boxed_2761_; size_t v_i_boxed_2762_; lean_object* v_res_2763_; 
v_sz_boxed_2761_ = lean_unbox_usize(v_sz_2758_);
lean_dec(v_sz_2758_);
v_i_boxed_2762_ = lean_unbox_usize(v_i_2759_);
lean_dec(v_i_2759_);
v_res_2763_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f_spec__0(v_as_2757_, v_sz_boxed_2761_, v_i_boxed_2762_, v_b_2760_);
lean_dec_ref(v_b_2760_);
lean_dec_ref(v_as_2757_);
return v_res_2763_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f___boxed(lean_object* v_x_2764_){
_start:
{
lean_object* v_res_2765_; 
v_res_2765_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f(v_x_2764_);
lean_dec_ref(v_x_2764_);
return v_res_2765_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7___redArg(lean_object* v_a_2766_, lean_object* v_x_2767_){
_start:
{
if (!lean_is_scalar(v_x_2767_))
{
lean_object* v_key_2769_; lean_object* v_value_2770_; lean_object* v_tail_2771_; uint8_t v___x_2772_; 
v_key_2769_ = lean_ctor_get(v_x_2767_, 0);
v_value_2770_ = lean_ctor_get(v_x_2767_, 1);
v_tail_2771_ = lean_ctor_get(v_x_2767_, 2);
v___x_2772_ = lean_nat_dec_eq(v_key_2769_, v_a_2766_);
if (v___x_2772_ == 0)
{
v_x_2767_ = v_tail_2771_;
goto _start;
}
else
{
lean_object* v___x_2774_; 
lean_inc(v_value_2770_);
v___x_2774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2774_, 0, v_value_2770_);
return v___x_2774_;
}
}
else
{
lean_object* v___x_2768_; 
v___x_2768_ = lean_box(0);
return v___x_2768_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7___redArg___boxed(lean_object* v_a_2775_, lean_object* v_x_2776_){
_start:
{
lean_object* v_res_2777_; 
v_res_2777_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7___redArg(v_a_2775_, v_x_2776_);
lean_dec(v_x_2776_);
lean_dec(v_a_2775_);
return v_res_2777_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3___redArg(lean_object* v_m_2778_, lean_object* v_a_2779_){
_start:
{
lean_object* v_buckets_2780_; lean_object* v___x_2781_; uint64_t v___x_2782_; uint64_t v___x_2783_; uint64_t v___x_2784_; uint64_t v_fold_2785_; uint64_t v___x_2786_; uint64_t v___x_2787_; uint64_t v___x_2788_; size_t v___x_2789_; size_t v___x_2790_; size_t v___x_2791_; size_t v___x_2792_; size_t v___x_2793_; lean_object* v___x_2794_; lean_object* v___x_2795_; 
v_buckets_2780_ = lean_ctor_get(v_m_2778_, 1);
v___x_2781_ = lean_array_get_size(v_buckets_2780_);
v___x_2782_ = lean_uint64_of_nat(v_a_2779_);
v___x_2783_ = 32ULL;
v___x_2784_ = lean_uint64_shift_right(v___x_2782_, v___x_2783_);
v_fold_2785_ = lean_uint64_xor(v___x_2782_, v___x_2784_);
v___x_2786_ = 16ULL;
v___x_2787_ = lean_uint64_shift_right(v_fold_2785_, v___x_2786_);
v___x_2788_ = lean_uint64_xor(v_fold_2785_, v___x_2787_);
v___x_2789_ = lean_uint64_to_usize(v___x_2788_);
v___x_2790_ = lean_usize_of_nat(v___x_2781_);
v___x_2791_ = ((size_t)1ULL);
v___x_2792_ = lean_usize_sub(v___x_2790_, v___x_2791_);
v___x_2793_ = lean_usize_land(v___x_2789_, v___x_2792_);
v___x_2794_ = lean_array_uget_borrowed(v_buckets_2780_, v___x_2793_);
v___x_2795_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7___redArg(v_a_2779_, v___x_2794_);
return v___x_2795_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3___redArg___boxed(lean_object* v_m_2796_, lean_object* v_a_2797_){
_start:
{
lean_object* v_res_2798_; 
v_res_2798_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3___redArg(v_m_2796_, v_a_2797_);
lean_dec(v_a_2797_);
lean_dec_ref(v_m_2796_);
return v_res_2798_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__5(lean_object* v___x_2799_, lean_object* v_as_2800_, lean_object* v_j_2801_){
_start:
{
lean_object* v___x_2802_; uint8_t v___x_2803_; 
v___x_2802_ = lean_array_get_size(v_as_2800_);
v___x_2803_ = lean_nat_dec_lt(v_j_2801_, v___x_2802_);
if (v___x_2803_ == 0)
{
lean_object* v___x_2804_; 
lean_dec(v_j_2801_);
v___x_2804_ = lean_box(0);
return v___x_2804_;
}
else
{
lean_object* v___x_2805_; lean_object* v_name_2806_; uint8_t v___x_2807_; 
v___x_2805_ = lean_array_fget_borrowed(v_as_2800_, v_j_2801_);
v_name_2806_ = lean_ctor_get(v___x_2805_, 0);
v___x_2807_ = l_Lean_Name_isPrefixOf(v_name_2806_, v___x_2799_);
if (v___x_2807_ == 0)
{
lean_object* v___x_2808_; lean_object* v___x_2809_; 
v___x_2808_ = lean_unsigned_to_nat(1u);
v___x_2809_ = lean_nat_add(v_j_2801_, v___x_2808_);
lean_dec(v_j_2801_);
v_j_2801_ = v___x_2809_;
goto _start;
}
else
{
lean_object* v___x_2811_; 
v___x_2811_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2811_, 0, v_j_2801_);
return v___x_2811_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__5___boxed(lean_object* v___x_2812_, lean_object* v_as_2813_, lean_object* v_j_2814_){
_start:
{
lean_object* v_res_2815_; 
v_res_2815_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__5(v___x_2812_, v_as_2813_, v_j_2814_);
lean_dec_ref(v_as_2813_);
lean_dec(v___x_2812_);
return v_res_2815_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1_spec__2(lean_object* v_x_2816_, lean_object* v_x_2817_){
_start:
{
if (!lean_is_scalar(v_x_2816_))
{
if (!lean_is_scalar(v_x_2817_))
{
lean_object* v_val_2821_; lean_object* v_val_2822_; uint8_t v___x_2823_; 
v_val_2821_ = lean_ctor_get(v_x_2816_, 0);
v_val_2822_ = lean_ctor_get(v_x_2817_, 0);
v___x_2823_ = lean_nat_dec_eq(v_val_2821_, v_val_2822_);
return v___x_2823_;
}
else
{
uint8_t v___x_2820_; 
v___x_2820_ = 0;
return v___x_2820_;
}
}
else
{
if (!lean_is_scalar(v_x_2817_))
{
uint8_t v___x_2819_; 
v___x_2819_ = 0;
return v___x_2819_;
}
else
{
uint8_t v___x_2818_; 
v___x_2818_ = 1;
return v___x_2818_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1_spec__2___boxed(lean_object* v_x_2824_, lean_object* v_x_2825_){
_start:
{
uint8_t v_res_2826_; lean_object* v_r_2827_; 
v_res_2826_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1_spec__2(v_x_2824_, v_x_2825_);
lean_dec(v_x_2825_);
lean_dec(v_x_2824_);
v_r_2827_ = lean_box(v_res_2826_);
return v_r_2827_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__5___redArg(lean_object* v_a_2828_, lean_object* v_b_2829_, lean_object* v_x_2830_){
_start:
{
if (!lean_is_scalar(v_x_2830_))
{
lean_object* v_key_2831_; lean_object* v_value_2832_; lean_object* v_tail_2833_; lean_object* v___x_2835_; uint8_t v_isShared_2836_; uint8_t v_isSharedCheck_2849_; 
v_key_2831_ = lean_ctor_get(v_x_2830_, 0);
v_value_2832_ = lean_ctor_get(v_x_2830_, 1);
v_tail_2833_ = lean_ctor_get(v_x_2830_, 2);
v_isSharedCheck_2849_ = !lean_is_exclusive(v_x_2830_);
if (v_isSharedCheck_2849_ == 0)
{
v___x_2835_ = v_x_2830_;
v_isShared_2836_ = v_isSharedCheck_2849_;
goto v_resetjp_2834_;
}
else
{
lean_inc(v_tail_2833_);
lean_inc(v_value_2832_);
lean_inc(v_key_2831_);
lean_dec(v_x_2830_);
v___x_2835_ = lean_box(0);
v_isShared_2836_ = v_isSharedCheck_2849_;
goto v_resetjp_2834_;
}
v_resetjp_2834_:
{
lean_object* v_fst_2842_; lean_object* v_snd_2843_; lean_object* v_fst_2844_; lean_object* v_snd_2845_; uint8_t v___x_2846_; 
v_fst_2842_ = lean_ctor_get(v_key_2831_, 0);
v_snd_2843_ = lean_ctor_get(v_key_2831_, 1);
v_fst_2844_ = lean_ctor_get(v_a_2828_, 0);
v_snd_2845_ = lean_ctor_get(v_a_2828_, 1);
v___x_2846_ = lean_nat_dec_eq(v_fst_2842_, v_fst_2844_);
if (v___x_2846_ == 0)
{
goto v___jp_2837_;
}
else
{
uint8_t v___x_2847_; 
v___x_2847_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1_spec__2(v_snd_2843_, v_snd_2845_);
if (v___x_2847_ == 0)
{
goto v___jp_2837_;
}
else
{
lean_object* v___x_2848_; 
lean_del_object(v___x_2835_);
lean_dec(v_value_2832_);
lean_dec(v_key_2831_);
v___x_2848_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2848_, 0, v_a_2828_);
lean_ctor_set(v___x_2848_, 1, v_b_2829_);
lean_ctor_set(v___x_2848_, 2, v_tail_2833_);
return v___x_2848_;
}
}
v___jp_2837_:
{
lean_object* v___x_2838_; lean_object* v___x_2840_; 
v___x_2838_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__5___redArg(v_a_2828_, v_b_2829_, v_tail_2833_);
if (v_isShared_2836_ == 0)
{
lean_ctor_set(v___x_2835_, 2, v___x_2838_);
v___x_2840_ = v___x_2835_;
goto v_reusejp_2839_;
}
else
{
lean_object* v_reuseFailAlloc_2841_; 
v_reuseFailAlloc_2841_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2841_, 0, v_key_2831_);
lean_ctor_set(v_reuseFailAlloc_2841_, 1, v_value_2832_);
lean_ctor_set(v_reuseFailAlloc_2841_, 2, v___x_2838_);
v___x_2840_ = v_reuseFailAlloc_2841_;
goto v_reusejp_2839_;
}
v_reusejp_2839_:
{
return v___x_2840_;
}
}
}
}
else
{
lean_dec(v_b_2829_);
lean_dec_ref(v_a_2828_);
return v_x_2830_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6_spec__12___redArg(lean_object* v_x_2850_, lean_object* v_x_2851_){
_start:
{
if (!lean_is_scalar(v_x_2851_))
{
lean_object* v_key_2852_; lean_object* v_value_2853_; lean_object* v_tail_2854_; lean_object* v___x_2856_; uint8_t v_isShared_2857_; uint8_t v_isSharedCheck_2887_; 
v_key_2852_ = lean_ctor_get(v_x_2851_, 0);
v_value_2853_ = lean_ctor_get(v_x_2851_, 1);
v_tail_2854_ = lean_ctor_get(v_x_2851_, 2);
v_isSharedCheck_2887_ = !lean_is_exclusive(v_x_2851_);
if (v_isSharedCheck_2887_ == 0)
{
v___x_2856_ = v_x_2851_;
v_isShared_2857_ = v_isSharedCheck_2887_;
goto v_resetjp_2855_;
}
else
{
lean_inc(v_tail_2854_);
lean_inc(v_value_2853_);
lean_inc(v_key_2852_);
lean_dec(v_x_2851_);
v___x_2856_ = lean_box(0);
v_isShared_2857_ = v_isSharedCheck_2887_;
goto v_resetjp_2855_;
}
v_resetjp_2855_:
{
lean_object* v_fst_2858_; lean_object* v_snd_2859_; lean_object* v___x_2860_; uint64_t v___x_2861_; uint64_t v___y_2863_; 
v_fst_2858_ = lean_ctor_get(v_key_2852_, 0);
v_snd_2859_ = lean_ctor_get(v_key_2852_, 1);
v___x_2860_ = lean_array_get_size(v_x_2850_);
v___x_2861_ = lean_uint64_of_nat(v_fst_2858_);
if (!lean_is_scalar(v_snd_2859_))
{
lean_object* v_val_2883_; uint64_t v___x_2884_; uint64_t v___x_2885_; uint64_t v___x_2886_; 
v_val_2883_ = lean_ctor_get(v_snd_2859_, 0);
v___x_2884_ = lean_uint64_of_nat(v_val_2883_);
v___x_2885_ = 13ULL;
v___x_2886_ = lean_uint64_mix_hash(v___x_2884_, v___x_2885_);
v___y_2863_ = v___x_2886_;
goto v___jp_2862_;
}
else
{
uint64_t v___x_2882_; 
v___x_2882_ = 11ULL;
v___y_2863_ = v___x_2882_;
goto v___jp_2862_;
}
v___jp_2862_:
{
uint64_t v___x_2864_; uint64_t v___x_2865_; uint64_t v___x_2866_; uint64_t v_fold_2867_; uint64_t v___x_2868_; uint64_t v___x_2869_; uint64_t v___x_2870_; size_t v___x_2871_; size_t v___x_2872_; size_t v___x_2873_; size_t v___x_2874_; size_t v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2878_; 
v___x_2864_ = lean_uint64_mix_hash(v___x_2861_, v___y_2863_);
v___x_2865_ = 32ULL;
v___x_2866_ = lean_uint64_shift_right(v___x_2864_, v___x_2865_);
v_fold_2867_ = lean_uint64_xor(v___x_2864_, v___x_2866_);
v___x_2868_ = 16ULL;
v___x_2869_ = lean_uint64_shift_right(v_fold_2867_, v___x_2868_);
v___x_2870_ = lean_uint64_xor(v_fold_2867_, v___x_2869_);
v___x_2871_ = lean_uint64_to_usize(v___x_2870_);
v___x_2872_ = lean_usize_of_nat(v___x_2860_);
v___x_2873_ = ((size_t)1ULL);
v___x_2874_ = lean_usize_sub(v___x_2872_, v___x_2873_);
v___x_2875_ = lean_usize_land(v___x_2871_, v___x_2874_);
v___x_2876_ = lean_array_uget_borrowed(v_x_2850_, v___x_2875_);
lean_inc(v___x_2876_);
if (v_isShared_2857_ == 0)
{
lean_ctor_set(v___x_2856_, 2, v___x_2876_);
v___x_2878_ = v___x_2856_;
goto v_reusejp_2877_;
}
else
{
lean_object* v_reuseFailAlloc_2881_; 
v_reuseFailAlloc_2881_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2881_, 0, v_key_2852_);
lean_ctor_set(v_reuseFailAlloc_2881_, 1, v_value_2853_);
lean_ctor_set(v_reuseFailAlloc_2881_, 2, v___x_2876_);
v___x_2878_ = v_reuseFailAlloc_2881_;
goto v_reusejp_2877_;
}
v_reusejp_2877_:
{
lean_object* v___x_2879_; 
v___x_2879_ = lean_array_uset(v_x_2850_, v___x_2875_, v___x_2878_);
v_x_2850_ = v___x_2879_;
v_x_2851_ = v_tail_2854_;
goto _start;
}
}
}
}
else
{
return v_x_2850_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6___redArg(lean_object* v_i_2888_, lean_object* v_source_2889_, lean_object* v_target_2890_){
_start:
{
lean_object* v___x_2891_; uint8_t v___x_2892_; 
v___x_2891_ = lean_array_get_size(v_source_2889_);
v___x_2892_ = lean_nat_dec_lt(v_i_2888_, v___x_2891_);
if (v___x_2892_ == 0)
{
lean_dec_ref(v_source_2889_);
lean_dec(v_i_2888_);
return v_target_2890_;
}
else
{
lean_object* v_xs_2893_; lean_object* v_es_2894_; lean_object* v___x_2895_; lean_object* v_source_2896_; lean_object* v_target_2897_; lean_object* v___x_2898_; lean_object* v___x_2899_; 
v_xs_2893_ = lean_ensure_exclusive_array(v_source_2889_);
v_es_2894_ = lean_array_fget_borrowed(v_xs_2893_, v_i_2888_);
v___x_2895_ = lean_box(0);
v_source_2896_ = lean_array_fset_exclusive_no_dec(v_xs_2893_, v_i_2888_, v___x_2895_);
v_target_2897_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6_spec__12___redArg(v_target_2890_, v_es_2894_);
v___x_2898_ = lean_unsigned_to_nat(1u);
v___x_2899_ = lean_nat_add(v_i_2888_, v___x_2898_);
lean_dec(v_i_2888_);
v_i_2888_ = v___x_2899_;
v_source_2889_ = v_source_2896_;
v_target_2890_ = v_target_2897_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4___redArg(lean_object* v_data_2901_){
_start:
{
lean_object* v___x_2902_; lean_object* v___x_2903_; lean_object* v_nbuckets_2904_; lean_object* v___x_2905_; lean_object* v___x_2906_; lean_object* v___x_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; 
v___x_2902_ = lean_array_get_size(v_data_2901_);
v___x_2903_ = lean_unsigned_to_nat(2u);
v_nbuckets_2904_ = lean_nat_mul(v___x_2902_, v___x_2903_);
v___x_2905_ = lean_unsigned_to_nat(0u);
v___x_2906_ = lean_box(0);
v___x_2907_ = lean_mk_array(v_nbuckets_2904_, v___x_2906_);
v___x_2908_ = lean_array_propagate_mark(v_data_2901_, v___x_2907_);
v___x_2909_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6___redArg(v___x_2905_, v_data_2901_, v___x_2908_);
return v___x_2909_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3___redArg(lean_object* v_a_2910_, lean_object* v_x_2911_){
_start:
{
if (!lean_is_scalar(v_x_2911_))
{
lean_object* v_key_2913_; lean_object* v_tail_2914_; lean_object* v_fst_2915_; lean_object* v_snd_2916_; lean_object* v_fst_2917_; lean_object* v_snd_2918_; uint8_t v___x_2919_; 
v_key_2913_ = lean_ctor_get(v_x_2911_, 0);
v_tail_2914_ = lean_ctor_get(v_x_2911_, 2);
v_fst_2915_ = lean_ctor_get(v_key_2913_, 0);
v_snd_2916_ = lean_ctor_get(v_key_2913_, 1);
v_fst_2917_ = lean_ctor_get(v_a_2910_, 0);
v_snd_2918_ = lean_ctor_get(v_a_2910_, 1);
v___x_2919_ = lean_nat_dec_eq(v_fst_2915_, v_fst_2917_);
if (v___x_2919_ == 0)
{
v_x_2911_ = v_tail_2914_;
goto _start;
}
else
{
uint8_t v___x_2921_; 
v___x_2921_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1_spec__2(v_snd_2916_, v_snd_2918_);
if (v___x_2921_ == 0)
{
v_x_2911_ = v_tail_2914_;
goto _start;
}
else
{
return v___x_2921_;
}
}
}
else
{
uint8_t v___x_2912_; 
v___x_2912_ = 0;
return v___x_2912_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3___redArg___boxed(lean_object* v_a_2923_, lean_object* v_x_2924_){
_start:
{
uint8_t v_res_2925_; lean_object* v_r_2926_; 
v_res_2925_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3___redArg(v_a_2923_, v_x_2924_);
lean_dec(v_x_2924_);
lean_dec_ref(v_a_2923_);
v_r_2926_ = lean_box(v_res_2925_);
return v_r_2926_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2___redArg(lean_object* v_m_2927_, lean_object* v_a_2928_, lean_object* v_b_2929_){
_start:
{
lean_object* v_size_2930_; lean_object* v_buckets_2931_; lean_object* v___x_2933_; uint8_t v_isShared_2934_; uint8_t v_isSharedCheck_2984_; 
v_size_2930_ = lean_ctor_get(v_m_2927_, 0);
v_buckets_2931_ = lean_ctor_get(v_m_2927_, 1);
v_isSharedCheck_2984_ = !lean_is_exclusive(v_m_2927_);
if (v_isSharedCheck_2984_ == 0)
{
v___x_2933_ = v_m_2927_;
v_isShared_2934_ = v_isSharedCheck_2984_;
goto v_resetjp_2932_;
}
else
{
lean_inc(v_buckets_2931_);
lean_inc(v_size_2930_);
lean_dec(v_m_2927_);
v___x_2933_ = lean_box(0);
v_isShared_2934_ = v_isSharedCheck_2984_;
goto v_resetjp_2932_;
}
v_resetjp_2932_:
{
lean_object* v_fst_2935_; lean_object* v_snd_2936_; lean_object* v___x_2937_; uint64_t v___x_2938_; uint64_t v___y_2940_; 
v_fst_2935_ = lean_ctor_get(v_a_2928_, 0);
v_snd_2936_ = lean_ctor_get(v_a_2928_, 1);
v___x_2937_ = lean_array_get_size(v_buckets_2931_);
v___x_2938_ = lean_uint64_of_nat(v_fst_2935_);
if (!lean_is_scalar(v_snd_2936_))
{
lean_object* v_val_2980_; uint64_t v___x_2981_; uint64_t v___x_2982_; uint64_t v___x_2983_; 
v_val_2980_ = lean_ctor_get(v_snd_2936_, 0);
v___x_2981_ = lean_uint64_of_nat(v_val_2980_);
v___x_2982_ = 13ULL;
v___x_2983_ = lean_uint64_mix_hash(v___x_2981_, v___x_2982_);
v___y_2940_ = v___x_2983_;
goto v___jp_2939_;
}
else
{
uint64_t v___x_2979_; 
v___x_2979_ = 11ULL;
v___y_2940_ = v___x_2979_;
goto v___jp_2939_;
}
v___jp_2939_:
{
uint64_t v___x_2941_; uint64_t v___x_2942_; uint64_t v___x_2943_; uint64_t v_fold_2944_; uint64_t v___x_2945_; uint64_t v___x_2946_; uint64_t v___x_2947_; size_t v___x_2948_; size_t v___x_2949_; size_t v___x_2950_; size_t v___x_2951_; size_t v___x_2952_; lean_object* v_bkt_2953_; uint8_t v___x_2954_; 
v___x_2941_ = lean_uint64_mix_hash(v___x_2938_, v___y_2940_);
v___x_2942_ = 32ULL;
v___x_2943_ = lean_uint64_shift_right(v___x_2941_, v___x_2942_);
v_fold_2944_ = lean_uint64_xor(v___x_2941_, v___x_2943_);
v___x_2945_ = 16ULL;
v___x_2946_ = lean_uint64_shift_right(v_fold_2944_, v___x_2945_);
v___x_2947_ = lean_uint64_xor(v_fold_2944_, v___x_2946_);
v___x_2948_ = lean_uint64_to_usize(v___x_2947_);
v___x_2949_ = lean_usize_of_nat(v___x_2937_);
v___x_2950_ = ((size_t)1ULL);
v___x_2951_ = lean_usize_sub(v___x_2949_, v___x_2950_);
v___x_2952_ = lean_usize_land(v___x_2948_, v___x_2951_);
v_bkt_2953_ = lean_array_uget_borrowed(v_buckets_2931_, v___x_2952_);
v___x_2954_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3___redArg(v_a_2928_, v_bkt_2953_);
if (v___x_2954_ == 0)
{
lean_object* v___x_2955_; lean_object* v_size_x27_2956_; lean_object* v___x_2957_; lean_object* v_buckets_x27_2958_; lean_object* v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; lean_object* v___x_2962_; lean_object* v___x_2963_; uint8_t v___x_2964_; 
v___x_2955_ = lean_unsigned_to_nat(1u);
v_size_x27_2956_ = lean_nat_add(v_size_2930_, v___x_2955_);
lean_dec(v_size_2930_);
lean_inc(v_bkt_2953_);
v___x_2957_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2957_, 0, v_a_2928_);
lean_ctor_set(v___x_2957_, 1, v_b_2929_);
lean_ctor_set(v___x_2957_, 2, v_bkt_2953_);
v_buckets_x27_2958_ = lean_array_uset(v_buckets_2931_, v___x_2952_, v___x_2957_);
v___x_2959_ = lean_unsigned_to_nat(4u);
v___x_2960_ = lean_nat_mul(v_size_x27_2956_, v___x_2959_);
v___x_2961_ = lean_unsigned_to_nat(3u);
v___x_2962_ = lean_nat_div(v___x_2960_, v___x_2961_);
lean_dec(v___x_2960_);
v___x_2963_ = lean_array_get_size(v_buckets_x27_2958_);
v___x_2964_ = lean_nat_dec_le(v___x_2962_, v___x_2963_);
lean_dec(v___x_2962_);
if (v___x_2964_ == 0)
{
lean_object* v_val_2965_; lean_object* v___x_2967_; 
v_val_2965_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4___redArg(v_buckets_x27_2958_);
if (v_isShared_2934_ == 0)
{
lean_ctor_set(v___x_2933_, 1, v_val_2965_);
lean_ctor_set(v___x_2933_, 0, v_size_x27_2956_);
v___x_2967_ = v___x_2933_;
goto v_reusejp_2966_;
}
else
{
lean_object* v_reuseFailAlloc_2968_; 
v_reuseFailAlloc_2968_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2968_, 0, v_size_x27_2956_);
lean_ctor_set(v_reuseFailAlloc_2968_, 1, v_val_2965_);
v___x_2967_ = v_reuseFailAlloc_2968_;
goto v_reusejp_2966_;
}
v_reusejp_2966_:
{
return v___x_2967_;
}
}
else
{
lean_object* v___x_2970_; 
if (v_isShared_2934_ == 0)
{
lean_ctor_set(v___x_2933_, 1, v_buckets_x27_2958_);
lean_ctor_set(v___x_2933_, 0, v_size_x27_2956_);
v___x_2970_ = v___x_2933_;
goto v_reusejp_2969_;
}
else
{
lean_object* v_reuseFailAlloc_2971_; 
v_reuseFailAlloc_2971_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2971_, 0, v_size_x27_2956_);
lean_ctor_set(v_reuseFailAlloc_2971_, 1, v_buckets_x27_2958_);
v___x_2970_ = v_reuseFailAlloc_2971_;
goto v_reusejp_2969_;
}
v_reusejp_2969_:
{
return v___x_2970_;
}
}
}
else
{
lean_object* v___x_2972_; lean_object* v_buckets_x27_2973_; lean_object* v___x_2974_; lean_object* v___x_2975_; lean_object* v___x_2977_; 
lean_inc(v_bkt_2953_);
v___x_2972_ = lean_box(0);
v_buckets_x27_2973_ = lean_array_uset(v_buckets_2931_, v___x_2952_, v___x_2972_);
v___x_2974_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__5___redArg(v_a_2928_, v_b_2929_, v_bkt_2953_);
v___x_2975_ = lean_array_uset(v_buckets_x27_2973_, v___x_2952_, v___x_2974_);
if (v_isShared_2934_ == 0)
{
lean_ctor_set(v___x_2933_, 1, v___x_2975_);
v___x_2977_ = v___x_2933_;
goto v_reusejp_2976_;
}
else
{
lean_object* v_reuseFailAlloc_2978_; 
v_reuseFailAlloc_2978_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2978_, 0, v_size_2930_);
lean_ctor_set(v_reuseFailAlloc_2978_, 1, v___x_2975_);
v___x_2977_ = v_reuseFailAlloc_2978_;
goto v_reusejp_2976_;
}
v_reusejp_2976_:
{
return v___x_2977_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14___redArg(lean_object* v_a_2985_, lean_object* v_x_2986_){
_start:
{
if (!lean_is_scalar(v_x_2986_))
{
lean_object* v_key_2988_; lean_object* v_value_2989_; lean_object* v_tail_2990_; uint8_t v___x_2991_; 
v_key_2988_ = lean_ctor_get(v_x_2986_, 0);
v_value_2989_ = lean_ctor_get(v_x_2986_, 1);
v_tail_2990_ = lean_ctor_get(v_x_2986_, 2);
v___x_2991_ = lean_string_dec_eq(v_key_2988_, v_a_2985_);
if (v___x_2991_ == 0)
{
v_x_2986_ = v_tail_2990_;
goto _start;
}
else
{
lean_object* v___x_2993_; 
lean_inc(v_value_2989_);
v___x_2993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2993_, 0, v_value_2989_);
return v___x_2993_;
}
}
else
{
lean_object* v___x_2987_; 
v___x_2987_ = lean_box(0);
return v___x_2987_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14___redArg___boxed(lean_object* v_a_2994_, lean_object* v_x_2995_){
_start:
{
lean_object* v_res_2996_; 
v_res_2996_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14___redArg(v_a_2994_, v_x_2995_);
lean_dec(v_x_2995_);
lean_dec_ref(v_a_2994_);
return v_res_2996_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6___redArg(lean_object* v_m_2997_, lean_object* v_a_2998_){
_start:
{
lean_object* v_buckets_2999_; lean_object* v___x_3000_; uint64_t v___x_3001_; uint64_t v___x_3002_; uint64_t v___x_3003_; uint64_t v_fold_3004_; uint64_t v___x_3005_; uint64_t v___x_3006_; uint64_t v___x_3007_; size_t v___x_3008_; size_t v___x_3009_; size_t v___x_3010_; size_t v___x_3011_; size_t v___x_3012_; lean_object* v___x_3013_; lean_object* v___x_3014_; 
v_buckets_2999_ = lean_ctor_get(v_m_2997_, 1);
v___x_3000_ = lean_array_get_size(v_buckets_2999_);
v___x_3001_ = lean_string_hash(v_a_2998_);
v___x_3002_ = 32ULL;
v___x_3003_ = lean_uint64_shift_right(v___x_3001_, v___x_3002_);
v_fold_3004_ = lean_uint64_xor(v___x_3001_, v___x_3003_);
v___x_3005_ = 16ULL;
v___x_3006_ = lean_uint64_shift_right(v_fold_3004_, v___x_3005_);
v___x_3007_ = lean_uint64_xor(v_fold_3004_, v___x_3006_);
v___x_3008_ = lean_uint64_to_usize(v___x_3007_);
v___x_3009_ = lean_usize_of_nat(v___x_3000_);
v___x_3010_ = ((size_t)1ULL);
v___x_3011_ = lean_usize_sub(v___x_3009_, v___x_3010_);
v___x_3012_ = lean_usize_land(v___x_3008_, v___x_3011_);
v___x_3013_ = lean_array_uget_borrowed(v_buckets_2999_, v___x_3012_);
v___x_3014_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14___redArg(v_a_2998_, v___x_3013_);
return v___x_3014_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6___redArg___boxed(lean_object* v_m_3015_, lean_object* v_a_3016_){
_start:
{
lean_object* v_res_3017_; 
v_res_3017_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6___redArg(v_m_3015_, v_a_3016_);
lean_dec_ref(v_a_3016_);
lean_dec_ref(v_m_3015_);
return v_res_3017_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1___redArg(lean_object* v_a_3018_, lean_object* v_x_3019_){
_start:
{
if (!lean_is_scalar(v_x_3019_))
{
lean_object* v_key_3021_; lean_object* v_value_3022_; lean_object* v_tail_3023_; lean_object* v_fst_3024_; lean_object* v_snd_3025_; lean_object* v_fst_3026_; lean_object* v_snd_3027_; uint8_t v___x_3028_; 
v_key_3021_ = lean_ctor_get(v_x_3019_, 0);
v_value_3022_ = lean_ctor_get(v_x_3019_, 1);
v_tail_3023_ = lean_ctor_get(v_x_3019_, 2);
v_fst_3024_ = lean_ctor_get(v_key_3021_, 0);
v_snd_3025_ = lean_ctor_get(v_key_3021_, 1);
v_fst_3026_ = lean_ctor_get(v_a_3018_, 0);
v_snd_3027_ = lean_ctor_get(v_a_3018_, 1);
v___x_3028_ = lean_nat_dec_eq(v_fst_3024_, v_fst_3026_);
if (v___x_3028_ == 0)
{
v_x_3019_ = v_tail_3023_;
goto _start;
}
else
{
uint8_t v___x_3030_; 
v___x_3030_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1_spec__2(v_snd_3025_, v_snd_3027_);
if (v___x_3030_ == 0)
{
v_x_3019_ = v_tail_3023_;
goto _start;
}
else
{
lean_object* v___x_3032_; 
lean_inc(v_value_3022_);
v___x_3032_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3032_, 0, v_value_3022_);
return v___x_3032_;
}
}
}
else
{
lean_object* v___x_3020_; 
v___x_3020_ = lean_box(0);
return v___x_3020_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1___redArg___boxed(lean_object* v_a_3033_, lean_object* v_x_3034_){
_start:
{
lean_object* v_res_3035_; 
v_res_3035_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1___redArg(v_a_3033_, v_x_3034_);
lean_dec(v_x_3034_);
lean_dec_ref(v_a_3033_);
return v_res_3035_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1___redArg(lean_object* v_m_3036_, lean_object* v_a_3037_){
_start:
{
lean_object* v_buckets_3038_; lean_object* v_fst_3039_; lean_object* v_snd_3040_; lean_object* v___x_3041_; uint64_t v___x_3042_; uint64_t v___y_3044_; 
v_buckets_3038_ = lean_ctor_get(v_m_3036_, 1);
v_fst_3039_ = lean_ctor_get(v_a_3037_, 0);
v_snd_3040_ = lean_ctor_get(v_a_3037_, 1);
v___x_3041_ = lean_array_get_size(v_buckets_3038_);
v___x_3042_ = lean_uint64_of_nat(v_fst_3039_);
if (!lean_is_scalar(v_snd_3040_))
{
lean_object* v_val_3060_; uint64_t v___x_3061_; uint64_t v___x_3062_; uint64_t v___x_3063_; 
v_val_3060_ = lean_ctor_get(v_snd_3040_, 0);
v___x_3061_ = lean_uint64_of_nat(v_val_3060_);
v___x_3062_ = 13ULL;
v___x_3063_ = lean_uint64_mix_hash(v___x_3061_, v___x_3062_);
v___y_3044_ = v___x_3063_;
goto v___jp_3043_;
}
else
{
uint64_t v___x_3059_; 
v___x_3059_ = 11ULL;
v___y_3044_ = v___x_3059_;
goto v___jp_3043_;
}
v___jp_3043_:
{
uint64_t v___x_3045_; uint64_t v___x_3046_; uint64_t v___x_3047_; uint64_t v_fold_3048_; uint64_t v___x_3049_; uint64_t v___x_3050_; uint64_t v___x_3051_; size_t v___x_3052_; size_t v___x_3053_; size_t v___x_3054_; size_t v___x_3055_; size_t v___x_3056_; lean_object* v___x_3057_; lean_object* v___x_3058_; 
v___x_3045_ = lean_uint64_mix_hash(v___x_3042_, v___y_3044_);
v___x_3046_ = 32ULL;
v___x_3047_ = lean_uint64_shift_right(v___x_3045_, v___x_3046_);
v_fold_3048_ = lean_uint64_xor(v___x_3045_, v___x_3047_);
v___x_3049_ = 16ULL;
v___x_3050_ = lean_uint64_shift_right(v_fold_3048_, v___x_3049_);
v___x_3051_ = lean_uint64_xor(v_fold_3048_, v___x_3050_);
v___x_3052_ = lean_uint64_to_usize(v___x_3051_);
v___x_3053_ = lean_usize_of_nat(v___x_3041_);
v___x_3054_ = ((size_t)1ULL);
v___x_3055_ = lean_usize_sub(v___x_3053_, v___x_3054_);
v___x_3056_ = lean_usize_land(v___x_3052_, v___x_3055_);
v___x_3057_ = lean_array_uget_borrowed(v_buckets_3038_, v___x_3056_);
v___x_3058_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1___redArg(v_a_3037_, v___x_3057_);
return v___x_3058_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1___redArg___boxed(lean_object* v_m_3064_, lean_object* v_a_3065_){
_start:
{
lean_object* v_res_3066_; 
v_res_3066_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1___redArg(v_m_3064_, v_a_3065_);
lean_dec_ref(v_a_3065_);
lean_dec_ref(v_m_3064_);
return v_res_3066_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16___redArg(lean_object* v_a_3067_, lean_object* v_x_3068_){
_start:
{
if (!lean_is_scalar(v_x_3068_))
{
lean_object* v_key_3070_; lean_object* v_tail_3071_; uint8_t v___x_3072_; 
v_key_3070_ = lean_ctor_get(v_x_3068_, 0);
v_tail_3071_ = lean_ctor_get(v_x_3068_, 2);
v___x_3072_ = lean_string_dec_eq(v_key_3070_, v_a_3067_);
if (v___x_3072_ == 0)
{
v_x_3068_ = v_tail_3071_;
goto _start;
}
else
{
return v___x_3072_;
}
}
else
{
uint8_t v___x_3069_; 
v___x_3069_ = 0;
return v___x_3069_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16___redArg___boxed(lean_object* v_a_3074_, lean_object* v_x_3075_){
_start:
{
uint8_t v_res_3076_; lean_object* v_r_3077_; 
v_res_3076_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16___redArg(v_a_3074_, v_x_3075_);
lean_dec(v_x_3075_);
lean_dec_ref(v_a_3074_);
v_r_3077_ = lean_box(v_res_3076_);
return v_r_3077_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__18___redArg(lean_object* v_a_3078_, lean_object* v_b_3079_, lean_object* v_x_3080_){
_start:
{
if (!lean_is_scalar(v_x_3080_))
{
lean_object* v_key_3081_; lean_object* v_value_3082_; lean_object* v_tail_3083_; lean_object* v___x_3085_; uint8_t v_isShared_3086_; uint8_t v_isSharedCheck_3095_; 
v_key_3081_ = lean_ctor_get(v_x_3080_, 0);
v_value_3082_ = lean_ctor_get(v_x_3080_, 1);
v_tail_3083_ = lean_ctor_get(v_x_3080_, 2);
v_isSharedCheck_3095_ = !lean_is_exclusive(v_x_3080_);
if (v_isSharedCheck_3095_ == 0)
{
v___x_3085_ = v_x_3080_;
v_isShared_3086_ = v_isSharedCheck_3095_;
goto v_resetjp_3084_;
}
else
{
lean_inc(v_tail_3083_);
lean_inc(v_value_3082_);
lean_inc(v_key_3081_);
lean_dec(v_x_3080_);
v___x_3085_ = lean_box(0);
v_isShared_3086_ = v_isSharedCheck_3095_;
goto v_resetjp_3084_;
}
v_resetjp_3084_:
{
uint8_t v___x_3087_; 
v___x_3087_ = lean_string_dec_eq(v_key_3081_, v_a_3078_);
if (v___x_3087_ == 0)
{
lean_object* v___x_3088_; lean_object* v___x_3090_; 
v___x_3088_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__18___redArg(v_a_3078_, v_b_3079_, v_tail_3083_);
if (v_isShared_3086_ == 0)
{
lean_ctor_set(v___x_3085_, 2, v___x_3088_);
v___x_3090_ = v___x_3085_;
goto v_reusejp_3089_;
}
else
{
lean_object* v_reuseFailAlloc_3091_; 
v_reuseFailAlloc_3091_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3091_, 0, v_key_3081_);
lean_ctor_set(v_reuseFailAlloc_3091_, 1, v_value_3082_);
lean_ctor_set(v_reuseFailAlloc_3091_, 2, v___x_3088_);
v___x_3090_ = v_reuseFailAlloc_3091_;
goto v_reusejp_3089_;
}
v_reusejp_3089_:
{
return v___x_3090_;
}
}
else
{
lean_object* v___x_3093_; 
lean_dec(v_value_3082_);
lean_dec(v_key_3081_);
if (v_isShared_3086_ == 0)
{
lean_ctor_set(v___x_3085_, 1, v_b_3079_);
lean_ctor_set(v___x_3085_, 0, v_a_3078_);
v___x_3093_ = v___x_3085_;
goto v_reusejp_3092_;
}
else
{
lean_object* v_reuseFailAlloc_3094_; 
v_reuseFailAlloc_3094_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3094_, 0, v_a_3078_);
lean_ctor_set(v_reuseFailAlloc_3094_, 1, v_b_3079_);
lean_ctor_set(v_reuseFailAlloc_3094_, 2, v_tail_3083_);
v___x_3093_ = v_reuseFailAlloc_3094_;
goto v_reusejp_3092_;
}
v_reusejp_3092_:
{
return v___x_3093_;
}
}
}
}
else
{
lean_dec(v_b_3079_);
lean_dec_ref(v_a_3078_);
return v_x_3080_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21_spec__24___redArg(lean_object* v_x_3096_, lean_object* v_x_3097_){
_start:
{
if (!lean_is_scalar(v_x_3097_))
{
lean_object* v_key_3098_; lean_object* v_value_3099_; lean_object* v_tail_3100_; lean_object* v___x_3102_; uint8_t v_isShared_3103_; uint8_t v_isSharedCheck_3123_; 
v_key_3098_ = lean_ctor_get(v_x_3097_, 0);
v_value_3099_ = lean_ctor_get(v_x_3097_, 1);
v_tail_3100_ = lean_ctor_get(v_x_3097_, 2);
v_isSharedCheck_3123_ = !lean_is_exclusive(v_x_3097_);
if (v_isSharedCheck_3123_ == 0)
{
v___x_3102_ = v_x_3097_;
v_isShared_3103_ = v_isSharedCheck_3123_;
goto v_resetjp_3101_;
}
else
{
lean_inc(v_tail_3100_);
lean_inc(v_value_3099_);
lean_inc(v_key_3098_);
lean_dec(v_x_3097_);
v___x_3102_ = lean_box(0);
v_isShared_3103_ = v_isSharedCheck_3123_;
goto v_resetjp_3101_;
}
v_resetjp_3101_:
{
lean_object* v___x_3104_; uint64_t v___x_3105_; uint64_t v___x_3106_; uint64_t v___x_3107_; uint64_t v_fold_3108_; uint64_t v___x_3109_; uint64_t v___x_3110_; uint64_t v___x_3111_; size_t v___x_3112_; size_t v___x_3113_; size_t v___x_3114_; size_t v___x_3115_; size_t v___x_3116_; lean_object* v___x_3117_; lean_object* v___x_3119_; 
v___x_3104_ = lean_array_get_size(v_x_3096_);
v___x_3105_ = lean_string_hash(v_key_3098_);
v___x_3106_ = 32ULL;
v___x_3107_ = lean_uint64_shift_right(v___x_3105_, v___x_3106_);
v_fold_3108_ = lean_uint64_xor(v___x_3105_, v___x_3107_);
v___x_3109_ = 16ULL;
v___x_3110_ = lean_uint64_shift_right(v_fold_3108_, v___x_3109_);
v___x_3111_ = lean_uint64_xor(v_fold_3108_, v___x_3110_);
v___x_3112_ = lean_uint64_to_usize(v___x_3111_);
v___x_3113_ = lean_usize_of_nat(v___x_3104_);
v___x_3114_ = ((size_t)1ULL);
v___x_3115_ = lean_usize_sub(v___x_3113_, v___x_3114_);
v___x_3116_ = lean_usize_land(v___x_3112_, v___x_3115_);
v___x_3117_ = lean_array_uget_borrowed(v_x_3096_, v___x_3116_);
lean_inc(v___x_3117_);
if (v_isShared_3103_ == 0)
{
lean_ctor_set(v___x_3102_, 2, v___x_3117_);
v___x_3119_ = v___x_3102_;
goto v_reusejp_3118_;
}
else
{
lean_object* v_reuseFailAlloc_3122_; 
v_reuseFailAlloc_3122_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3122_, 0, v_key_3098_);
lean_ctor_set(v_reuseFailAlloc_3122_, 1, v_value_3099_);
lean_ctor_set(v_reuseFailAlloc_3122_, 2, v___x_3117_);
v___x_3119_ = v_reuseFailAlloc_3122_;
goto v_reusejp_3118_;
}
v_reusejp_3118_:
{
lean_object* v___x_3120_; 
v___x_3120_ = lean_array_uset(v_x_3096_, v___x_3116_, v___x_3119_);
v_x_3096_ = v___x_3120_;
v_x_3097_ = v_tail_3100_;
goto _start;
}
}
}
else
{
return v_x_3096_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21___redArg(lean_object* v_i_3124_, lean_object* v_source_3125_, lean_object* v_target_3126_){
_start:
{
lean_object* v___x_3127_; uint8_t v___x_3128_; 
v___x_3127_ = lean_array_get_size(v_source_3125_);
v___x_3128_ = lean_nat_dec_lt(v_i_3124_, v___x_3127_);
if (v___x_3128_ == 0)
{
lean_dec_ref(v_source_3125_);
lean_dec(v_i_3124_);
return v_target_3126_;
}
else
{
lean_object* v_xs_3129_; lean_object* v_es_3130_; lean_object* v___x_3131_; lean_object* v_source_3132_; lean_object* v_target_3133_; lean_object* v___x_3134_; lean_object* v___x_3135_; 
v_xs_3129_ = lean_ensure_exclusive_array(v_source_3125_);
v_es_3130_ = lean_array_fget_borrowed(v_xs_3129_, v_i_3124_);
v___x_3131_ = lean_box(0);
v_source_3132_ = lean_array_fset_exclusive_no_dec(v_xs_3129_, v_i_3124_, v___x_3131_);
v_target_3133_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21_spec__24___redArg(v_target_3126_, v_es_3130_);
v___x_3134_ = lean_unsigned_to_nat(1u);
v___x_3135_ = lean_nat_add(v_i_3124_, v___x_3134_);
lean_dec(v_i_3124_);
v_i_3124_ = v___x_3135_;
v_source_3125_ = v_source_3132_;
v_target_3126_ = v_target_3133_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17___redArg(lean_object* v_data_3137_){
_start:
{
lean_object* v___x_3138_; lean_object* v___x_3139_; lean_object* v_nbuckets_3140_; lean_object* v___x_3141_; lean_object* v___x_3142_; lean_object* v___x_3143_; lean_object* v___x_3144_; lean_object* v___x_3145_; 
v___x_3138_ = lean_array_get_size(v_data_3137_);
v___x_3139_ = lean_unsigned_to_nat(2u);
v_nbuckets_3140_ = lean_nat_mul(v___x_3138_, v___x_3139_);
v___x_3141_ = lean_unsigned_to_nat(0u);
v___x_3142_ = lean_box(0);
v___x_3143_ = lean_mk_array(v_nbuckets_3140_, v___x_3142_);
v___x_3144_ = lean_array_propagate_mark(v_data_3137_, v___x_3143_);
v___x_3145_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21___redArg(v___x_3141_, v_data_3137_, v___x_3144_);
return v___x_3145_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7___redArg(lean_object* v_m_3146_, lean_object* v_a_3147_, lean_object* v_b_3148_){
_start:
{
lean_object* v_size_3149_; lean_object* v_buckets_3150_; lean_object* v___x_3152_; uint8_t v_isShared_3153_; uint8_t v_isSharedCheck_3193_; 
v_size_3149_ = lean_ctor_get(v_m_3146_, 0);
v_buckets_3150_ = lean_ctor_get(v_m_3146_, 1);
v_isSharedCheck_3193_ = !lean_is_exclusive(v_m_3146_);
if (v_isSharedCheck_3193_ == 0)
{
v___x_3152_ = v_m_3146_;
v_isShared_3153_ = v_isSharedCheck_3193_;
goto v_resetjp_3151_;
}
else
{
lean_inc(v_buckets_3150_);
lean_inc(v_size_3149_);
lean_dec(v_m_3146_);
v___x_3152_ = lean_box(0);
v_isShared_3153_ = v_isSharedCheck_3193_;
goto v_resetjp_3151_;
}
v_resetjp_3151_:
{
lean_object* v___x_3154_; uint64_t v___x_3155_; uint64_t v___x_3156_; uint64_t v___x_3157_; uint64_t v_fold_3158_; uint64_t v___x_3159_; uint64_t v___x_3160_; uint64_t v___x_3161_; size_t v___x_3162_; size_t v___x_3163_; size_t v___x_3164_; size_t v___x_3165_; size_t v___x_3166_; lean_object* v_bkt_3167_; uint8_t v___x_3168_; 
v___x_3154_ = lean_array_get_size(v_buckets_3150_);
v___x_3155_ = lean_string_hash(v_a_3147_);
v___x_3156_ = 32ULL;
v___x_3157_ = lean_uint64_shift_right(v___x_3155_, v___x_3156_);
v_fold_3158_ = lean_uint64_xor(v___x_3155_, v___x_3157_);
v___x_3159_ = 16ULL;
v___x_3160_ = lean_uint64_shift_right(v_fold_3158_, v___x_3159_);
v___x_3161_ = lean_uint64_xor(v_fold_3158_, v___x_3160_);
v___x_3162_ = lean_uint64_to_usize(v___x_3161_);
v___x_3163_ = lean_usize_of_nat(v___x_3154_);
v___x_3164_ = ((size_t)1ULL);
v___x_3165_ = lean_usize_sub(v___x_3163_, v___x_3164_);
v___x_3166_ = lean_usize_land(v___x_3162_, v___x_3165_);
v_bkt_3167_ = lean_array_uget_borrowed(v_buckets_3150_, v___x_3166_);
v___x_3168_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16___redArg(v_a_3147_, v_bkt_3167_);
if (v___x_3168_ == 0)
{
lean_object* v___x_3169_; lean_object* v_size_x27_3170_; lean_object* v___x_3171_; lean_object* v_buckets_x27_3172_; lean_object* v___x_3173_; lean_object* v___x_3174_; lean_object* v___x_3175_; lean_object* v___x_3176_; lean_object* v___x_3177_; uint8_t v___x_3178_; 
v___x_3169_ = lean_unsigned_to_nat(1u);
v_size_x27_3170_ = lean_nat_add(v_size_3149_, v___x_3169_);
lean_dec(v_size_3149_);
lean_inc(v_bkt_3167_);
v___x_3171_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3171_, 0, v_a_3147_);
lean_ctor_set(v___x_3171_, 1, v_b_3148_);
lean_ctor_set(v___x_3171_, 2, v_bkt_3167_);
v_buckets_x27_3172_ = lean_array_uset(v_buckets_3150_, v___x_3166_, v___x_3171_);
v___x_3173_ = lean_unsigned_to_nat(4u);
v___x_3174_ = lean_nat_mul(v_size_x27_3170_, v___x_3173_);
v___x_3175_ = lean_unsigned_to_nat(3u);
v___x_3176_ = lean_nat_div(v___x_3174_, v___x_3175_);
lean_dec(v___x_3174_);
v___x_3177_ = lean_array_get_size(v_buckets_x27_3172_);
v___x_3178_ = lean_nat_dec_le(v___x_3176_, v___x_3177_);
lean_dec(v___x_3176_);
if (v___x_3178_ == 0)
{
lean_object* v_val_3179_; lean_object* v___x_3181_; 
v_val_3179_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17___redArg(v_buckets_x27_3172_);
if (v_isShared_3153_ == 0)
{
lean_ctor_set(v___x_3152_, 1, v_val_3179_);
lean_ctor_set(v___x_3152_, 0, v_size_x27_3170_);
v___x_3181_ = v___x_3152_;
goto v_reusejp_3180_;
}
else
{
lean_object* v_reuseFailAlloc_3182_; 
v_reuseFailAlloc_3182_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3182_, 0, v_size_x27_3170_);
lean_ctor_set(v_reuseFailAlloc_3182_, 1, v_val_3179_);
v___x_3181_ = v_reuseFailAlloc_3182_;
goto v_reusejp_3180_;
}
v_reusejp_3180_:
{
return v___x_3181_;
}
}
else
{
lean_object* v___x_3184_; 
if (v_isShared_3153_ == 0)
{
lean_ctor_set(v___x_3152_, 1, v_buckets_x27_3172_);
lean_ctor_set(v___x_3152_, 0, v_size_x27_3170_);
v___x_3184_ = v___x_3152_;
goto v_reusejp_3183_;
}
else
{
lean_object* v_reuseFailAlloc_3185_; 
v_reuseFailAlloc_3185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3185_, 0, v_size_x27_3170_);
lean_ctor_set(v_reuseFailAlloc_3185_, 1, v_buckets_x27_3172_);
v___x_3184_ = v_reuseFailAlloc_3185_;
goto v_reusejp_3183_;
}
v_reusejp_3183_:
{
return v___x_3184_;
}
}
}
else
{
lean_object* v___x_3186_; lean_object* v_buckets_x27_3187_; lean_object* v___x_3188_; lean_object* v___x_3189_; lean_object* v___x_3191_; 
lean_inc(v_bkt_3167_);
v___x_3186_ = lean_box(0);
v_buckets_x27_3187_ = lean_array_uset(v_buckets_3150_, v___x_3166_, v___x_3186_);
v___x_3188_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__18___redArg(v_a_3147_, v_b_3148_, v_bkt_3167_);
v___x_3189_ = lean_array_uset(v_buckets_x27_3187_, v___x_3166_, v___x_3188_);
if (v_isShared_3153_ == 0)
{
lean_ctor_set(v___x_3152_, 1, v___x_3189_);
v___x_3191_ = v___x_3152_;
goto v_reusejp_3190_;
}
else
{
lean_object* v_reuseFailAlloc_3192_; 
v_reuseFailAlloc_3192_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3192_, 0, v_size_3149_);
lean_ctor_set(v_reuseFailAlloc_3192_, 1, v___x_3189_);
v___x_3191_ = v_reuseFailAlloc_3192_;
goto v_reusejp_3190_;
}
v_reusejp_3190_:
{
return v___x_3191_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13_spec__18___redArg(lean_object* v_x_3194_, lean_object* v_x_3195_){
_start:
{
if (!lean_is_scalar(v_x_3195_))
{
lean_object* v_key_3196_; lean_object* v_value_3197_; lean_object* v_tail_3198_; lean_object* v___x_3200_; uint8_t v_isShared_3201_; uint8_t v_isSharedCheck_3221_; 
v_key_3196_ = lean_ctor_get(v_x_3195_, 0);
v_value_3197_ = lean_ctor_get(v_x_3195_, 1);
v_tail_3198_ = lean_ctor_get(v_x_3195_, 2);
v_isSharedCheck_3221_ = !lean_is_exclusive(v_x_3195_);
if (v_isSharedCheck_3221_ == 0)
{
v___x_3200_ = v_x_3195_;
v_isShared_3201_ = v_isSharedCheck_3221_;
goto v_resetjp_3199_;
}
else
{
lean_inc(v_tail_3198_);
lean_inc(v_value_3197_);
lean_inc(v_key_3196_);
lean_dec(v_x_3195_);
v___x_3200_ = lean_box(0);
v_isShared_3201_ = v_isSharedCheck_3221_;
goto v_resetjp_3199_;
}
v_resetjp_3199_:
{
lean_object* v___x_3202_; uint64_t v___x_3203_; uint64_t v___x_3204_; uint64_t v___x_3205_; uint64_t v_fold_3206_; uint64_t v___x_3207_; uint64_t v___x_3208_; uint64_t v___x_3209_; size_t v___x_3210_; size_t v___x_3211_; size_t v___x_3212_; size_t v___x_3213_; size_t v___x_3214_; lean_object* v___x_3215_; lean_object* v___x_3217_; 
v___x_3202_ = lean_array_get_size(v_x_3194_);
v___x_3203_ = lean_uint64_of_nat(v_key_3196_);
v___x_3204_ = 32ULL;
v___x_3205_ = lean_uint64_shift_right(v___x_3203_, v___x_3204_);
v_fold_3206_ = lean_uint64_xor(v___x_3203_, v___x_3205_);
v___x_3207_ = 16ULL;
v___x_3208_ = lean_uint64_shift_right(v_fold_3206_, v___x_3207_);
v___x_3209_ = lean_uint64_xor(v_fold_3206_, v___x_3208_);
v___x_3210_ = lean_uint64_to_usize(v___x_3209_);
v___x_3211_ = lean_usize_of_nat(v___x_3202_);
v___x_3212_ = ((size_t)1ULL);
v___x_3213_ = lean_usize_sub(v___x_3211_, v___x_3212_);
v___x_3214_ = lean_usize_land(v___x_3210_, v___x_3213_);
v___x_3215_ = lean_array_uget_borrowed(v_x_3194_, v___x_3214_);
lean_inc(v___x_3215_);
if (v_isShared_3201_ == 0)
{
lean_ctor_set(v___x_3200_, 2, v___x_3215_);
v___x_3217_ = v___x_3200_;
goto v_reusejp_3216_;
}
else
{
lean_object* v_reuseFailAlloc_3220_; 
v_reuseFailAlloc_3220_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3220_, 0, v_key_3196_);
lean_ctor_set(v_reuseFailAlloc_3220_, 1, v_value_3197_);
lean_ctor_set(v_reuseFailAlloc_3220_, 2, v___x_3215_);
v___x_3217_ = v_reuseFailAlloc_3220_;
goto v_reusejp_3216_;
}
v_reusejp_3216_:
{
lean_object* v___x_3218_; 
v___x_3218_ = lean_array_uset(v_x_3194_, v___x_3214_, v___x_3217_);
v_x_3194_ = v___x_3218_;
v_x_3195_ = v_tail_3198_;
goto _start;
}
}
}
else
{
return v_x_3194_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13___redArg(lean_object* v_i_3222_, lean_object* v_source_3223_, lean_object* v_target_3224_){
_start:
{
lean_object* v___x_3225_; uint8_t v___x_3226_; 
v___x_3225_ = lean_array_get_size(v_source_3223_);
v___x_3226_ = lean_nat_dec_lt(v_i_3222_, v___x_3225_);
if (v___x_3226_ == 0)
{
lean_dec_ref(v_source_3223_);
lean_dec(v_i_3222_);
return v_target_3224_;
}
else
{
lean_object* v_xs_3227_; lean_object* v_es_3228_; lean_object* v___x_3229_; lean_object* v_source_3230_; lean_object* v_target_3231_; lean_object* v___x_3232_; lean_object* v___x_3233_; 
v_xs_3227_ = lean_ensure_exclusive_array(v_source_3223_);
v_es_3228_ = lean_array_fget_borrowed(v_xs_3227_, v_i_3222_);
v___x_3229_ = lean_box(0);
v_source_3230_ = lean_array_fset_exclusive_no_dec(v_xs_3227_, v_i_3222_, v___x_3229_);
v_target_3231_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13_spec__18___redArg(v_target_3224_, v_es_3228_);
v___x_3232_ = lean_unsigned_to_nat(1u);
v___x_3233_ = lean_nat_add(v_i_3222_, v___x_3232_);
lean_dec(v_i_3222_);
v_i_3222_ = v___x_3233_;
v_source_3223_ = v_source_3230_;
v_target_3224_ = v_target_3231_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10___redArg(lean_object* v_data_3235_){
_start:
{
lean_object* v___x_3236_; lean_object* v___x_3237_; lean_object* v_nbuckets_3238_; lean_object* v___x_3239_; lean_object* v___x_3240_; lean_object* v___x_3241_; lean_object* v___x_3242_; lean_object* v___x_3243_; 
v___x_3236_ = lean_array_get_size(v_data_3235_);
v___x_3237_ = lean_unsigned_to_nat(2u);
v_nbuckets_3238_ = lean_nat_mul(v___x_3236_, v___x_3237_);
v___x_3239_ = lean_unsigned_to_nat(0u);
v___x_3240_ = lean_box(0);
v___x_3241_ = lean_mk_array(v_nbuckets_3238_, v___x_3240_);
v___x_3242_ = lean_array_propagate_mark(v_data_3235_, v___x_3241_);
v___x_3243_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13___redArg(v___x_3239_, v_data_3235_, v___x_3242_);
return v___x_3243_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9___redArg(lean_object* v_a_3244_, lean_object* v_x_3245_){
_start:
{
if (!lean_is_scalar(v_x_3245_))
{
lean_object* v_key_3247_; lean_object* v_tail_3248_; uint8_t v___x_3249_; 
v_key_3247_ = lean_ctor_get(v_x_3245_, 0);
v_tail_3248_ = lean_ctor_get(v_x_3245_, 2);
v___x_3249_ = lean_nat_dec_eq(v_key_3247_, v_a_3244_);
if (v___x_3249_ == 0)
{
v_x_3245_ = v_tail_3248_;
goto _start;
}
else
{
return v___x_3249_;
}
}
else
{
uint8_t v___x_3246_; 
v___x_3246_ = 0;
return v___x_3246_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9___redArg___boxed(lean_object* v_a_3251_, lean_object* v_x_3252_){
_start:
{
uint8_t v_res_3253_; lean_object* v_r_3254_; 
v_res_3253_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9___redArg(v_a_3251_, v_x_3252_);
lean_dec(v_x_3252_);
lean_dec(v_a_3251_);
v_r_3254_ = lean_box(v_res_3253_);
return v_r_3254_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__11___redArg(lean_object* v_a_3255_, lean_object* v_b_3256_, lean_object* v_x_3257_){
_start:
{
if (!lean_is_scalar(v_x_3257_))
{
lean_object* v_key_3258_; lean_object* v_value_3259_; lean_object* v_tail_3260_; lean_object* v___x_3262_; uint8_t v_isShared_3263_; uint8_t v_isSharedCheck_3272_; 
v_key_3258_ = lean_ctor_get(v_x_3257_, 0);
v_value_3259_ = lean_ctor_get(v_x_3257_, 1);
v_tail_3260_ = lean_ctor_get(v_x_3257_, 2);
v_isSharedCheck_3272_ = !lean_is_exclusive(v_x_3257_);
if (v_isSharedCheck_3272_ == 0)
{
v___x_3262_ = v_x_3257_;
v_isShared_3263_ = v_isSharedCheck_3272_;
goto v_resetjp_3261_;
}
else
{
lean_inc(v_tail_3260_);
lean_inc(v_value_3259_);
lean_inc(v_key_3258_);
lean_dec(v_x_3257_);
v___x_3262_ = lean_box(0);
v_isShared_3263_ = v_isSharedCheck_3272_;
goto v_resetjp_3261_;
}
v_resetjp_3261_:
{
uint8_t v___x_3264_; 
v___x_3264_ = lean_nat_dec_eq(v_key_3258_, v_a_3255_);
if (v___x_3264_ == 0)
{
lean_object* v___x_3265_; lean_object* v___x_3267_; 
v___x_3265_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__11___redArg(v_a_3255_, v_b_3256_, v_tail_3260_);
if (v_isShared_3263_ == 0)
{
lean_ctor_set(v___x_3262_, 2, v___x_3265_);
v___x_3267_ = v___x_3262_;
goto v_reusejp_3266_;
}
else
{
lean_object* v_reuseFailAlloc_3268_; 
v_reuseFailAlloc_3268_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3268_, 0, v_key_3258_);
lean_ctor_set(v_reuseFailAlloc_3268_, 1, v_value_3259_);
lean_ctor_set(v_reuseFailAlloc_3268_, 2, v___x_3265_);
v___x_3267_ = v_reuseFailAlloc_3268_;
goto v_reusejp_3266_;
}
v_reusejp_3266_:
{
return v___x_3267_;
}
}
else
{
lean_object* v___x_3270_; 
lean_dec(v_value_3259_);
lean_dec(v_key_3258_);
if (v_isShared_3263_ == 0)
{
lean_ctor_set(v___x_3262_, 1, v_b_3256_);
lean_ctor_set(v___x_3262_, 0, v_a_3255_);
v___x_3270_ = v___x_3262_;
goto v_reusejp_3269_;
}
else
{
lean_object* v_reuseFailAlloc_3271_; 
v_reuseFailAlloc_3271_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3271_, 0, v_a_3255_);
lean_ctor_set(v_reuseFailAlloc_3271_, 1, v_b_3256_);
lean_ctor_set(v_reuseFailAlloc_3271_, 2, v_tail_3260_);
v___x_3270_ = v_reuseFailAlloc_3271_;
goto v_reusejp_3269_;
}
v_reusejp_3269_:
{
return v___x_3270_;
}
}
}
}
else
{
lean_dec(v_b_3256_);
lean_dec(v_a_3255_);
return v_x_3257_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4___redArg(lean_object* v_m_3273_, lean_object* v_a_3274_, lean_object* v_b_3275_){
_start:
{
lean_object* v_size_3276_; lean_object* v_buckets_3277_; lean_object* v___x_3279_; uint8_t v_isShared_3280_; uint8_t v_isSharedCheck_3320_; 
v_size_3276_ = lean_ctor_get(v_m_3273_, 0);
v_buckets_3277_ = lean_ctor_get(v_m_3273_, 1);
v_isSharedCheck_3320_ = !lean_is_exclusive(v_m_3273_);
if (v_isSharedCheck_3320_ == 0)
{
v___x_3279_ = v_m_3273_;
v_isShared_3280_ = v_isSharedCheck_3320_;
goto v_resetjp_3278_;
}
else
{
lean_inc(v_buckets_3277_);
lean_inc(v_size_3276_);
lean_dec(v_m_3273_);
v___x_3279_ = lean_box(0);
v_isShared_3280_ = v_isSharedCheck_3320_;
goto v_resetjp_3278_;
}
v_resetjp_3278_:
{
lean_object* v___x_3281_; uint64_t v___x_3282_; uint64_t v___x_3283_; uint64_t v___x_3284_; uint64_t v_fold_3285_; uint64_t v___x_3286_; uint64_t v___x_3287_; uint64_t v___x_3288_; size_t v___x_3289_; size_t v___x_3290_; size_t v___x_3291_; size_t v___x_3292_; size_t v___x_3293_; lean_object* v_bkt_3294_; uint8_t v___x_3295_; 
v___x_3281_ = lean_array_get_size(v_buckets_3277_);
v___x_3282_ = lean_uint64_of_nat(v_a_3274_);
v___x_3283_ = 32ULL;
v___x_3284_ = lean_uint64_shift_right(v___x_3282_, v___x_3283_);
v_fold_3285_ = lean_uint64_xor(v___x_3282_, v___x_3284_);
v___x_3286_ = 16ULL;
v___x_3287_ = lean_uint64_shift_right(v_fold_3285_, v___x_3286_);
v___x_3288_ = lean_uint64_xor(v_fold_3285_, v___x_3287_);
v___x_3289_ = lean_uint64_to_usize(v___x_3288_);
v___x_3290_ = lean_usize_of_nat(v___x_3281_);
v___x_3291_ = ((size_t)1ULL);
v___x_3292_ = lean_usize_sub(v___x_3290_, v___x_3291_);
v___x_3293_ = lean_usize_land(v___x_3289_, v___x_3292_);
v_bkt_3294_ = lean_array_uget_borrowed(v_buckets_3277_, v___x_3293_);
v___x_3295_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9___redArg(v_a_3274_, v_bkt_3294_);
if (v___x_3295_ == 0)
{
lean_object* v___x_3296_; lean_object* v_size_x27_3297_; lean_object* v___x_3298_; lean_object* v_buckets_x27_3299_; lean_object* v___x_3300_; lean_object* v___x_3301_; lean_object* v___x_3302_; lean_object* v___x_3303_; lean_object* v___x_3304_; uint8_t v___x_3305_; 
v___x_3296_ = lean_unsigned_to_nat(1u);
v_size_x27_3297_ = lean_nat_add(v_size_3276_, v___x_3296_);
lean_dec(v_size_3276_);
lean_inc(v_bkt_3294_);
v___x_3298_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3298_, 0, v_a_3274_);
lean_ctor_set(v___x_3298_, 1, v_b_3275_);
lean_ctor_set(v___x_3298_, 2, v_bkt_3294_);
v_buckets_x27_3299_ = lean_array_uset(v_buckets_3277_, v___x_3293_, v___x_3298_);
v___x_3300_ = lean_unsigned_to_nat(4u);
v___x_3301_ = lean_nat_mul(v_size_x27_3297_, v___x_3300_);
v___x_3302_ = lean_unsigned_to_nat(3u);
v___x_3303_ = lean_nat_div(v___x_3301_, v___x_3302_);
lean_dec(v___x_3301_);
v___x_3304_ = lean_array_get_size(v_buckets_x27_3299_);
v___x_3305_ = lean_nat_dec_le(v___x_3303_, v___x_3304_);
lean_dec(v___x_3303_);
if (v___x_3305_ == 0)
{
lean_object* v_val_3306_; lean_object* v___x_3308_; 
v_val_3306_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10___redArg(v_buckets_x27_3299_);
if (v_isShared_3280_ == 0)
{
lean_ctor_set(v___x_3279_, 1, v_val_3306_);
lean_ctor_set(v___x_3279_, 0, v_size_x27_3297_);
v___x_3308_ = v___x_3279_;
goto v_reusejp_3307_;
}
else
{
lean_object* v_reuseFailAlloc_3309_; 
v_reuseFailAlloc_3309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3309_, 0, v_size_x27_3297_);
lean_ctor_set(v_reuseFailAlloc_3309_, 1, v_val_3306_);
v___x_3308_ = v_reuseFailAlloc_3309_;
goto v_reusejp_3307_;
}
v_reusejp_3307_:
{
return v___x_3308_;
}
}
else
{
lean_object* v___x_3311_; 
if (v_isShared_3280_ == 0)
{
lean_ctor_set(v___x_3279_, 1, v_buckets_x27_3299_);
lean_ctor_set(v___x_3279_, 0, v_size_x27_3297_);
v___x_3311_ = v___x_3279_;
goto v_reusejp_3310_;
}
else
{
lean_object* v_reuseFailAlloc_3312_; 
v_reuseFailAlloc_3312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3312_, 0, v_size_x27_3297_);
lean_ctor_set(v_reuseFailAlloc_3312_, 1, v_buckets_x27_3299_);
v___x_3311_ = v_reuseFailAlloc_3312_;
goto v_reusejp_3310_;
}
v_reusejp_3310_:
{
return v___x_3311_;
}
}
}
else
{
lean_object* v___x_3313_; lean_object* v_buckets_x27_3314_; lean_object* v___x_3315_; lean_object* v___x_3316_; lean_object* v___x_3318_; 
lean_inc(v_bkt_3294_);
v___x_3313_ = lean_box(0);
v_buckets_x27_3314_ = lean_array_uset(v_buckets_3277_, v___x_3293_, v___x_3313_);
v___x_3315_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__11___redArg(v_a_3274_, v_b_3275_, v_bkt_3294_);
v___x_3316_ = lean_array_uset(v_buckets_x27_3314_, v___x_3293_, v___x_3315_);
if (v_isShared_3280_ == 0)
{
lean_ctor_set(v___x_3279_, 1, v___x_3316_);
v___x_3318_ = v___x_3279_;
goto v_reusejp_3317_;
}
else
{
lean_object* v_reuseFailAlloc_3319_; 
v_reuseFailAlloc_3319_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3319_, 0, v_size_3276_);
lean_ctor_set(v_reuseFailAlloc_3319_, 1, v___x_3316_);
v___x_3318_ = v_reuseFailAlloc_3319_;
goto v_reusejp_3317_;
}
v_reusejp_3317_:
{
return v___x_3318_;
}
}
}
}
}
static lean_object* _init_l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__0(void){
_start:
{
lean_object* v___x_3324_; lean_object* v___x_3325_; 
v___x_3324_ = lean_unsigned_to_nat(1u);
v___x_3325_ = lean_nat_to_int(v___x_3324_);
return v___x_3325_;
}
}
static lean_object* _init_l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__1(void){
_start:
{
lean_object* v___x_3326_; lean_object* v___x_3327_; 
v___x_3326_ = lean_obj_once(&l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__0, &l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__0_once, _init_l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__0);
v___x_3327_ = lean_int_neg(v___x_3326_);
return v___x_3327_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go(uint8_t v_pp_3330_, lean_object* v_parentStackIdx_x3f_3331_, lean_object* v_ctx_x3f_3332_, lean_object* v_a_3333_, lean_object* v_a_3334_){
_start:
{
switch(lean_ptr_tag(v_a_3333_))
{
case 10:
{
lean_object* v_data_3336_; lean_object* v_msg_3337_; lean_object* v_children_3338_; lean_object* v_cls_3339_; double v_startTime_3340_; double v_stopTime_3341_; lean_object* v_tag_3342_; lean_object* v_fst_3344_; lean_object* v_toThread_3345_; lean_object* v_stringMap_3346_; lean_object* v_funcMap_3347_; lean_object* v_stackMap_3348_; double v___x_3434_; uint8_t v___x_3435_; 
v_data_3336_ = lean_ctor_get(v_a_3333_, 0);
lean_inc_ref(v_data_3336_);
v_msg_3337_ = lean_ctor_get(v_a_3333_, 1);
lean_inc_ref(v_msg_3337_);
v_children_3338_ = lean_ctor_get(v_a_3333_, 2);
lean_inc_ref(v_children_3338_);
lean_dec_ref_known(v_a_3333_, 3);
v_cls_3339_ = lean_ctor_get(v_data_3336_, 0);
lean_inc(v_cls_3339_);
v_startTime_3340_ = lean_ctor_get_float(v_data_3336_, sizeof(void*)*3);
v_stopTime_3341_ = lean_ctor_get_float(v_data_3336_, sizeof(void*)*3 + 8);
v_tag_3342_ = lean_ctor_get(v_data_3336_, 2);
lean_inc_ref(v_tag_3342_);
lean_dec_ref(v_data_3336_);
v___x_3434_ = lean_float_of_bits(0ULL);
v___x_3435_ = lean_float_beq(v_startTime_3340_, v___x_3434_);
if (v___x_3435_ == 0)
{
lean_object* v___x_3436_; lean_object* v___y_3438_; lean_object* v_fst_3439_; lean_object* v_toThread_3440_; lean_object* v_stringMap_3441_; lean_object* v_funcMap_3442_; lean_object* v_stackMap_3443_; double v_lastTime_3444_; lean_object* v___y_3488_; lean_object* v___y_3489_; lean_object* v___y_3490_; lean_object* v_fst_3547_; lean_object* v_snd_3548_; lean_object* v_funcName_3553_; lean_object* v___y_3554_; lean_object* v_funcName_3595_; lean_object* v___y_3596_; uint8_t v___x_3603_; lean_object* v_funcName_3604_; lean_object* v___x_3605_; uint8_t v___x_3606_; 
v___x_3436_ = lean_unsigned_to_nat(0u);
v___x_3603_ = 1;
lean_inc(v_cls_3339_);
v_funcName_3604_ = l_Lean_Name_toString(v_cls_3339_, v___x_3603_);
v___x_3605_ = lean_string_utf8_byte_size(v_tag_3342_);
v___x_3606_ = lean_nat_dec_eq(v___x_3605_, v___x_3436_);
if (v___x_3606_ == 0)
{
lean_object* v___x_3607_; lean_object* v___x_3608_; lean_object* v_funcName_3609_; 
v___x_3607_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_3608_ = lean_string_append(v_funcName_3604_, v___x_3607_);
v_funcName_3609_ = lean_string_append(v___x_3608_, v_tag_3342_);
lean_dec_ref(v_tag_3342_);
v_funcName_3595_ = v_funcName_3609_;
v___y_3596_ = v_a_3334_;
goto v___jp_3594_;
}
else
{
lean_dec_ref(v_tag_3342_);
v_funcName_3595_ = v_funcName_3604_;
v___y_3596_ = v_a_3334_;
goto v___jp_3594_;
}
v___jp_3437_:
{
lean_object* v___x_3445_; lean_object* v___x_3446_; 
lean_inc(v_parentStackIdx_x3f_3331_);
lean_inc(v_fst_3439_);
v___x_3445_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3445_, 0, v_fst_3439_);
lean_ctor_set(v___x_3445_, 1, v_parentStackIdx_x3f_3331_);
v___x_3446_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1___redArg(v_stackMap_3443_, v___x_3445_);
if (lean_obj_tag(v___x_3446_) == 1)
{
lean_object* v_val_3447_; 
lean_dec_ref_known(v___x_3445_, 2);
lean_dec(v_fst_3439_);
lean_dec(v___y_3438_);
lean_dec(v_parentStackIdx_x3f_3331_);
v_val_3447_ = lean_ctor_get(v___x_3446_, 0);
lean_inc(v_val_3447_);
lean_dec_ref_known(v___x_3446_, 1);
v_fst_3344_ = v_val_3447_;
v_toThread_3345_ = v_toThread_3440_;
v_stringMap_3346_ = v_stringMap_3441_;
v_funcMap_3347_ = v_funcMap_3442_;
v_stackMap_3348_ = v_stackMap_3443_;
goto v___jp_3343_;
}
else
{
lean_object* v_stackTable_3448_; lean_object* v_size_3449_; lean_object* v_name_3450_; lean_object* v_processType_3451_; uint8_t v_isMainThread_3452_; lean_object* v_samples_3453_; lean_object* v_markers_3454_; lean_object* v_frameTable_3455_; lean_object* v_resourceTable_3456_; lean_object* v_nativeSymbols_3457_; lean_object* v_stringArray_3458_; lean_object* v_funcTable_3459_; lean_object* v___x_3461_; uint8_t v_isShared_3462_; uint8_t v_isSharedCheck_3485_; 
lean_dec(v___x_3446_);
v_stackTable_3448_ = lean_ctor_get(v_toThread_3440_, 4);
lean_inc_ref(v_stackTable_3448_);
v_size_3449_ = lean_ctor_get(v_stackMap_3443_, 0);
lean_inc(v_size_3449_);
v_name_3450_ = lean_ctor_get(v_toThread_3440_, 0);
v_processType_3451_ = lean_ctor_get(v_toThread_3440_, 1);
v_isMainThread_3452_ = lean_ctor_get_uint8(v_toThread_3440_, sizeof(void*)*10);
v_samples_3453_ = lean_ctor_get(v_toThread_3440_, 2);
v_markers_3454_ = lean_ctor_get(v_toThread_3440_, 3);
v_frameTable_3455_ = lean_ctor_get(v_toThread_3440_, 5);
v_resourceTable_3456_ = lean_ctor_get(v_toThread_3440_, 6);
v_nativeSymbols_3457_ = lean_ctor_get(v_toThread_3440_, 7);
v_stringArray_3458_ = lean_ctor_get(v_toThread_3440_, 8);
v_funcTable_3459_ = lean_ctor_get(v_toThread_3440_, 9);
v_isSharedCheck_3485_ = !lean_is_exclusive(v_toThread_3440_);
if (v_isSharedCheck_3485_ == 0)
{
lean_object* v_unused_3486_; 
v_unused_3486_ = lean_ctor_get(v_toThread_3440_, 4);
lean_dec(v_unused_3486_);
v___x_3461_ = v_toThread_3440_;
v_isShared_3462_ = v_isSharedCheck_3485_;
goto v_resetjp_3460_;
}
else
{
lean_inc(v_funcTable_3459_);
lean_inc(v_stringArray_3458_);
lean_inc(v_nativeSymbols_3457_);
lean_inc(v_resourceTable_3456_);
lean_inc(v_frameTable_3455_);
lean_inc(v_markers_3454_);
lean_inc(v_samples_3453_);
lean_inc(v_processType_3451_);
lean_inc(v_name_3450_);
lean_dec(v_toThread_3440_);
v___x_3461_ = lean_box(0);
v_isShared_3462_ = v_isSharedCheck_3485_;
goto v_resetjp_3460_;
}
v_resetjp_3460_:
{
lean_object* v_frame_3463_; lean_object* v_category_3464_; lean_object* v_subcategory_3465_; lean_object* v_prefix_3466_; lean_object* v_length_3467_; lean_object* v___x_3469_; uint8_t v_isShared_3470_; uint8_t v_isSharedCheck_3484_; 
v_frame_3463_ = lean_ctor_get(v_stackTable_3448_, 0);
v_category_3464_ = lean_ctor_get(v_stackTable_3448_, 1);
v_subcategory_3465_ = lean_ctor_get(v_stackTable_3448_, 2);
v_prefix_3466_ = lean_ctor_get(v_stackTable_3448_, 3);
v_length_3467_ = lean_ctor_get(v_stackTable_3448_, 4);
v_isSharedCheck_3484_ = !lean_is_exclusive(v_stackTable_3448_);
if (v_isSharedCheck_3484_ == 0)
{
v___x_3469_ = v_stackTable_3448_;
v_isShared_3470_ = v_isSharedCheck_3484_;
goto v_resetjp_3468_;
}
else
{
lean_inc(v_length_3467_);
lean_inc(v_prefix_3466_);
lean_inc(v_subcategory_3465_);
lean_inc(v_category_3464_);
lean_inc(v_frame_3463_);
lean_dec(v_stackTable_3448_);
v___x_3469_ = lean_box(0);
v_isShared_3470_ = v_isSharedCheck_3484_;
goto v_resetjp_3468_;
}
v_resetjp_3468_:
{
lean_object* v___x_3471_; lean_object* v___x_3472_; lean_object* v___x_3473_; lean_object* v___x_3474_; lean_object* v___x_3475_; lean_object* v___x_3476_; lean_object* v___x_3478_; 
v___x_3471_ = lean_array_push(v_frame_3463_, v_fst_3439_);
v___x_3472_ = lean_array_push(v_category_3464_, v___y_3438_);
v___x_3473_ = lean_array_push(v_subcategory_3465_, v___x_3436_);
v___x_3474_ = lean_array_push(v_prefix_3466_, v_parentStackIdx_x3f_3331_);
v___x_3475_ = lean_unsigned_to_nat(1u);
v___x_3476_ = lean_nat_add(v_length_3467_, v___x_3475_);
lean_dec(v_length_3467_);
if (v_isShared_3470_ == 0)
{
lean_ctor_set(v___x_3469_, 4, v___x_3476_);
lean_ctor_set(v___x_3469_, 3, v___x_3474_);
lean_ctor_set(v___x_3469_, 2, v___x_3473_);
lean_ctor_set(v___x_3469_, 1, v___x_3472_);
lean_ctor_set(v___x_3469_, 0, v___x_3471_);
v___x_3478_ = v___x_3469_;
goto v_reusejp_3477_;
}
else
{
lean_object* v_reuseFailAlloc_3483_; 
v_reuseFailAlloc_3483_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3483_, 0, v___x_3471_);
lean_ctor_set(v_reuseFailAlloc_3483_, 1, v___x_3472_);
lean_ctor_set(v_reuseFailAlloc_3483_, 2, v___x_3473_);
lean_ctor_set(v_reuseFailAlloc_3483_, 3, v___x_3474_);
lean_ctor_set(v_reuseFailAlloc_3483_, 4, v___x_3476_);
v___x_3478_ = v_reuseFailAlloc_3483_;
goto v_reusejp_3477_;
}
v_reusejp_3477_:
{
lean_object* v___x_3480_; 
if (v_isShared_3462_ == 0)
{
lean_ctor_set(v___x_3461_, 4, v___x_3478_);
v___x_3480_ = v___x_3461_;
goto v_reusejp_3479_;
}
else
{
lean_object* v_reuseFailAlloc_3482_; 
v_reuseFailAlloc_3482_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_3482_, 0, v_name_3450_);
lean_ctor_set(v_reuseFailAlloc_3482_, 1, v_processType_3451_);
lean_ctor_set(v_reuseFailAlloc_3482_, 2, v_samples_3453_);
lean_ctor_set(v_reuseFailAlloc_3482_, 3, v_markers_3454_);
lean_ctor_set(v_reuseFailAlloc_3482_, 4, v___x_3478_);
lean_ctor_set(v_reuseFailAlloc_3482_, 5, v_frameTable_3455_);
lean_ctor_set(v_reuseFailAlloc_3482_, 6, v_resourceTable_3456_);
lean_ctor_set(v_reuseFailAlloc_3482_, 7, v_nativeSymbols_3457_);
lean_ctor_set(v_reuseFailAlloc_3482_, 8, v_stringArray_3458_);
lean_ctor_set(v_reuseFailAlloc_3482_, 9, v_funcTable_3459_);
lean_ctor_set_uint8(v_reuseFailAlloc_3482_, sizeof(void*)*10, v_isMainThread_3452_);
v___x_3480_ = v_reuseFailAlloc_3482_;
goto v_reusejp_3479_;
}
v_reusejp_3479_:
{
lean_object* v___x_3481_; 
lean_inc(v_size_3449_);
v___x_3481_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2___redArg(v_stackMap_3443_, v___x_3445_, v_size_3449_);
v_fst_3344_ = v_size_3449_;
v_toThread_3345_ = v___x_3480_;
v_stringMap_3346_ = v_stringMap_3441_;
v_funcMap_3347_ = v_funcMap_3442_;
v_stackMap_3348_ = v___x_3481_;
goto v___jp_3343_;
}
}
}
}
}
}
v___jp_3487_:
{
lean_object* v_toThread_3491_; lean_object* v_stringMap_3492_; lean_object* v_funcMap_3493_; lean_object* v_stackMap_3494_; double v_lastTime_3495_; lean_object* v___x_3496_; 
v_toThread_3491_ = lean_ctor_get(v___y_3489_, 0);
lean_inc_ref(v_toThread_3491_);
v_stringMap_3492_ = lean_ctor_get(v___y_3489_, 1);
lean_inc_ref(v_stringMap_3492_);
v_funcMap_3493_ = lean_ctor_get(v___y_3489_, 2);
lean_inc_ref(v_funcMap_3493_);
v_stackMap_3494_ = lean_ctor_get(v___y_3489_, 3);
lean_inc_ref(v_stackMap_3494_);
v_lastTime_3495_ = lean_ctor_get_float(v___y_3489_, sizeof(void*)*4);
lean_dec_ref(v___y_3489_);
v___x_3496_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3___redArg(v_funcMap_3493_, v___y_3488_);
if (lean_obj_tag(v___x_3496_) == 1)
{
lean_object* v_val_3497_; 
lean_dec(v___y_3488_);
v_val_3497_ = lean_ctor_get(v___x_3496_, 0);
lean_inc(v_val_3497_);
lean_dec_ref_known(v___x_3496_, 1);
v___y_3438_ = v___y_3490_;
v_fst_3439_ = v_val_3497_;
v_toThread_3440_ = v_toThread_3491_;
v_stringMap_3441_ = v_stringMap_3492_;
v_funcMap_3442_ = v_funcMap_3493_;
v_stackMap_3443_ = v_stackMap_3494_;
v_lastTime_3444_ = v_lastTime_3495_;
goto v___jp_3437_;
}
else
{
lean_object* v_size_3498_; lean_object* v_name_3499_; lean_object* v_processType_3500_; uint8_t v_isMainThread_3501_; lean_object* v_samples_3502_; lean_object* v_markers_3503_; lean_object* v_stackTable_3504_; lean_object* v_frameTable_3505_; lean_object* v_resourceTable_3506_; lean_object* v_nativeSymbols_3507_; lean_object* v_stringArray_3508_; lean_object* v_funcTable_3509_; lean_object* v___x_3511_; uint8_t v_isShared_3512_; uint8_t v_isSharedCheck_3545_; 
lean_dec(v___x_3496_);
v_size_3498_ = lean_ctor_get(v_funcMap_3493_, 0);
lean_inc(v_size_3498_);
v_name_3499_ = lean_ctor_get(v_toThread_3491_, 0);
v_processType_3500_ = lean_ctor_get(v_toThread_3491_, 1);
v_isMainThread_3501_ = lean_ctor_get_uint8(v_toThread_3491_, sizeof(void*)*10);
v_samples_3502_ = lean_ctor_get(v_toThread_3491_, 2);
v_markers_3503_ = lean_ctor_get(v_toThread_3491_, 3);
v_stackTable_3504_ = lean_ctor_get(v_toThread_3491_, 4);
v_frameTable_3505_ = lean_ctor_get(v_toThread_3491_, 5);
v_resourceTable_3506_ = lean_ctor_get(v_toThread_3491_, 6);
v_nativeSymbols_3507_ = lean_ctor_get(v_toThread_3491_, 7);
v_stringArray_3508_ = lean_ctor_get(v_toThread_3491_, 8);
v_funcTable_3509_ = lean_ctor_get(v_toThread_3491_, 9);
v_isSharedCheck_3545_ = !lean_is_exclusive(v_toThread_3491_);
if (v_isSharedCheck_3545_ == 0)
{
v___x_3511_ = v_toThread_3491_;
v_isShared_3512_ = v_isSharedCheck_3545_;
goto v_resetjp_3510_;
}
else
{
lean_inc(v_funcTable_3509_);
lean_inc(v_stringArray_3508_);
lean_inc(v_nativeSymbols_3507_);
lean_inc(v_resourceTable_3506_);
lean_inc(v_frameTable_3505_);
lean_inc(v_stackTable_3504_);
lean_inc(v_markers_3503_);
lean_inc(v_samples_3502_);
lean_inc(v_processType_3500_);
lean_inc(v_name_3499_);
lean_dec(v_toThread_3491_);
v___x_3511_ = lean_box(0);
v_isShared_3512_ = v_isSharedCheck_3545_;
goto v_resetjp_3510_;
}
v_resetjp_3510_:
{
lean_object* v___x_3513_; lean_object* v___x_3514_; lean_object* v___x_3515_; lean_object* v___x_3516_; lean_object* v___x_3517_; lean_object* v_name_3518_; lean_object* v_resource_3519_; lean_object* v_fileName_3520_; lean_object* v_lineNumber_3521_; lean_object* v_columnNumber_3522_; lean_object* v_length_3523_; lean_object* v___x_3525_; uint8_t v_isShared_3526_; uint8_t v_isSharedCheck_3542_; 
v___x_3513_ = lean_unsigned_to_nat(1u);
v___x_3514_ = lean_obj_once(&l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__1, &l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__1_once, _init_l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__1);
lean_inc(v___y_3490_);
v___x_3515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3515_, 0, v___y_3490_);
v___x_3516_ = lean_box(0);
lean_inc(v_size_3498_);
v___x_3517_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_3517_, 0, v___x_3514_);
lean_ctor_set(v___x_3517_, 1, v___x_3436_);
lean_ctor_set(v___x_3517_, 2, v___x_3515_);
lean_ctor_set(v___x_3517_, 3, v___x_3516_);
lean_ctor_set(v___x_3517_, 4, v_size_3498_);
lean_ctor_set(v___x_3517_, 5, v___x_3516_);
lean_ctor_set(v___x_3517_, 6, v___x_3516_);
lean_ctor_set(v___x_3517_, 7, v___x_3516_);
lean_ctor_set(v___x_3517_, 8, v___x_3516_);
lean_ctor_set(v___x_3517_, 9, v___x_3516_);
v_name_3518_ = lean_ctor_get(v_funcTable_3509_, 0);
v_resource_3519_ = lean_ctor_get(v_funcTable_3509_, 3);
v_fileName_3520_ = lean_ctor_get(v_funcTable_3509_, 4);
v_lineNumber_3521_ = lean_ctor_get(v_funcTable_3509_, 5);
v_columnNumber_3522_ = lean_ctor_get(v_funcTable_3509_, 6);
v_length_3523_ = lean_ctor_get(v_funcTable_3509_, 7);
v_isSharedCheck_3542_ = !lean_is_exclusive(v_funcTable_3509_);
if (v_isSharedCheck_3542_ == 0)
{
lean_object* v_unused_3543_; lean_object* v_unused_3544_; 
v_unused_3543_ = lean_ctor_get(v_funcTable_3509_, 2);
lean_dec(v_unused_3543_);
v_unused_3544_ = lean_ctor_get(v_funcTable_3509_, 1);
lean_dec(v_unused_3544_);
v___x_3525_ = v_funcTable_3509_;
v_isShared_3526_ = v_isSharedCheck_3542_;
goto v_resetjp_3524_;
}
else
{
lean_inc(v_length_3523_);
lean_inc(v_columnNumber_3522_);
lean_inc(v_lineNumber_3521_);
lean_inc(v_fileName_3520_);
lean_inc(v_resource_3519_);
lean_inc(v_name_3518_);
lean_dec(v_funcTable_3509_);
v___x_3525_ = lean_box(0);
v_isShared_3526_ = v_isSharedCheck_3542_;
goto v_resetjp_3524_;
}
v_resetjp_3524_:
{
lean_object* v___x_3527_; lean_object* v___x_3528_; lean_object* v___x_3529_; lean_object* v___x_3530_; lean_object* v___x_3531_; lean_object* v___x_3532_; lean_object* v___x_3533_; lean_object* v___x_3534_; lean_object* v___x_3536_; 
v___x_3527_ = l_Lean_Firefox_FrameTable_push(v_frameTable_3505_, v___x_3517_);
lean_inc(v___y_3488_);
v___x_3528_ = lean_array_push(v_name_3518_, v___y_3488_);
v___x_3529_ = ((lean_object*)(l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__2));
v___x_3530_ = lean_array_push(v_resource_3519_, v___x_3514_);
v___x_3531_ = lean_array_push(v_fileName_3520_, v___x_3516_);
v___x_3532_ = lean_array_push(v_lineNumber_3521_, v___x_3516_);
v___x_3533_ = lean_array_push(v_columnNumber_3522_, v___x_3516_);
v___x_3534_ = lean_nat_add(v_length_3523_, v___x_3513_);
lean_dec(v_length_3523_);
if (v_isShared_3526_ == 0)
{
lean_ctor_set(v___x_3525_, 7, v___x_3534_);
lean_ctor_set(v___x_3525_, 6, v___x_3533_);
lean_ctor_set(v___x_3525_, 5, v___x_3532_);
lean_ctor_set(v___x_3525_, 4, v___x_3531_);
lean_ctor_set(v___x_3525_, 3, v___x_3530_);
lean_ctor_set(v___x_3525_, 2, v___x_3529_);
lean_ctor_set(v___x_3525_, 1, v___x_3529_);
lean_ctor_set(v___x_3525_, 0, v___x_3528_);
v___x_3536_ = v___x_3525_;
goto v_reusejp_3535_;
}
else
{
lean_object* v_reuseFailAlloc_3541_; 
v_reuseFailAlloc_3541_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_3541_, 0, v___x_3528_);
lean_ctor_set(v_reuseFailAlloc_3541_, 1, v___x_3529_);
lean_ctor_set(v_reuseFailAlloc_3541_, 2, v___x_3529_);
lean_ctor_set(v_reuseFailAlloc_3541_, 3, v___x_3530_);
lean_ctor_set(v_reuseFailAlloc_3541_, 4, v___x_3531_);
lean_ctor_set(v_reuseFailAlloc_3541_, 5, v___x_3532_);
lean_ctor_set(v_reuseFailAlloc_3541_, 6, v___x_3533_);
lean_ctor_set(v_reuseFailAlloc_3541_, 7, v___x_3534_);
v___x_3536_ = v_reuseFailAlloc_3541_;
goto v_reusejp_3535_;
}
v_reusejp_3535_:
{
lean_object* v___x_3538_; 
if (v_isShared_3512_ == 0)
{
lean_ctor_set(v___x_3511_, 9, v___x_3536_);
lean_ctor_set(v___x_3511_, 5, v___x_3527_);
v___x_3538_ = v___x_3511_;
goto v_reusejp_3537_;
}
else
{
lean_object* v_reuseFailAlloc_3540_; 
v_reuseFailAlloc_3540_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_3540_, 0, v_name_3499_);
lean_ctor_set(v_reuseFailAlloc_3540_, 1, v_processType_3500_);
lean_ctor_set(v_reuseFailAlloc_3540_, 2, v_samples_3502_);
lean_ctor_set(v_reuseFailAlloc_3540_, 3, v_markers_3503_);
lean_ctor_set(v_reuseFailAlloc_3540_, 4, v_stackTable_3504_);
lean_ctor_set(v_reuseFailAlloc_3540_, 5, v___x_3527_);
lean_ctor_set(v_reuseFailAlloc_3540_, 6, v_resourceTable_3506_);
lean_ctor_set(v_reuseFailAlloc_3540_, 7, v_nativeSymbols_3507_);
lean_ctor_set(v_reuseFailAlloc_3540_, 8, v_stringArray_3508_);
lean_ctor_set(v_reuseFailAlloc_3540_, 9, v___x_3536_);
lean_ctor_set_uint8(v_reuseFailAlloc_3540_, sizeof(void*)*10, v_isMainThread_3501_);
v___x_3538_ = v_reuseFailAlloc_3540_;
goto v_reusejp_3537_;
}
v_reusejp_3537_:
{
lean_object* v___x_3539_; 
lean_inc(v_size_3498_);
v___x_3539_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4___redArg(v_funcMap_3493_, v___y_3488_, v_size_3498_);
v___y_3438_ = v___y_3490_;
v_fst_3439_ = v_size_3498_;
v_toThread_3440_ = v___x_3538_;
v_stringMap_3441_ = v_stringMap_3492_;
v_funcMap_3442_ = v___x_3539_;
v_stackMap_3443_ = v_stackMap_3494_;
v_lastTime_3444_ = v_lastTime_3495_;
goto v___jp_3437_;
}
}
}
}
}
}
v___jp_3546_:
{
lean_object* v___x_3549_; lean_object* v___x_3550_; 
v___x_3549_ = ((lean_object*)(l_Lean_Firefox_categories));
v___x_3550_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__5(v_cls_3339_, v___x_3549_, v___x_3436_);
lean_dec(v_cls_3339_);
if (!lean_is_scalar(v___x_3550_))
{
lean_object* v_val_3551_; 
v_val_3551_ = lean_ctor_get(v___x_3550_, 0);
lean_inc(v_val_3551_);
lean_dec_ref_known(v___x_3550_, 1);
v___y_3488_ = v_fst_3547_;
v___y_3489_ = v_snd_3548_;
v___y_3490_ = v_val_3551_;
goto v___jp_3487_;
}
else
{
v___y_3488_ = v_fst_3547_;
v___y_3489_ = v_snd_3548_;
v___y_3490_ = v___x_3436_;
goto v___jp_3487_;
}
}
v___jp_3552_:
{
lean_object* v_toThread_3555_; lean_object* v_stringMap_3556_; lean_object* v_funcMap_3557_; lean_object* v_stackMap_3558_; double v_lastTime_3559_; lean_object* v___x_3560_; 
v_toThread_3555_ = lean_ctor_get(v___y_3554_, 0);
lean_inc_ref(v_toThread_3555_);
v_stringMap_3556_ = lean_ctor_get(v___y_3554_, 1);
v_funcMap_3557_ = lean_ctor_get(v___y_3554_, 2);
v_stackMap_3558_ = lean_ctor_get(v___y_3554_, 3);
v_lastTime_3559_ = lean_ctor_get_float(v___y_3554_, sizeof(void*)*4);
v___x_3560_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6___redArg(v_stringMap_3556_, v_funcName_3553_);
if (lean_obj_tag(v___x_3560_) == 1)
{
lean_object* v_val_3561_; 
lean_dec_ref(v_toThread_3555_);
lean_dec_ref(v_funcName_3553_);
v_val_3561_ = lean_ctor_get(v___x_3560_, 0);
lean_inc(v_val_3561_);
lean_dec_ref_known(v___x_3560_, 1);
v_fst_3547_ = v_val_3561_;
v_snd_3548_ = v___y_3554_;
goto v___jp_3546_;
}
else
{
lean_object* v___x_3563_; uint8_t v_isShared_3564_; uint8_t v_isSharedCheck_3589_; 
lean_inc_ref(v_stackMap_3558_);
lean_inc_ref(v_funcMap_3557_);
lean_inc_ref(v_stringMap_3556_);
lean_dec(v___x_3560_);
v_isSharedCheck_3589_ = !lean_is_exclusive(v___y_3554_);
if (v_isSharedCheck_3589_ == 0)
{
lean_object* v_unused_3590_; lean_object* v_unused_3591_; lean_object* v_unused_3592_; lean_object* v_unused_3593_; 
v_unused_3590_ = lean_ctor_get(v___y_3554_, 3);
lean_dec(v_unused_3590_);
v_unused_3591_ = lean_ctor_get(v___y_3554_, 2);
lean_dec(v_unused_3591_);
v_unused_3592_ = lean_ctor_get(v___y_3554_, 1);
lean_dec(v_unused_3592_);
v_unused_3593_ = lean_ctor_get(v___y_3554_, 0);
lean_dec(v_unused_3593_);
v___x_3563_ = v___y_3554_;
v_isShared_3564_ = v_isSharedCheck_3589_;
goto v_resetjp_3562_;
}
else
{
lean_dec(v___y_3554_);
v___x_3563_ = lean_box(0);
v_isShared_3564_ = v_isSharedCheck_3589_;
goto v_resetjp_3562_;
}
v_resetjp_3562_:
{
lean_object* v_size_3565_; lean_object* v_name_3566_; lean_object* v_processType_3567_; uint8_t v_isMainThread_3568_; lean_object* v_samples_3569_; lean_object* v_markers_3570_; lean_object* v_stackTable_3571_; lean_object* v_frameTable_3572_; lean_object* v_resourceTable_3573_; lean_object* v_nativeSymbols_3574_; lean_object* v_stringArray_3575_; lean_object* v_funcTable_3576_; lean_object* v___x_3578_; uint8_t v_isShared_3579_; uint8_t v_isSharedCheck_3588_; 
v_size_3565_ = lean_ctor_get(v_stringMap_3556_, 0);
lean_inc(v_size_3565_);
v_name_3566_ = lean_ctor_get(v_toThread_3555_, 0);
v_processType_3567_ = lean_ctor_get(v_toThread_3555_, 1);
v_isMainThread_3568_ = lean_ctor_get_uint8(v_toThread_3555_, sizeof(void*)*10);
v_samples_3569_ = lean_ctor_get(v_toThread_3555_, 2);
v_markers_3570_ = lean_ctor_get(v_toThread_3555_, 3);
v_stackTable_3571_ = lean_ctor_get(v_toThread_3555_, 4);
v_frameTable_3572_ = lean_ctor_get(v_toThread_3555_, 5);
v_resourceTable_3573_ = lean_ctor_get(v_toThread_3555_, 6);
v_nativeSymbols_3574_ = lean_ctor_get(v_toThread_3555_, 7);
v_stringArray_3575_ = lean_ctor_get(v_toThread_3555_, 8);
v_funcTable_3576_ = lean_ctor_get(v_toThread_3555_, 9);
v_isSharedCheck_3588_ = !lean_is_exclusive(v_toThread_3555_);
if (v_isSharedCheck_3588_ == 0)
{
v___x_3578_ = v_toThread_3555_;
v_isShared_3579_ = v_isSharedCheck_3588_;
goto v_resetjp_3577_;
}
else
{
lean_inc(v_funcTable_3576_);
lean_inc(v_stringArray_3575_);
lean_inc(v_nativeSymbols_3574_);
lean_inc(v_resourceTable_3573_);
lean_inc(v_frameTable_3572_);
lean_inc(v_stackTable_3571_);
lean_inc(v_markers_3570_);
lean_inc(v_samples_3569_);
lean_inc(v_processType_3567_);
lean_inc(v_name_3566_);
lean_dec(v_toThread_3555_);
v___x_3578_ = lean_box(0);
v_isShared_3579_ = v_isSharedCheck_3588_;
goto v_resetjp_3577_;
}
v_resetjp_3577_:
{
lean_object* v___x_3580_; lean_object* v___x_3582_; 
lean_inc_ref(v_funcName_3553_);
v___x_3580_ = lean_array_push(v_stringArray_3575_, v_funcName_3553_);
if (v_isShared_3579_ == 0)
{
lean_ctor_set(v___x_3578_, 8, v___x_3580_);
v___x_3582_ = v___x_3578_;
goto v_reusejp_3581_;
}
else
{
lean_object* v_reuseFailAlloc_3587_; 
v_reuseFailAlloc_3587_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_3587_, 0, v_name_3566_);
lean_ctor_set(v_reuseFailAlloc_3587_, 1, v_processType_3567_);
lean_ctor_set(v_reuseFailAlloc_3587_, 2, v_samples_3569_);
lean_ctor_set(v_reuseFailAlloc_3587_, 3, v_markers_3570_);
lean_ctor_set(v_reuseFailAlloc_3587_, 4, v_stackTable_3571_);
lean_ctor_set(v_reuseFailAlloc_3587_, 5, v_frameTable_3572_);
lean_ctor_set(v_reuseFailAlloc_3587_, 6, v_resourceTable_3573_);
lean_ctor_set(v_reuseFailAlloc_3587_, 7, v_nativeSymbols_3574_);
lean_ctor_set(v_reuseFailAlloc_3587_, 8, v___x_3580_);
lean_ctor_set(v_reuseFailAlloc_3587_, 9, v_funcTable_3576_);
lean_ctor_set_uint8(v_reuseFailAlloc_3587_, sizeof(void*)*10, v_isMainThread_3568_);
v___x_3582_ = v_reuseFailAlloc_3587_;
goto v_reusejp_3581_;
}
v_reusejp_3581_:
{
lean_object* v___x_3583_; lean_object* v___x_3585_; 
lean_inc(v_size_3565_);
v___x_3583_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7___redArg(v_stringMap_3556_, v_funcName_3553_, v_size_3565_);
if (v_isShared_3564_ == 0)
{
lean_ctor_set(v___x_3563_, 1, v___x_3583_);
lean_ctor_set(v___x_3563_, 0, v___x_3582_);
v___x_3585_ = v___x_3563_;
goto v_reusejp_3584_;
}
else
{
lean_object* v_reuseFailAlloc_3586_; 
v_reuseFailAlloc_3586_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v_reuseFailAlloc_3586_, 0, v___x_3582_);
lean_ctor_set(v_reuseFailAlloc_3586_, 1, v___x_3583_);
lean_ctor_set(v_reuseFailAlloc_3586_, 2, v_funcMap_3557_);
lean_ctor_set(v_reuseFailAlloc_3586_, 3, v_stackMap_3558_);
lean_ctor_set_float(v_reuseFailAlloc_3586_, sizeof(void*)*4, v_lastTime_3559_);
v___x_3585_ = v_reuseFailAlloc_3586_;
goto v_reusejp_3584_;
}
v_reusejp_3584_:
{
v_fst_3547_ = v_size_3565_;
v_snd_3548_ = v___x_3585_;
goto v___jp_3546_;
}
}
}
}
}
}
v___jp_3594_:
{
if (v_pp_3330_ == 0)
{
lean_dec_ref(v_msg_3337_);
v_funcName_3553_ = v_funcName_3595_;
v___y_3554_ = v___y_3596_;
goto v___jp_3552_;
}
else
{
lean_object* v___x_3597_; lean_object* v___x_3598_; lean_object* v___x_3599_; lean_object* v___x_3600_; lean_object* v___x_3601_; lean_object* v___x_3602_; 
lean_inc(v_ctx_x3f_3332_);
v___x_3597_ = l_Lean_MessageData_format(v_msg_3337_, v_ctx_x3f_3332_);
v___x_3598_ = ((lean_object*)(l_Lean_Firefox_instFromJsonCategory_fromJson___closed__11));
v___x_3599_ = lean_string_append(v_funcName_3595_, v___x_3598_);
v___x_3600_ = l_Std_Format_defWidth;
v___x_3601_ = l_Std_Format_pretty(v___x_3597_, v___x_3600_, v___x_3436_, v___x_3436_);
v___x_3602_ = lean_string_append(v___x_3599_, v___x_3601_);
lean_dec_ref(v___x_3601_);
v_funcName_3553_ = v___x_3602_;
v___y_3554_ = v___y_3596_;
goto v___jp_3552_;
}
}
}
else
{
lean_object* v___x_3610_; lean_object* v___x_3611_; uint8_t v_tag_3612_; 
lean_dec_ref(v_tag_3342_);
lean_dec(v_cls_3339_);
lean_dec_ref(v_children_3338_);
lean_dec_ref(v_msg_3337_);
lean_dec(v_ctx_x3f_3332_);
lean_dec(v_parentStackIdx_x3f_3331_);
v___x_3610_ = lean_box(0);
v___x_3611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3611_, 0, v___x_3610_);
lean_ctor_set(v___x_3611_, 1, v_a_3334_);
v_tag_3612_ = 0;
struct lean_results_1 _res = {v___x_3611_, v_tag_3612_};
return _res;
}
v___jp_3343_:
{
lean_object* v___x_3349_; lean_object* v___x_3350_; size_t v_sz_3351_; size_t v___x_3352_; lean_object* v___y_3353_; uint8_t v___y_3354_; 
v___x_3349_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v___x_3349_, 0, v_toThread_3345_);
lean_ctor_set(v___x_3349_, 1, v_stringMap_3346_);
lean_ctor_set(v___x_3349_, 2, v_funcMap_3347_);
lean_ctor_set(v___x_3349_, 3, v_stackMap_3348_);
lean_ctor_set_float(v___x_3349_, sizeof(void*)*4, v_startTime_3340_);
v___x_3350_ = lean_box(0);
v_sz_3351_ = lean_array_size(v_children_3338_);
v___x_3352_ = ((size_t)0ULL);
lean_inc(v_fst_3344_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0(v_fst_3344_, v_pp_3330_, v_ctx_x3f_3332_, v_children_3338_, v_sz_3351_, v___x_3352_, v___x_3350_, v___x_3349_);
v___y_3353_ = _res.v0;
v___y_3354_ = _res.v1;
}
lean_dec_ref(v_children_3338_);
if (v___y_3354_ == 0)
{
lean_object* v_snd_3355_; lean_object* v___x_3357_; uint8_t v_isShared_3358_; uint8_t v_isSharedCheck_3432_; 
v_snd_3355_ = lean_ctor_get(v___y_3353_, 1);
v_isSharedCheck_3432_ = !lean_is_exclusive(v___y_3353_);
if (v_isSharedCheck_3432_ == 0)
{
lean_object* v_unused_3433_; 
v_unused_3433_ = lean_ctor_get(v___y_3353_, 0);
lean_dec(v_unused_3433_);
v___x_3357_ = v___y_3353_;
v_isShared_3358_ = v_isSharedCheck_3432_;
goto v_resetjp_3356_;
}
else
{
lean_inc(v_snd_3355_);
lean_dec(v___y_3353_);
v___x_3357_ = lean_box(0);
v_isShared_3358_ = v_isSharedCheck_3432_;
goto v_resetjp_3356_;
}
v_resetjp_3356_:
{
lean_object* v_toThread_3359_; lean_object* v_samples_3360_; lean_object* v_stringMap_3361_; lean_object* v_funcMap_3362_; lean_object* v_stackMap_3363_; double v_lastTime_3364_; lean_object* v___x_3366_; uint8_t v_isShared_3367_; uint8_t v_isSharedCheck_3430_; 
v_toThread_3359_ = lean_ctor_get(v_snd_3355_, 0);
lean_inc_ref(v_toThread_3359_);
v_samples_3360_ = lean_ctor_get(v_toThread_3359_, 2);
lean_inc_ref(v_samples_3360_);
v_stringMap_3361_ = lean_ctor_get(v_snd_3355_, 1);
v_funcMap_3362_ = lean_ctor_get(v_snd_3355_, 2);
v_stackMap_3363_ = lean_ctor_get(v_snd_3355_, 3);
v_lastTime_3364_ = lean_ctor_get_float(v_snd_3355_, sizeof(void*)*4);
v_isSharedCheck_3430_ = !lean_is_exclusive(v_snd_3355_);
if (v_isSharedCheck_3430_ == 0)
{
lean_object* v_unused_3431_; 
v_unused_3431_ = lean_ctor_get(v_snd_3355_, 0);
lean_dec(v_unused_3431_);
v___x_3366_ = v_snd_3355_;
v_isShared_3367_ = v_isSharedCheck_3430_;
goto v_resetjp_3365_;
}
else
{
lean_inc(v_stackMap_3363_);
lean_inc(v_funcMap_3362_);
lean_inc(v_stringMap_3361_);
lean_dec(v_snd_3355_);
v___x_3366_ = lean_box(0);
v_isShared_3367_ = v_isSharedCheck_3430_;
goto v_resetjp_3365_;
}
v_resetjp_3365_:
{
lean_object* v_name_3368_; lean_object* v_processType_3369_; uint8_t v_isMainThread_3370_; lean_object* v_markers_3371_; lean_object* v_stackTable_3372_; lean_object* v_frameTable_3373_; lean_object* v_resourceTable_3374_; lean_object* v_nativeSymbols_3375_; lean_object* v_stringArray_3376_; lean_object* v_funcTable_3377_; lean_object* v___x_3379_; uint8_t v_isShared_3380_; uint8_t v_isSharedCheck_3428_; 
v_name_3368_ = lean_ctor_get(v_toThread_3359_, 0);
v_processType_3369_ = lean_ctor_get(v_toThread_3359_, 1);
v_isMainThread_3370_ = lean_ctor_get_uint8(v_toThread_3359_, sizeof(void*)*10);
v_markers_3371_ = lean_ctor_get(v_toThread_3359_, 3);
v_stackTable_3372_ = lean_ctor_get(v_toThread_3359_, 4);
v_frameTable_3373_ = lean_ctor_get(v_toThread_3359_, 5);
v_resourceTable_3374_ = lean_ctor_get(v_toThread_3359_, 6);
v_nativeSymbols_3375_ = lean_ctor_get(v_toThread_3359_, 7);
v_stringArray_3376_ = lean_ctor_get(v_toThread_3359_, 8);
v_funcTable_3377_ = lean_ctor_get(v_toThread_3359_, 9);
v_isSharedCheck_3428_ = !lean_is_exclusive(v_toThread_3359_);
if (v_isSharedCheck_3428_ == 0)
{
lean_object* v_unused_3429_; 
v_unused_3429_ = lean_ctor_get(v_toThread_3359_, 2);
lean_dec(v_unused_3429_);
v___x_3379_ = v_toThread_3359_;
v_isShared_3380_ = v_isSharedCheck_3428_;
goto v_resetjp_3378_;
}
else
{
lean_inc(v_funcTable_3377_);
lean_inc(v_stringArray_3376_);
lean_inc(v_nativeSymbols_3375_);
lean_inc(v_resourceTable_3374_);
lean_inc(v_frameTable_3373_);
lean_inc(v_stackTable_3372_);
lean_inc(v_markers_3371_);
lean_inc(v_processType_3369_);
lean_inc(v_name_3368_);
lean_dec(v_toThread_3359_);
v___x_3379_ = lean_box(0);
v_isShared_3380_ = v_isSharedCheck_3428_;
goto v_resetjp_3378_;
}
v_resetjp_3378_:
{
lean_object* v_stack_3381_; lean_object* v_time_3382_; lean_object* v_weight_3383_; lean_object* v_threadCPUDelta_3384_; lean_object* v_length_3385_; lean_object* v___x_3387_; uint8_t v_isShared_3388_; uint8_t v_isSharedCheck_3426_; 
v_stack_3381_ = lean_ctor_get(v_samples_3360_, 0);
v_time_3382_ = lean_ctor_get(v_samples_3360_, 1);
v_weight_3383_ = lean_ctor_get(v_samples_3360_, 2);
v_threadCPUDelta_3384_ = lean_ctor_get(v_samples_3360_, 4);
v_length_3385_ = lean_ctor_get(v_samples_3360_, 5);
v_isSharedCheck_3426_ = !lean_is_exclusive(v_samples_3360_);
if (v_isSharedCheck_3426_ == 0)
{
lean_object* v_unused_3427_; 
v_unused_3427_ = lean_ctor_get(v_samples_3360_, 3);
lean_dec(v_unused_3427_);
v___x_3387_ = v_samples_3360_;
v_isShared_3388_ = v_isSharedCheck_3426_;
goto v_resetjp_3386_;
}
else
{
lean_inc(v_length_3385_);
lean_inc(v_threadCPUDelta_3384_);
lean_inc(v_weight_3383_);
lean_inc(v_time_3382_);
lean_inc(v_stack_3381_);
lean_dec(v_samples_3360_);
v___x_3387_ = lean_box(0);
v_isShared_3388_ = v_isSharedCheck_3426_;
goto v_resetjp_3386_;
}
v_resetjp_3386_:
{
lean_object* v___x_3389_; lean_object* v___x_3390_; double v___x_3391_; double v___x_3392_; lean_object* v___x_3393_; lean_object* v___x_3394_; double v___x_3395_; lean_object* v___x_3396_; lean_object* v___x_3397_; lean_object* v___x_3398_; lean_object* v___x_3399_; double v___x_3400_; double v___x_3401_; lean_object* v___x_3402_; lean_object* v___x_3403_; lean_object* v___x_3404_; lean_object* v___x_3405_; lean_object* v___x_3406_; double v___x_3407_; double v___x_3408_; lean_object* v___x_3409_; lean_object* v___x_3410_; lean_object* v___x_3411_; lean_object* v___x_3412_; lean_object* v___x_3414_; 
lean_inc(v_fst_3344_);
v___x_3389_ = lean_array_push(v_stack_3381_, v_fst_3344_);
v___x_3390_ = lean_array_push(v___x_3389_, v_fst_3344_);
v___x_3391_ = lean_float_of_bits(4652007308841189376ULL);
v___x_3392_ = lean_float_mul(v_lastTime_3364_, v___x_3391_);
v___x_3393_ = lean_box_float(v___x_3392_);
v___x_3394_ = lean_array_push(v_time_3382_, v___x_3393_);
v___x_3395_ = lean_float_mul(v_stopTime_3341_, v___x_3391_);
v___x_3396_ = lean_box_float(v___x_3395_);
v___x_3397_ = lean_array_push(v___x_3394_, v___x_3396_);
v___x_3398_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___boxed__const__1));
v___x_3399_ = lean_array_push(v_weight_3383_, v___x_3398_);
v___x_3400_ = lean_float_sub(v_stopTime_3341_, v_lastTime_3364_);
v___x_3401_ = lean_float_mul(v___x_3400_, v___x_3391_);
v___x_3402_ = lean_box_float(v___x_3401_);
v___x_3403_ = lean_array_push(v___x_3399_, v___x_3402_);
v___x_3404_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___closed__0));
v___x_3405_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___boxed__const__1));
v___x_3406_ = lean_array_push(v_threadCPUDelta_3384_, v___x_3405_);
v___x_3407_ = lean_float_of_bits(4696837146684686336ULL);
v___x_3408_ = lean_float_mul(v___x_3400_, v___x_3407_);
v___x_3409_ = lean_box_float(v___x_3408_);
v___x_3410_ = lean_array_push(v___x_3406_, v___x_3409_);
v___x_3411_ = lean_unsigned_to_nat(2u);
v___x_3412_ = lean_nat_add(v_length_3385_, v___x_3411_);
lean_dec(v_length_3385_);
if (v_isShared_3388_ == 0)
{
lean_ctor_set(v___x_3387_, 5, v___x_3412_);
lean_ctor_set(v___x_3387_, 4, v___x_3410_);
lean_ctor_set(v___x_3387_, 3, v___x_3404_);
lean_ctor_set(v___x_3387_, 2, v___x_3403_);
lean_ctor_set(v___x_3387_, 1, v___x_3397_);
lean_ctor_set(v___x_3387_, 0, v___x_3390_);
v___x_3414_ = v___x_3387_;
goto v_reusejp_3413_;
}
else
{
lean_object* v_reuseFailAlloc_3425_; 
v_reuseFailAlloc_3425_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3425_, 0, v___x_3390_);
lean_ctor_set(v_reuseFailAlloc_3425_, 1, v___x_3397_);
lean_ctor_set(v_reuseFailAlloc_3425_, 2, v___x_3403_);
lean_ctor_set(v_reuseFailAlloc_3425_, 3, v___x_3404_);
lean_ctor_set(v_reuseFailAlloc_3425_, 4, v___x_3410_);
lean_ctor_set(v_reuseFailAlloc_3425_, 5, v___x_3412_);
v___x_3414_ = v_reuseFailAlloc_3425_;
goto v_reusejp_3413_;
}
v_reusejp_3413_:
{
lean_object* v___x_3416_; 
if (v_isShared_3380_ == 0)
{
lean_ctor_set(v___x_3379_, 2, v___x_3414_);
v___x_3416_ = v___x_3379_;
goto v_reusejp_3415_;
}
else
{
lean_object* v_reuseFailAlloc_3424_; 
v_reuseFailAlloc_3424_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_3424_, 0, v_name_3368_);
lean_ctor_set(v_reuseFailAlloc_3424_, 1, v_processType_3369_);
lean_ctor_set(v_reuseFailAlloc_3424_, 2, v___x_3414_);
lean_ctor_set(v_reuseFailAlloc_3424_, 3, v_markers_3371_);
lean_ctor_set(v_reuseFailAlloc_3424_, 4, v_stackTable_3372_);
lean_ctor_set(v_reuseFailAlloc_3424_, 5, v_frameTable_3373_);
lean_ctor_set(v_reuseFailAlloc_3424_, 6, v_resourceTable_3374_);
lean_ctor_set(v_reuseFailAlloc_3424_, 7, v_nativeSymbols_3375_);
lean_ctor_set(v_reuseFailAlloc_3424_, 8, v_stringArray_3376_);
lean_ctor_set(v_reuseFailAlloc_3424_, 9, v_funcTable_3377_);
lean_ctor_set_uint8(v_reuseFailAlloc_3424_, sizeof(void*)*10, v_isMainThread_3370_);
v___x_3416_ = v_reuseFailAlloc_3424_;
goto v_reusejp_3415_;
}
v_reusejp_3415_:
{
lean_object* v___x_3418_; 
if (v_isShared_3367_ == 0)
{
lean_ctor_set(v___x_3366_, 0, v___x_3416_);
v___x_3418_ = v___x_3366_;
goto v_reusejp_3417_;
}
else
{
lean_object* v_reuseFailAlloc_3423_; 
v_reuseFailAlloc_3423_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v_reuseFailAlloc_3423_, 0, v___x_3416_);
lean_ctor_set(v_reuseFailAlloc_3423_, 1, v_stringMap_3361_);
lean_ctor_set(v_reuseFailAlloc_3423_, 2, v_funcMap_3362_);
lean_ctor_set(v_reuseFailAlloc_3423_, 3, v_stackMap_3363_);
v___x_3418_ = v_reuseFailAlloc_3423_;
goto v_reusejp_3417_;
}
v_reusejp_3417_:
{
lean_object* v___x_3420_; 
lean_ctor_set_float(v___x_3418_, sizeof(void*)*4, v_stopTime_3341_);
if (v_isShared_3358_ == 0)
{
lean_ctor_set(v___x_3357_, 1, v___x_3418_);
lean_ctor_set(v___x_3357_, 0, v___x_3350_);
v___x_3420_ = v___x_3357_;
goto v_reusejp_3419_;
}
else
{
lean_object* v_reuseFailAlloc_3422_; 
v_reuseFailAlloc_3422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3422_, 0, v___x_3350_);
lean_ctor_set(v_reuseFailAlloc_3422_, 1, v___x_3418_);
v___x_3420_ = v_reuseFailAlloc_3422_;
goto v_reusejp_3419_;
}
v_reusejp_3419_:
{
uint8_t v_tag_3421_; 
v_tag_3421_ = 0;
struct lean_results_1 _res = {v___x_3420_, v_tag_3421_};
return _res;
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
lean_dec(v_fst_3344_);
struct lean_results_1 _res = {v___y_3353_, v___y_3354_};
return _res;
}
}
}
case 4:
{
lean_object* v_a_3613_; lean_object* v_a_3614_; lean_object* v___x_3615_; 
lean_dec(v_ctx_x3f_3332_);
v_a_3613_ = lean_ctor_get(v_a_3333_, 0);
lean_inc_ref(v_a_3613_);
v_a_3614_ = lean_ctor_get(v_a_3333_, 1);
lean_inc_ref(v_a_3614_);
lean_dec_ref_known(v_a_3333_, 2);
v___x_3615_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3615_, 0, v_a_3613_);
v_ctx_x3f_3332_ = v___x_3615_;
v_a_3333_ = v_a_3614_;
goto _start;
}
default: 
{
lean_object* v___x_3618_; lean_object* v___x_3619_; uint8_t v_tag_3620_; 
lean_dec_ref(v_a_3333_);
lean_dec(v_ctx_x3f_3332_);
lean_dec(v_parentStackIdx_x3f_3331_);
v___x_3618_ = lean_box(0);
v___x_3619_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3619_, 0, v___x_3618_);
lean_ctor_set(v___x_3619_, 1, v_a_3334_);
v_tag_3620_ = 0;
struct lean_results_1 _res = {v___x_3619_, v_tag_3620_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0(lean_object* v_fst_3621_, uint8_t v_pp_3622_, lean_object* v_ctx_x3f_3623_, lean_object* v_as_3624_, size_t v_sz_3625_, size_t v_i_3626_, lean_object* v_b_3627_, lean_object* v___y_3628_){
_start:
{
lean_object* v_a_3631_; lean_object* v_snd_3632_; uint8_t v___x_3637_; 
v___x_3637_ = lean_usize_dec_lt(v_i_3626_, v_sz_3625_);
if (v___x_3637_ == 0)
{
lean_object* v___x_3638_; uint8_t v_tag_3639_; 
lean_dec(v_ctx_x3f_3623_);
lean_dec(v_fst_3621_);
v___x_3638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3638_, 0, v_b_3627_);
lean_ctor_set(v___x_3638_, 1, v___y_3628_);
v_tag_3639_ = 0;
struct lean_results_1 _res = {v___x_3638_, v_tag_3639_};
return _res;
}
else
{
lean_object* v___x_3640_; lean_object* v_a_3641_; lean_object* v___x_3642_; 
v___x_3640_ = lean_box(0);
v_a_3641_ = lean_array_uget_borrowed(v_as_3624_, v_i_3626_);
v___x_3642_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f(v_a_3641_);
if (lean_obj_tag(v___x_3642_) == 1)
{
lean_object* v_toThread_3643_; lean_object* v_samples_3644_; lean_object* v_val_3645_; lean_object* v___x_3647_; uint8_t v_isShared_3648_; uint8_t v_isSharedCheck_3724_; 
v_toThread_3643_ = lean_ctor_get(v___y_3628_, 0);
lean_inc_ref(v_toThread_3643_);
v_samples_3644_ = lean_ctor_get(v_toThread_3643_, 2);
lean_inc_ref(v_samples_3644_);
v_val_3645_ = lean_ctor_get(v___x_3642_, 0);
v_isSharedCheck_3724_ = !lean_is_exclusive(v___x_3642_);
if (v_isSharedCheck_3724_ == 0)
{
v___x_3647_ = v___x_3642_;
v_isShared_3648_ = v_isSharedCheck_3724_;
goto v_resetjp_3646_;
}
else
{
lean_inc(v_val_3645_);
lean_dec(v___x_3642_);
v___x_3647_ = lean_box(0);
v_isShared_3648_ = v_isSharedCheck_3724_;
goto v_resetjp_3646_;
}
v_resetjp_3646_:
{
lean_object* v_stringMap_3649_; lean_object* v_funcMap_3650_; lean_object* v_stackMap_3651_; double v_lastTime_3652_; lean_object* v___x_3654_; uint8_t v_isShared_3655_; uint8_t v_isSharedCheck_3722_; 
v_stringMap_3649_ = lean_ctor_get(v___y_3628_, 1);
v_funcMap_3650_ = lean_ctor_get(v___y_3628_, 2);
v_stackMap_3651_ = lean_ctor_get(v___y_3628_, 3);
v_lastTime_3652_ = lean_ctor_get_float(v___y_3628_, sizeof(void*)*4);
v_isSharedCheck_3722_ = !lean_is_exclusive(v___y_3628_);
if (v_isSharedCheck_3722_ == 0)
{
lean_object* v_unused_3723_; 
v_unused_3723_ = lean_ctor_get(v___y_3628_, 0);
lean_dec(v_unused_3723_);
v___x_3654_ = v___y_3628_;
v_isShared_3655_ = v_isSharedCheck_3722_;
goto v_resetjp_3653_;
}
else
{
lean_inc(v_stackMap_3651_);
lean_inc(v_funcMap_3650_);
lean_inc(v_stringMap_3649_);
lean_dec(v___y_3628_);
v___x_3654_ = lean_box(0);
v_isShared_3655_ = v_isSharedCheck_3722_;
goto v_resetjp_3653_;
}
v_resetjp_3653_:
{
lean_object* v_name_3656_; lean_object* v_processType_3657_; uint8_t v_isMainThread_3658_; lean_object* v_markers_3659_; lean_object* v_stackTable_3660_; lean_object* v_frameTable_3661_; lean_object* v_resourceTable_3662_; lean_object* v_nativeSymbols_3663_; lean_object* v_stringArray_3664_; lean_object* v_funcTable_3665_; lean_object* v___x_3667_; uint8_t v_isShared_3668_; uint8_t v_isSharedCheck_3720_; 
v_name_3656_ = lean_ctor_get(v_toThread_3643_, 0);
v_processType_3657_ = lean_ctor_get(v_toThread_3643_, 1);
v_isMainThread_3658_ = lean_ctor_get_uint8(v_toThread_3643_, sizeof(void*)*10);
v_markers_3659_ = lean_ctor_get(v_toThread_3643_, 3);
v_stackTable_3660_ = lean_ctor_get(v_toThread_3643_, 4);
v_frameTable_3661_ = lean_ctor_get(v_toThread_3643_, 5);
v_resourceTable_3662_ = lean_ctor_get(v_toThread_3643_, 6);
v_nativeSymbols_3663_ = lean_ctor_get(v_toThread_3643_, 7);
v_stringArray_3664_ = lean_ctor_get(v_toThread_3643_, 8);
v_funcTable_3665_ = lean_ctor_get(v_toThread_3643_, 9);
v_isSharedCheck_3720_ = !lean_is_exclusive(v_toThread_3643_);
if (v_isSharedCheck_3720_ == 0)
{
lean_object* v_unused_3721_; 
v_unused_3721_ = lean_ctor_get(v_toThread_3643_, 2);
lean_dec(v_unused_3721_);
v___x_3667_ = v_toThread_3643_;
v_isShared_3668_ = v_isSharedCheck_3720_;
goto v_resetjp_3666_;
}
else
{
lean_inc(v_funcTable_3665_);
lean_inc(v_stringArray_3664_);
lean_inc(v_nativeSymbols_3663_);
lean_inc(v_resourceTable_3662_);
lean_inc(v_frameTable_3661_);
lean_inc(v_stackTable_3660_);
lean_inc(v_markers_3659_);
lean_inc(v_processType_3657_);
lean_inc(v_name_3656_);
lean_dec(v_toThread_3643_);
v___x_3667_ = lean_box(0);
v_isShared_3668_ = v_isSharedCheck_3720_;
goto v_resetjp_3666_;
}
v_resetjp_3666_:
{
lean_object* v_stack_3669_; lean_object* v_time_3670_; lean_object* v_weight_3671_; lean_object* v_threadCPUDelta_3672_; lean_object* v_length_3673_; lean_object* v___x_3675_; uint8_t v_isShared_3676_; uint8_t v_isSharedCheck_3718_; 
v_stack_3669_ = lean_ctor_get(v_samples_3644_, 0);
v_time_3670_ = lean_ctor_get(v_samples_3644_, 1);
v_weight_3671_ = lean_ctor_get(v_samples_3644_, 2);
v_threadCPUDelta_3672_ = lean_ctor_get(v_samples_3644_, 4);
v_length_3673_ = lean_ctor_get(v_samples_3644_, 5);
v_isSharedCheck_3718_ = !lean_is_exclusive(v_samples_3644_);
if (v_isSharedCheck_3718_ == 0)
{
lean_object* v_unused_3719_; 
v_unused_3719_ = lean_ctor_get(v_samples_3644_, 3);
lean_dec(v_unused_3719_);
v___x_3675_ = v_samples_3644_;
v_isShared_3676_ = v_isSharedCheck_3718_;
goto v_resetjp_3674_;
}
else
{
lean_inc(v_length_3673_);
lean_inc(v_threadCPUDelta_3672_);
lean_inc(v_weight_3671_);
lean_inc(v_time_3670_);
lean_inc(v_stack_3669_);
lean_dec(v_samples_3644_);
v___x_3675_ = lean_box(0);
v_isShared_3676_ = v_isSharedCheck_3718_;
goto v_resetjp_3674_;
}
v_resetjp_3674_:
{
lean_object* v___x_3677_; lean_object* v___x_3678_; double v___x_3679_; double v___x_3680_; lean_object* v___x_3681_; lean_object* v___x_3682_; double v___x_3683_; double v___x_3684_; lean_object* v___x_3685_; lean_object* v___x_3686_; lean_object* v___x_3687_; lean_object* v___x_3688_; double v___x_3689_; double v___x_3690_; double v___x_3691_; lean_object* v___x_3692_; lean_object* v___x_3693_; lean_object* v___x_3694_; lean_object* v___x_3695_; lean_object* v___x_3696_; double v___x_3697_; double v___x_3698_; lean_object* v___x_3699_; lean_object* v___x_3700_; lean_object* v___x_3701_; lean_object* v___x_3702_; lean_object* v___x_3704_; 
lean_inc_n(v_fst_3621_, 2);
v___x_3677_ = lean_array_push(v_stack_3669_, v_fst_3621_);
v___x_3678_ = lean_array_push(v___x_3677_, v_fst_3621_);
v___x_3679_ = lean_float_of_bits(4652007308841189376ULL);
v___x_3680_ = lean_float_mul(v_lastTime_3652_, v___x_3679_);
v___x_3681_ = lean_box_float(v___x_3680_);
v___x_3682_ = lean_array_push(v_time_3670_, v___x_3681_);
v___x_3683_ = lean_unbox_float(v_val_3645_);
v___x_3684_ = lean_float_mul(v___x_3683_, v___x_3679_);
v___x_3685_ = lean_box_float(v___x_3684_);
v___x_3686_ = lean_array_push(v___x_3682_, v___x_3685_);
v___x_3687_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___boxed__const__1));
v___x_3688_ = lean_array_push(v_weight_3671_, v___x_3687_);
v___x_3689_ = lean_unbox_float(v_val_3645_);
lean_dec(v_val_3645_);
v___x_3690_ = lean_float_sub(v___x_3689_, v_lastTime_3652_);
v___x_3691_ = lean_float_mul(v___x_3690_, v___x_3679_);
v___x_3692_ = lean_box_float(v___x_3691_);
v___x_3693_ = lean_array_push(v___x_3688_, v___x_3692_);
v___x_3694_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___closed__0));
v___x_3695_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___boxed__const__1));
v___x_3696_ = lean_array_push(v_threadCPUDelta_3672_, v___x_3695_);
v___x_3697_ = lean_float_of_bits(4696837146684686336ULL);
v___x_3698_ = lean_float_mul(v___x_3690_, v___x_3697_);
v___x_3699_ = lean_box_float(v___x_3698_);
v___x_3700_ = lean_array_push(v___x_3696_, v___x_3699_);
v___x_3701_ = lean_unsigned_to_nat(2u);
v___x_3702_ = lean_nat_add(v_length_3673_, v___x_3701_);
lean_dec(v_length_3673_);
if (v_isShared_3676_ == 0)
{
lean_ctor_set(v___x_3675_, 5, v___x_3702_);
lean_ctor_set(v___x_3675_, 4, v___x_3700_);
lean_ctor_set(v___x_3675_, 3, v___x_3694_);
lean_ctor_set(v___x_3675_, 2, v___x_3693_);
lean_ctor_set(v___x_3675_, 1, v___x_3686_);
lean_ctor_set(v___x_3675_, 0, v___x_3678_);
v___x_3704_ = v___x_3675_;
goto v_reusejp_3703_;
}
else
{
lean_object* v_reuseFailAlloc_3717_; 
v_reuseFailAlloc_3717_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3717_, 0, v___x_3678_);
lean_ctor_set(v_reuseFailAlloc_3717_, 1, v___x_3686_);
lean_ctor_set(v_reuseFailAlloc_3717_, 2, v___x_3693_);
lean_ctor_set(v_reuseFailAlloc_3717_, 3, v___x_3694_);
lean_ctor_set(v_reuseFailAlloc_3717_, 4, v___x_3700_);
lean_ctor_set(v_reuseFailAlloc_3717_, 5, v___x_3702_);
v___x_3704_ = v_reuseFailAlloc_3717_;
goto v_reusejp_3703_;
}
v_reusejp_3703_:
{
lean_object* v___x_3706_; 
if (v_isShared_3668_ == 0)
{
lean_ctor_set(v___x_3667_, 2, v___x_3704_);
v___x_3706_ = v___x_3667_;
goto v_reusejp_3705_;
}
else
{
lean_object* v_reuseFailAlloc_3716_; 
v_reuseFailAlloc_3716_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_3716_, 0, v_name_3656_);
lean_ctor_set(v_reuseFailAlloc_3716_, 1, v_processType_3657_);
lean_ctor_set(v_reuseFailAlloc_3716_, 2, v___x_3704_);
lean_ctor_set(v_reuseFailAlloc_3716_, 3, v_markers_3659_);
lean_ctor_set(v_reuseFailAlloc_3716_, 4, v_stackTable_3660_);
lean_ctor_set(v_reuseFailAlloc_3716_, 5, v_frameTable_3661_);
lean_ctor_set(v_reuseFailAlloc_3716_, 6, v_resourceTable_3662_);
lean_ctor_set(v_reuseFailAlloc_3716_, 7, v_nativeSymbols_3663_);
lean_ctor_set(v_reuseFailAlloc_3716_, 8, v_stringArray_3664_);
lean_ctor_set(v_reuseFailAlloc_3716_, 9, v_funcTable_3665_);
lean_ctor_set_uint8(v_reuseFailAlloc_3716_, sizeof(void*)*10, v_isMainThread_3658_);
v___x_3706_ = v_reuseFailAlloc_3716_;
goto v_reusejp_3705_;
}
v_reusejp_3705_:
{
lean_object* v___x_3708_; 
if (v_isShared_3655_ == 0)
{
lean_ctor_set(v___x_3654_, 0, v___x_3706_);
v___x_3708_ = v___x_3654_;
goto v_reusejp_3707_;
}
else
{
lean_object* v_reuseFailAlloc_3715_; 
v_reuseFailAlloc_3715_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v_reuseFailAlloc_3715_, 0, v___x_3706_);
lean_ctor_set(v_reuseFailAlloc_3715_, 1, v_stringMap_3649_);
lean_ctor_set(v_reuseFailAlloc_3715_, 2, v_funcMap_3650_);
lean_ctor_set(v_reuseFailAlloc_3715_, 3, v_stackMap_3651_);
lean_ctor_set_float(v_reuseFailAlloc_3715_, sizeof(void*)*4, v_lastTime_3652_);
v___x_3708_ = v_reuseFailAlloc_3715_;
goto v_reusejp_3707_;
}
v_reusejp_3707_:
{
lean_object* v___x_3710_; 
lean_inc(v_fst_3621_);
if (v_isShared_3648_ == 0)
{
lean_ctor_set(v___x_3647_, 0, v_fst_3621_);
v___x_3710_ = v___x_3647_;
goto v_reusejp_3709_;
}
else
{
lean_object* v_reuseFailAlloc_3714_; 
v_reuseFailAlloc_3714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3714_, 0, v_fst_3621_);
v___x_3710_ = v_reuseFailAlloc_3714_;
goto v_reusejp_3709_;
}
v_reusejp_3709_:
{
lean_object* v___y_3711_; uint8_t v___y_3712_; 
lean_inc(v_a_3641_);
lean_inc(v_ctx_x3f_3623_);
{
struct lean_results_1 _res = l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go(v_pp_3622_, v___x_3710_, v_ctx_x3f_3623_, v_a_3641_, v___x_3708_);
v___y_3711_ = _res.v0;
v___y_3712_ = _res.v1;
}
if (v___y_3712_ == 0)
{
lean_object* v_snd_3713_; 
v_snd_3713_ = lean_ctor_get(v___y_3711_, 1);
lean_inc(v_snd_3713_);
lean_dec(v___y_3711_);
v_a_3631_ = v___x_3640_;
v_snd_3632_ = v_snd_3713_;
goto v___jp_3630_;
}
else
{
lean_dec(v_ctx_x3f_3623_);
lean_dec(v_fst_3621_);
struct lean_results_1 _res = {v___y_3711_, v___y_3712_};
return _res;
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
lean_dec(v___x_3642_);
v_a_3631_ = v___x_3640_;
v_snd_3632_ = v___y_3628_;
goto v___jp_3630_;
}
}
v___jp_3630_:
{
size_t v___x_3633_; size_t v___x_3634_; 
v___x_3633_ = ((size_t)1ULL);
v___x_3634_ = lean_usize_add(v_i_3626_, v___x_3633_);
v_i_3626_ = v___x_3634_;
v_b_3627_ = v_a_3631_;
v___y_3628_ = v_snd_3632_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___boxed(lean_object* v_fst_3725_, lean_object* v_pp_3726_, lean_object* v_ctx_x3f_3727_, lean_object* v_as_3728_, lean_object* v_sz_3729_, lean_object* v_i_3730_, lean_object* v_b_3731_, lean_object* v___y_3732_, lean_object* v___y_3733_){
_start:
{
uint8_t v_pp_boxed_3734_; size_t v_sz_boxed_3735_; size_t v_i_boxed_3736_; lean_object* v_res_3737_; 
v_pp_boxed_3734_ = lean_unbox(v_pp_3726_);
v_sz_boxed_3735_ = lean_unbox_usize(v_sz_3729_);
lean_dec(v_sz_3729_);
v_i_boxed_3736_ = lean_unbox_usize(v_i_3730_);
lean_dec(v_i_3730_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0(v_fst_3725_, v_pp_boxed_3734_, v_ctx_x3f_3727_, v_as_3728_, v_sz_boxed_3735_, v_i_boxed_3736_, v_b_3731_, v___y_3732_);
v_res_3737_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3737_, 0, _res.v0);
}
lean_dec_ref(v_as_3728_);
return v_res_3737_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___boxed(lean_object* v_pp_3738_, lean_object* v_parentStackIdx_x3f_3739_, lean_object* v_ctx_x3f_3740_, lean_object* v_a_3741_, lean_object* v_a_3742_, lean_object* v_a_3743_){
_start:
{
uint8_t v_pp_boxed_3744_; lean_object* v_res_3745_; 
v_pp_boxed_3744_ = lean_unbox(v_pp_3738_);
{
struct lean_results_1 _res = l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go(v_pp_boxed_3744_, v_parentStackIdx_x3f_3739_, v_ctx_x3f_3740_, v_a_3741_, v_a_3742_);
v_res_3745_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3745_, 0, _res.v0);
}
return v_res_3745_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1(lean_object* v_00_u03b2_3746_, lean_object* v_m_3747_, lean_object* v_a_3748_){
_start:
{
lean_object* v___x_3749_; 
v___x_3749_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1___redArg(v_m_3747_, v_a_3748_);
return v___x_3749_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1___boxed(lean_object* v_00_u03b2_3750_, lean_object* v_m_3751_, lean_object* v_a_3752_){
_start:
{
lean_object* v_res_3753_; 
v_res_3753_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1(v_00_u03b2_3750_, v_m_3751_, v_a_3752_);
lean_dec_ref(v_a_3752_);
lean_dec_ref(v_m_3751_);
return v_res_3753_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2(lean_object* v_00_u03b2_3754_, lean_object* v_m_3755_, lean_object* v_a_3756_, lean_object* v_b_3757_){
_start:
{
lean_object* v___x_3758_; 
v___x_3758_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2___redArg(v_m_3755_, v_a_3756_, v_b_3757_);
return v___x_3758_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3(lean_object* v_00_u03b2_3759_, lean_object* v_m_3760_, lean_object* v_a_3761_){
_start:
{
lean_object* v___x_3762_; 
v___x_3762_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3___redArg(v_m_3760_, v_a_3761_);
return v___x_3762_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3___boxed(lean_object* v_00_u03b2_3763_, lean_object* v_m_3764_, lean_object* v_a_3765_){
_start:
{
lean_object* v_res_3766_; 
v_res_3766_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3(v_00_u03b2_3763_, v_m_3764_, v_a_3765_);
lean_dec(v_a_3765_);
lean_dec_ref(v_m_3764_);
return v_res_3766_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4(lean_object* v_00_u03b2_3767_, lean_object* v_m_3768_, lean_object* v_a_3769_, lean_object* v_b_3770_){
_start:
{
lean_object* v___x_3771_; 
v___x_3771_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4___redArg(v_m_3768_, v_a_3769_, v_b_3770_);
return v___x_3771_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6(lean_object* v_00_u03b2_3772_, lean_object* v_m_3773_, lean_object* v_a_3774_){
_start:
{
lean_object* v___x_3775_; 
v___x_3775_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6___redArg(v_m_3773_, v_a_3774_);
return v___x_3775_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6___boxed(lean_object* v_00_u03b2_3776_, lean_object* v_m_3777_, lean_object* v_a_3778_){
_start:
{
lean_object* v_res_3779_; 
v_res_3779_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6(v_00_u03b2_3776_, v_m_3777_, v_a_3778_);
lean_dec_ref(v_a_3778_);
lean_dec_ref(v_m_3777_);
return v_res_3779_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7(lean_object* v_00_u03b2_3780_, lean_object* v_m_3781_, lean_object* v_a_3782_, lean_object* v_b_3783_){
_start:
{
lean_object* v___x_3784_; 
v___x_3784_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7___redArg(v_m_3781_, v_a_3782_, v_b_3783_);
return v___x_3784_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1(lean_object* v_00_u03b2_3785_, lean_object* v_a_3786_, lean_object* v_x_3787_){
_start:
{
lean_object* v___x_3788_; 
v___x_3788_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1___redArg(v_a_3786_, v_x_3787_);
return v___x_3788_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1___boxed(lean_object* v_00_u03b2_3789_, lean_object* v_a_3790_, lean_object* v_x_3791_){
_start:
{
lean_object* v_res_3792_; 
v_res_3792_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1_spec__1(v_00_u03b2_3789_, v_a_3790_, v_x_3791_);
lean_dec(v_x_3791_);
lean_dec_ref(v_a_3790_);
return v_res_3792_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3(lean_object* v_00_u03b2_3793_, lean_object* v_a_3794_, lean_object* v_x_3795_){
_start:
{
uint8_t v___x_3796_; 
v___x_3796_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3___redArg(v_a_3794_, v_x_3795_);
return v___x_3796_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3___boxed(lean_object* v_00_u03b2_3797_, lean_object* v_a_3798_, lean_object* v_x_3799_){
_start:
{
uint8_t v_res_3800_; lean_object* v_r_3801_; 
v_res_3800_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__3(v_00_u03b2_3797_, v_a_3798_, v_x_3799_);
lean_dec(v_x_3799_);
lean_dec_ref(v_a_3798_);
v_r_3801_ = lean_box(v_res_3800_);
return v_r_3801_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4(lean_object* v_00_u03b2_3802_, lean_object* v_data_3803_){
_start:
{
lean_object* v___x_3804_; 
v___x_3804_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4___redArg(v_data_3803_);
return v___x_3804_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__5(lean_object* v_00_u03b2_3805_, lean_object* v_a_3806_, lean_object* v_b_3807_, lean_object* v_x_3808_){
_start:
{
lean_object* v___x_3809_; 
v___x_3809_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__5___redArg(v_a_3806_, v_b_3807_, v_x_3808_);
return v___x_3809_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7(lean_object* v_00_u03b2_3810_, lean_object* v_a_3811_, lean_object* v_x_3812_){
_start:
{
lean_object* v___x_3813_; 
v___x_3813_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7___redArg(v_a_3811_, v_x_3812_);
return v___x_3813_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7___boxed(lean_object* v_00_u03b2_3814_, lean_object* v_a_3815_, lean_object* v_x_3816_){
_start:
{
lean_object* v_res_3817_; 
v_res_3817_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3_spec__7(v_00_u03b2_3814_, v_a_3815_, v_x_3816_);
lean_dec(v_x_3816_);
lean_dec(v_a_3815_);
return v_res_3817_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9(lean_object* v_00_u03b2_3818_, lean_object* v_a_3819_, lean_object* v_x_3820_){
_start:
{
uint8_t v___x_3821_; 
v___x_3821_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9___redArg(v_a_3819_, v_x_3820_);
return v___x_3821_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9___boxed(lean_object* v_00_u03b2_3822_, lean_object* v_a_3823_, lean_object* v_x_3824_){
_start:
{
uint8_t v_res_3825_; lean_object* v_r_3826_; 
v_res_3825_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__9(v_00_u03b2_3822_, v_a_3823_, v_x_3824_);
lean_dec(v_x_3824_);
lean_dec(v_a_3823_);
v_r_3826_ = lean_box(v_res_3825_);
return v_r_3826_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10(lean_object* v_00_u03b2_3827_, lean_object* v_data_3828_){
_start:
{
lean_object* v___x_3829_; 
v___x_3829_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10___redArg(v_data_3828_);
return v___x_3829_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__11(lean_object* v_00_u03b2_3830_, lean_object* v_a_3831_, lean_object* v_b_3832_, lean_object* v_x_3833_){
_start:
{
lean_object* v___x_3834_; 
v___x_3834_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__11___redArg(v_a_3831_, v_b_3832_, v_x_3833_);
return v___x_3834_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14(lean_object* v_00_u03b2_3835_, lean_object* v_a_3836_, lean_object* v_x_3837_){
_start:
{
lean_object* v___x_3838_; 
v___x_3838_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14___redArg(v_a_3836_, v_x_3837_);
return v___x_3838_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14___boxed(lean_object* v_00_u03b2_3839_, lean_object* v_a_3840_, lean_object* v_x_3841_){
_start:
{
lean_object* v_res_3842_; 
v_res_3842_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6_spec__14(v_00_u03b2_3839_, v_a_3840_, v_x_3841_);
lean_dec(v_x_3841_);
lean_dec_ref(v_a_3840_);
return v_res_3842_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16(lean_object* v_00_u03b2_3843_, lean_object* v_a_3844_, lean_object* v_x_3845_){
_start:
{
uint8_t v___x_3846_; 
v___x_3846_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16___redArg(v_a_3844_, v_x_3845_);
return v___x_3846_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16___boxed(lean_object* v_00_u03b2_3847_, lean_object* v_a_3848_, lean_object* v_x_3849_){
_start:
{
uint8_t v_res_3850_; lean_object* v_r_3851_; 
v_res_3850_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__16(v_00_u03b2_3847_, v_a_3848_, v_x_3849_);
lean_dec(v_x_3849_);
lean_dec_ref(v_a_3848_);
v_r_3851_ = lean_box(v_res_3850_);
return v_r_3851_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17(lean_object* v_00_u03b2_3852_, lean_object* v_data_3853_){
_start:
{
lean_object* v___x_3854_; 
v___x_3854_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17___redArg(v_data_3853_);
return v___x_3854_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__18(lean_object* v_00_u03b2_3855_, lean_object* v_a_3856_, lean_object* v_b_3857_, lean_object* v_x_3858_){
_start:
{
lean_object* v___x_3859_; 
v___x_3859_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__18___redArg(v_a_3856_, v_b_3857_, v_x_3858_);
return v___x_3859_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6(lean_object* v_00_u03b2_3860_, lean_object* v_i_3861_, lean_object* v_source_3862_, lean_object* v_target_3863_){
_start:
{
lean_object* v___x_3864_; 
v___x_3864_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6___redArg(v_i_3861_, v_source_3862_, v_target_3863_);
return v___x_3864_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13(lean_object* v_00_u03b2_3865_, lean_object* v_i_3866_, lean_object* v_source_3867_, lean_object* v_target_3868_){
_start:
{
lean_object* v___x_3869_; 
v___x_3869_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13___redArg(v_i_3866_, v_source_3867_, v_target_3868_);
return v___x_3869_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21(lean_object* v_00_u03b2_3870_, lean_object* v_i_3871_, lean_object* v_source_3872_, lean_object* v_target_3873_){
_start:
{
lean_object* v___x_3874_; 
v___x_3874_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21___redArg(v_i_3871_, v_source_3872_, v_target_3873_);
return v___x_3874_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6_spec__12(lean_object* v_00_u03b2_3875_, lean_object* v_x_3876_, lean_object* v_x_3877_){
_start:
{
lean_object* v___x_3878_; 
v___x_3878_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2_spec__4_spec__6_spec__12___redArg(v_x_3876_, v_x_3877_);
return v___x_3878_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13_spec__18(lean_object* v_00_u03b2_3879_, lean_object* v_x_3880_, lean_object* v_x_3881_){
_start:
{
lean_object* v___x_3882_; 
v___x_3882_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4_spec__10_spec__13_spec__18___redArg(v_x_3880_, v_x_3881_);
return v___x_3882_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21_spec__24(lean_object* v_00_u03b2_3883_, lean_object* v_x_3884_, lean_object* v_x_3885_){
_start:
{
lean_object* v___x_3886_; 
v___x_3886_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7_spec__17_spec__21_spec__24___redArg(v_x_3884_, v_x_3885_);
return v___x_3886_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace(uint8_t v_pp_3887_, lean_object* v_thread_3888_, lean_object* v_trace_3889_){
_start:
{
lean_object* v___x_3891_; lean_object* v___y_3892_; uint8_t v___y_3893_; 
v___x_3891_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go(v_pp_3887_, v___x_3891_, v___x_3891_, v_trace_3889_, v_thread_3888_);
v___y_3892_ = _res.v0;
v___y_3893_ = _res.v1;
}
if (v___y_3893_ == 0)
{
lean_object* v_snd_3894_; uint8_t v_tag_3895_; 
v_snd_3894_ = lean_ctor_get(v___y_3892_, 1);
lean_inc(v_snd_3894_);
lean_dec(v___y_3892_);
v_tag_3895_ = 0;
struct lean_results_1 _res = {v_snd_3894_, v_tag_3895_};
return _res;
}
else
{
uint8_t v_tag_3896_; 
v_tag_3896_ = 1;
struct lean_results_1 _res = {v___y_3892_, v_tag_3896_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace___boxed(lean_object* v_pp_3897_, lean_object* v_thread_3898_, lean_object* v_trace_3899_, lean_object* v_a_3900_){
_start:
{
uint8_t v_pp_boxed_3901_; lean_object* v_res_3902_; 
v_pp_boxed_3901_ = lean_unbox(v_pp_3897_);
{
struct lean_results_1 _res = l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace(v_pp_boxed_3901_, v_thread_3898_, v_trace_3899_);
v_res_3902_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3902_, 0, _res.v0);
}
return v_res_3902_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_Thread_new(lean_object* v_name_3922_){
_start:
{
lean_object* v___x_3923_; uint8_t v___x_3924_; lean_object* v___x_3925_; lean_object* v___x_3926_; lean_object* v___x_3927_; lean_object* v___x_3928_; lean_object* v___x_3929_; lean_object* v___x_3930_; lean_object* v___x_3931_; lean_object* v___x_3932_; 
v___x_3923_ = ((lean_object*)(l_Lean_Firefox_Thread_new___closed__0));
v___x_3924_ = 1;
v___x_3925_ = ((lean_object*)(l_Lean_Firefox_Thread_new___closed__1));
v___x_3926_ = ((lean_object*)(l_Lean_Firefox_Thread_new___closed__2));
v___x_3927_ = ((lean_object*)(l_Lean_Firefox_Thread_new___closed__3));
v___x_3928_ = ((lean_object*)(l_Lean_Firefox_Thread_new___closed__4));
v___x_3929_ = ((lean_object*)(l_Lean_Firefox_instInhabitedFrameTable_default));
v___x_3930_ = ((lean_object*)(l_Lean_Firefox_Thread_new___closed__5));
v___x_3931_ = ((lean_object*)(l_Lean_Firefox_Thread_new___closed__6));
v___x_3932_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v___x_3932_, 0, v_name_3922_);
lean_ctor_set(v___x_3932_, 1, v___x_3923_);
lean_ctor_set(v___x_3932_, 2, v___x_3926_);
lean_ctor_set(v___x_3932_, 3, v___x_3927_);
lean_ctor_set(v___x_3932_, 4, v___x_3928_);
lean_ctor_set(v___x_3932_, 5, v___x_3929_);
lean_ctor_set(v___x_3932_, 6, v___x_3930_);
lean_ctor_set(v___x_3932_, 7, v___x_3930_);
lean_ctor_set(v___x_3932_, 8, v___x_3925_);
lean_ctor_set(v___x_3932_, 9, v___x_3931_);
lean_ctor_set_uint8(v___x_3932_, sizeof(void*)*10, v___x_3924_);
return v___x_3932_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Firefox_Profile_export_spec__1(lean_object* v_opts_3933_, lean_object* v_opt_3934_){
_start:
{
lean_object* v_name_3935_; lean_object* v_defValue_3936_; lean_object* v_map_3937_; lean_object* v___x_3938_; 
v_name_3935_ = lean_ctor_get(v_opt_3934_, 0);
v_defValue_3936_ = lean_ctor_get(v_opt_3934_, 1);
v_map_3937_ = lean_ctor_get(v_opts_3933_, 0);
v___x_3938_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_3937_, v_name_3935_);
if (!lean_is_scalar(v___x_3938_))
{
lean_object* v_val_3940_; 
v_val_3940_ = lean_ctor_get(v___x_3938_, 0);
lean_inc(v_val_3940_);
lean_dec_ref_known(v___x_3938_, 1);
if (lean_obj_tag(v_val_3940_) == 1)
{
uint8_t v_v_3941_; 
v_v_3941_ = lean_ctor_get_uint8(v_val_3940_, 0);
lean_dec_ref_known(v_val_3940_, 0);
return v_v_3941_;
}
else
{
uint8_t v___x_3942_; 
lean_dec(v_val_3940_);
v___x_3942_ = lean_unbox(v_defValue_3936_);
return v___x_3942_;
}
}
else
{
uint8_t v___x_3939_; 
v___x_3939_ = lean_unbox(v_defValue_3936_);
return v___x_3939_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Firefox_Profile_export_spec__1___boxed(lean_object* v_opts_3943_, lean_object* v_opt_3944_){
_start:
{
uint8_t v_res_3945_; lean_object* v_r_3946_; 
v_res_3945_ = l_Lean_Option_get___at___00Lean_Firefox_Profile_export_spec__1(v_opts_3943_, v_opt_3944_);
lean_dec_ref(v_opt_3944_);
lean_dec_ref(v_opts_3943_);
v_r_3946_ = lean_box(v_res_3945_);
return v_r_3946_;
}
}
LEAN_EXPORT uint64_t l_Lean_Firefox_Profile_export___lam__0(lean_object* v_x_3947_){
_start:
{
uint64_t v_tid_3948_; 
v_tid_3948_ = lean_ctor_get_uint64(v_x_3947_, sizeof(void*)*1);
return v_tid_3948_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_Profile_export___lam__0___boxed(lean_object* v_x_3949_){
_start:
{
uint64_t v_res_3950_; lean_object* v_r_3951_; 
v_res_3950_ = l_Lean_Firefox_Profile_export___lam__0(v_x_3949_);
lean_dec_ref(v_x_3949_);
v_r_3951_ = lean_box_uint64(v_res_3950_);
return v_r_3951_;
}
}
LEAN_EXPORT uint8_t l_Lean_Firefox_Profile_export___lam__1(lean_object* v_x_3952_, lean_object* v_x_3953_){
_start:
{
lean_object* v_fst_3954_; lean_object* v_fst_3955_; uint64_t v___x_3956_; uint64_t v___x_3957_; uint8_t v___x_3958_; 
v_fst_3954_ = lean_ctor_get(v_x_3952_, 0);
v_fst_3955_ = lean_ctor_get(v_x_3953_, 0);
v___x_3956_ = lean_unbox_uint64(v_fst_3954_);
v___x_3957_ = lean_unbox_uint64(v_fst_3955_);
v___x_3958_ = lean_uint64_dec_lt(v___x_3956_, v___x_3957_);
return v___x_3958_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_Profile_export___lam__1___boxed(lean_object* v_x_3959_, lean_object* v_x_3960_){
_start:
{
uint8_t v_res_3961_; lean_object* v_r_3962_; 
v_res_3961_ = l_Lean_Firefox_Profile_export___lam__1(v_x_3959_, v_x_3960_);
lean_dec_ref(v_x_3960_);
lean_dec_ref(v_x_3959_);
v_r_3962_ = lean_box(v_res_3961_);
return v_r_3962_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg(lean_object* v_as_3963_, size_t v_lo_3964_, size_t v_hi_3965_, size_t v_i_3966_, size_t v_k_3967_){
_start:
{
uint8_t v___x_3968_; 
v___x_3968_ = lean_usize_dec_lt(v_k_3967_, v_hi_3965_);
if (v___x_3968_ == 0)
{
uint8_t v___x_3969_; 
v___x_3969_ = lean_usize_dec_eq(v_lo_3964_, v_hi_3965_);
if (v___x_3969_ == 0)
{
lean_object* v_as_3970_; uint8_t v___x_3971_; 
v_as_3970_ = lean_array_uswap(v_as_3963_, v_i_3966_, v_hi_3965_);
v___x_3971_ = lean_usize_dec_le(v_hi_3965_, v_i_3966_);
if (v___x_3971_ == 0)
{
lean_object* v___x_3972_; size_t v___x_3973_; size_t v___x_3974_; 
v___x_3972_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg(v_as_3970_, v_lo_3964_, v_i_3966_, v_lo_3964_, v_lo_3964_);
v___x_3973_ = ((size_t)1ULL);
v___x_3974_ = lean_usize_add(v_i_3966_, v___x_3973_);
v_as_3963_ = v___x_3972_;
v_lo_3964_ = v___x_3974_;
v_i_3966_ = v___x_3974_;
v_k_3967_ = v___x_3974_;
goto _start;
}
else
{
return v_as_3970_;
}
}
else
{
return v_as_3963_;
}
}
else
{
lean_object* v___y_3977_; uint8_t v___x_3989_; 
v___x_3989_ = lean_usize_dec_eq(v_k_3967_, v_lo_3964_);
if (v___x_3989_ == 0)
{
v___y_3977_ = v_as_3963_;
goto v___jp_3976_;
}
else
{
size_t v___x_3990_; size_t v___x_3991_; size_t v___x_3992_; size_t v_mid_3993_; lean_object* v___y_3995_; lean_object* v___y_4001_; lean_object* v___x_4006_; lean_object* v___x_4007_; uint8_t v___x_4008_; 
v___x_3990_ = lean_usize_sub(v_hi_3965_, v_lo_3964_);
v___x_3991_ = ((size_t)1ULL);
v___x_3992_ = lean_usize_shift_right(v___x_3990_, v___x_3991_);
v_mid_3993_ = lean_usize_add(v_lo_3964_, v___x_3992_);
v___x_4006_ = lean_array_uget_borrowed(v_as_3963_, v_mid_3993_);
v___x_4007_ = lean_array_uget_borrowed(v_as_3963_, v_lo_3964_);
v___x_4008_ = l_Lean_Firefox_Profile_export___lam__1(v___x_4006_, v___x_4007_);
if (v___x_4008_ == 0)
{
v___y_4001_ = v_as_3963_;
goto v___jp_4000_;
}
else
{
lean_object* v___x_4009_; 
v___x_4009_ = lean_array_uswap(v_as_3963_, v_lo_3964_, v_mid_3993_);
v___y_4001_ = v___x_4009_;
goto v___jp_4000_;
}
v___jp_3994_:
{
lean_object* v___x_3996_; lean_object* v___x_3997_; uint8_t v___x_3998_; 
v___x_3996_ = lean_array_uget_borrowed(v___y_3995_, v_mid_3993_);
v___x_3997_ = lean_array_uget_borrowed(v___y_3995_, v_hi_3965_);
v___x_3998_ = l_Lean_Firefox_Profile_export___lam__1(v___x_3996_, v___x_3997_);
if (v___x_3998_ == 0)
{
v___y_3977_ = v___y_3995_;
goto v___jp_3976_;
}
else
{
lean_object* v___x_3999_; 
v___x_3999_ = lean_array_uswap(v___y_3995_, v_mid_3993_, v_hi_3965_);
v___y_3977_ = v___x_3999_;
goto v___jp_3976_;
}
}
v___jp_4000_:
{
lean_object* v___x_4002_; lean_object* v___x_4003_; uint8_t v___x_4004_; 
v___x_4002_ = lean_array_uget_borrowed(v___y_4001_, v_hi_3965_);
v___x_4003_ = lean_array_uget_borrowed(v___y_4001_, v_lo_3964_);
v___x_4004_ = l_Lean_Firefox_Profile_export___lam__1(v___x_4002_, v___x_4003_);
if (v___x_4004_ == 0)
{
v___y_3995_ = v___y_4001_;
goto v___jp_3994_;
}
else
{
lean_object* v___x_4005_; 
v___x_4005_ = lean_array_uswap(v___y_4001_, v_lo_3964_, v_hi_3965_);
v___y_3995_ = v___x_4005_;
goto v___jp_3994_;
}
}
}
v___jp_3976_:
{
lean_object* v___x_3978_; lean_object* v___x_3979_; uint8_t v___x_3980_; 
v___x_3978_ = lean_array_uget_borrowed(v___y_3977_, v_k_3967_);
v___x_3979_ = lean_array_uget_borrowed(v___y_3977_, v_hi_3965_);
v___x_3980_ = l_Lean_Firefox_Profile_export___lam__1(v___x_3978_, v___x_3979_);
if (v___x_3980_ == 0)
{
size_t v___x_3981_; size_t v___x_3982_; 
v___x_3981_ = ((size_t)1ULL);
v___x_3982_ = lean_usize_add(v_k_3967_, v___x_3981_);
v_as_3963_ = v___y_3977_;
v_k_3967_ = v___x_3982_;
goto _start;
}
else
{
lean_object* v___x_3984_; size_t v___x_3985_; size_t v___x_3986_; size_t v___x_3987_; 
v___x_3984_ = lean_array_uswap(v___y_3977_, v_i_3966_, v_k_3967_);
v___x_3985_ = ((size_t)1ULL);
v___x_3986_ = lean_usize_add(v_i_3966_, v___x_3985_);
v___x_3987_ = lean_usize_add(v_k_3967_, v___x_3985_);
v_as_3963_ = v___x_3984_;
v_i_3966_ = v___x_3986_;
v_k_3967_ = v___x_3987_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg___boxed(lean_object* v_as_4010_, lean_object* v_lo_4011_, lean_object* v_hi_4012_, lean_object* v_i_4013_, lean_object* v_k_4014_){
_start:
{
size_t v_lo_boxed_4015_; size_t v_hi_boxed_4016_; size_t v_i_boxed_4017_; size_t v_k_boxed_4018_; lean_object* v_res_4019_; 
v_lo_boxed_4015_ = lean_unbox_usize(v_lo_4011_);
lean_dec(v_lo_4011_);
v_hi_boxed_4016_ = lean_unbox_usize(v_hi_4012_);
lean_dec(v_hi_4012_);
v_i_boxed_4017_ = lean_unbox_usize(v_i_4013_);
lean_dec(v_i_4013_);
v_k_boxed_4018_ = lean_unbox_usize(v_k_4014_);
lean_dec(v_k_4014_);
v_res_4019_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg(v_as_4010_, v_lo_boxed_4015_, v_hi_boxed_4016_, v_i_boxed_4017_, v_k_boxed_4018_);
return v_res_4019_;
}
}
LEAN_EXPORT double l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___lam__0(lean_object* v___x_4020_, double v___x_4021_, lean_object* v_tr_4022_){
_start:
{
lean_object* v___x_4023_; uint8_t v___x_4024_; 
v___x_4023_ = lean_array_get_size(v_tr_4022_);
v___x_4024_ = lean_nat_dec_lt(v___x_4020_, v___x_4023_);
if (v___x_4024_ == 0)
{
return v___x_4021_;
}
else
{
lean_object* v___x_4025_; lean_object* v_msg_4026_; lean_object* v___x_4027_; 
v___x_4025_ = lean_array_fget_borrowed(v_tr_4022_, v___x_4020_);
v_msg_4026_ = lean_ctor_get(v___x_4025_, 1);
v___x_4027_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f(v_msg_4026_);
if (!lean_is_scalar(v___x_4027_))
{
lean_object* v_val_4028_; double v___x_4029_; 
v_val_4028_ = lean_ctor_get(v___x_4027_, 0);
lean_inc(v_val_4028_);
lean_dec_ref_known(v___x_4027_, 1);
v___x_4029_ = lean_unbox_float(v_val_4028_);
lean_dec(v_val_4028_);
return v___x_4029_;
}
else
{
return v___x_4021_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___lam__0___boxed(lean_object* v___x_4030_, lean_object* v___x_4031_, lean_object* v_tr_4032_){
_start:
{
double v___x_3737__boxed_4033_; double v_res_4034_; lean_object* v_r_4035_; 
v___x_3737__boxed_4033_ = lean_unbox_float(v___x_4031_);
lean_dec_ref(v___x_4031_);
v_res_4034_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___lam__0(v___x_4030_, v___x_3737__boxed_4033_, v_tr_4032_);
lean_dec_ref(v_tr_4032_);
lean_dec(v___x_4030_);
v_r_4035_ = lean_box_float(v_res_4034_);
return v_r_4035_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__1(lean_object* v___f_4036_, lean_object* v_tr1_4037_, lean_object* v_tr2_4038_){
_start:
{
lean_object* v___x_4039_; lean_object* v___x_4040_; double v___x_4041_; double v___x_4042_; uint8_t v___x_4043_; 
lean_inc_ref(v___f_4036_);
v___x_4039_ = lean_apply_1(v___f_4036_, v_tr1_4037_);
v___x_4040_ = lean_apply_1(v___f_4036_, v_tr2_4038_);
v___x_4041_ = lean_unbox_float(v___x_4039_);
lean_dec_ref(v___x_4039_);
v___x_4042_ = lean_unbox_float(v___x_4040_);
lean_dec_ref(v___x_4040_);
v___x_4043_ = lean_float_decLt(v___x_4041_, v___x_4042_);
return v___x_4043_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__1___boxed(lean_object* v___f_4044_, lean_object* v_tr1_4045_, lean_object* v_tr2_4046_){
_start:
{
uint8_t v_res_4047_; lean_object* v_r_4048_; 
v_res_4047_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__1(v___f_4044_, v_tr1_4045_, v_tr2_4046_);
v_r_4048_ = lean_box(v_res_4047_);
return v_r_4048_;
}
}
LEAN_EXPORT double l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__0(lean_object* v___x_4049_, double v___x_4050_, lean_object* v_tr_4051_){
_start:
{
lean_object* v___x_4052_; uint8_t v___x_4053_; 
v___x_4052_ = lean_array_get_size(v_tr_4051_);
v___x_4053_ = lean_nat_dec_lt(v___x_4049_, v___x_4052_);
if (v___x_4053_ == 0)
{
return v___x_4050_;
}
else
{
lean_object* v___x_4054_; lean_object* v_msg_4055_; lean_object* v___x_4056_; 
v___x_4054_ = lean_array_fget_borrowed(v_tr_4051_, v___x_4049_);
v_msg_4055_ = lean_ctor_get(v___x_4054_, 1);
v___x_4056_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f(v_msg_4055_);
if (!lean_is_scalar(v___x_4056_))
{
lean_object* v_val_4057_; double v___x_4058_; 
v_val_4057_ = lean_ctor_get(v___x_4056_, 0);
lean_inc(v_val_4057_);
lean_dec_ref_known(v___x_4056_, 1);
v___x_4058_ = lean_unbox_float(v_val_4057_);
lean_dec(v_val_4057_);
return v___x_4058_;
}
else
{
return v___x_4050_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__0___boxed(lean_object* v___x_4059_, lean_object* v___x_4060_, lean_object* v_tr_4061_){
_start:
{
double v___x_3768__boxed_4062_; double v_res_4063_; lean_object* v_r_4064_; 
v___x_3768__boxed_4062_ = lean_unbox_float(v___x_4060_);
lean_dec_ref(v___x_4060_);
v_res_4063_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__0(v___x_4059_, v___x_3768__boxed_4062_, v_tr_4061_);
lean_dec_ref(v_tr_4061_);
lean_dec(v___x_4059_);
v_r_4064_ = lean_box_float(v_res_4063_);
return v_r_4064_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg(lean_object* v_as_4068_, size_t v_lo_4069_, size_t v_hi_4070_, size_t v_i_4071_, size_t v_k_4072_){
_start:
{
uint8_t v___x_4073_; 
v___x_4073_ = lean_usize_dec_lt(v_k_4072_, v_hi_4070_);
if (v___x_4073_ == 0)
{
uint8_t v___x_4074_; 
v___x_4074_ = lean_usize_dec_eq(v_lo_4069_, v_hi_4070_);
if (v___x_4074_ == 0)
{
lean_object* v_as_4075_; uint8_t v___x_4076_; 
v_as_4075_ = lean_array_uswap(v_as_4068_, v_i_4071_, v_hi_4070_);
v___x_4076_ = lean_usize_dec_le(v_hi_4070_, v_i_4071_);
if (v___x_4076_ == 0)
{
lean_object* v___x_4077_; size_t v___x_4078_; size_t v___x_4079_; 
v___x_4077_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg(v_as_4075_, v_lo_4069_, v_i_4071_, v_lo_4069_, v_lo_4069_);
v___x_4078_ = ((size_t)1ULL);
v___x_4079_ = lean_usize_add(v_i_4071_, v___x_4078_);
v_as_4068_ = v___x_4077_;
v_lo_4069_ = v___x_4079_;
v_i_4071_ = v___x_4079_;
v_k_4072_ = v___x_4079_;
goto _start;
}
else
{
return v_as_4075_;
}
}
else
{
return v_as_4068_;
}
}
else
{
lean_object* v___f_4081_; lean_object* v___y_4083_; uint8_t v___x_4095_; 
v___f_4081_ = ((lean_object*)(l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___closed__0));
v___x_4095_ = lean_usize_dec_eq(v_k_4072_, v_lo_4069_);
if (v___x_4095_ == 0)
{
v___y_4083_ = v_as_4068_;
goto v___jp_4082_;
}
else
{
size_t v___x_4096_; size_t v___x_4097_; size_t v___x_4098_; size_t v_mid_4099_; lean_object* v___y_4101_; lean_object* v___y_4107_; lean_object* v___x_4112_; lean_object* v___x_4113_; uint8_t v___x_4114_; 
v___x_4096_ = lean_usize_sub(v_hi_4070_, v_lo_4069_);
v___x_4097_ = ((size_t)1ULL);
v___x_4098_ = lean_usize_shift_right(v___x_4096_, v___x_4097_);
v_mid_4099_ = lean_usize_add(v_lo_4069_, v___x_4098_);
v___x_4112_ = lean_array_uget_borrowed(v_as_4068_, v_mid_4099_);
v___x_4113_ = lean_array_uget_borrowed(v_as_4068_, v_lo_4069_);
lean_inc(v___x_4113_);
lean_inc(v___x_4112_);
v___x_4114_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__1(v___f_4081_, v___x_4112_, v___x_4113_);
if (v___x_4114_ == 0)
{
v___y_4107_ = v_as_4068_;
goto v___jp_4106_;
}
else
{
lean_object* v___x_4115_; 
v___x_4115_ = lean_array_uswap(v_as_4068_, v_lo_4069_, v_mid_4099_);
v___y_4107_ = v___x_4115_;
goto v___jp_4106_;
}
v___jp_4100_:
{
lean_object* v___x_4102_; lean_object* v___x_4103_; uint8_t v___x_4104_; 
v___x_4102_ = lean_array_uget_borrowed(v___y_4101_, v_mid_4099_);
v___x_4103_ = lean_array_uget_borrowed(v___y_4101_, v_hi_4070_);
lean_inc(v___x_4103_);
lean_inc(v___x_4102_);
v___x_4104_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__1(v___f_4081_, v___x_4102_, v___x_4103_);
if (v___x_4104_ == 0)
{
v___y_4083_ = v___y_4101_;
goto v___jp_4082_;
}
else
{
lean_object* v___x_4105_; 
v___x_4105_ = lean_array_uswap(v___y_4101_, v_mid_4099_, v_hi_4070_);
v___y_4083_ = v___x_4105_;
goto v___jp_4082_;
}
}
v___jp_4106_:
{
lean_object* v___x_4108_; lean_object* v___x_4109_; uint8_t v___x_4110_; 
v___x_4108_ = lean_array_uget_borrowed(v___y_4107_, v_hi_4070_);
v___x_4109_ = lean_array_uget_borrowed(v___y_4107_, v_lo_4069_);
lean_inc(v___x_4109_);
lean_inc(v___x_4108_);
v___x_4110_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__1(v___f_4081_, v___x_4108_, v___x_4109_);
if (v___x_4110_ == 0)
{
v___y_4101_ = v___y_4107_;
goto v___jp_4100_;
}
else
{
lean_object* v___x_4111_; 
v___x_4111_ = lean_array_uswap(v___y_4107_, v_lo_4069_, v_hi_4070_);
v___y_4101_ = v___x_4111_;
goto v___jp_4100_;
}
}
}
v___jp_4082_:
{
lean_object* v___x_4084_; lean_object* v___x_4085_; uint8_t v___x_4086_; 
v___x_4084_ = lean_array_uget_borrowed(v___y_4083_, v_k_4072_);
v___x_4085_ = lean_array_uget_borrowed(v___y_4083_, v_hi_4070_);
lean_inc(v___x_4085_);
lean_inc(v___x_4084_);
v___x_4086_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___lam__1(v___f_4081_, v___x_4084_, v___x_4085_);
if (v___x_4086_ == 0)
{
size_t v___x_4087_; size_t v___x_4088_; 
v___x_4087_ = ((size_t)1ULL);
v___x_4088_ = lean_usize_add(v_k_4072_, v___x_4087_);
v_as_4068_ = v___y_4083_;
v_k_4072_ = v___x_4088_;
goto _start;
}
else
{
lean_object* v___x_4090_; size_t v___x_4091_; size_t v___x_4092_; size_t v___x_4093_; 
v___x_4090_ = lean_array_uswap(v___y_4083_, v_i_4071_, v_k_4072_);
v___x_4091_ = ((size_t)1ULL);
v___x_4092_ = lean_usize_add(v_i_4071_, v___x_4091_);
v___x_4093_ = lean_usize_add(v_k_4072_, v___x_4091_);
v_as_4068_ = v___x_4090_;
v_i_4071_ = v___x_4092_;
v_k_4072_ = v___x_4093_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg___boxed(lean_object* v_as_4116_, lean_object* v_lo_4117_, lean_object* v_hi_4118_, lean_object* v_i_4119_, lean_object* v_k_4120_){
_start:
{
size_t v_lo_boxed_4121_; size_t v_hi_boxed_4122_; size_t v_i_boxed_4123_; size_t v_k_boxed_4124_; lean_object* v_res_4125_; 
v_lo_boxed_4121_ = lean_unbox_usize(v_lo_4117_);
lean_dec(v_lo_4117_);
v_hi_boxed_4122_ = lean_unbox_usize(v_hi_4118_);
lean_dec(v_hi_4118_);
v_i_boxed_4123_ = lean_unbox_usize(v_i_4119_);
lean_dec(v_i_4119_);
v_k_boxed_4124_ = lean_unbox_usize(v_k_4120_);
lean_dec(v_k_4120_);
v_res_4125_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg(v_as_4116_, v_lo_boxed_4121_, v_hi_boxed_4122_, v_i_boxed_4123_, v_k_boxed_4124_);
return v_res_4125_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___lam__1(lean_object* v___f_4126_, lean_object* v_tr1_4127_, lean_object* v_tr2_4128_){
_start:
{
lean_object* v___x_4129_; lean_object* v___x_4130_; double v___x_4131_; double v___x_4132_; uint8_t v___x_4133_; 
lean_inc_ref(v___f_4126_);
v___x_4129_ = lean_apply_1(v___f_4126_, v_tr1_4127_);
v___x_4130_ = lean_apply_1(v___f_4126_, v_tr2_4128_);
v___x_4131_ = lean_unbox_float(v___x_4129_);
lean_dec_ref(v___x_4129_);
v___x_4132_ = lean_unbox_float(v___x_4130_);
lean_dec_ref(v___x_4130_);
v___x_4133_ = lean_float_decLt(v___x_4131_, v___x_4132_);
return v___x_4133_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___lam__1___boxed(lean_object* v___f_4134_, lean_object* v_tr1_4135_, lean_object* v_tr2_4136_){
_start:
{
uint8_t v_res_4137_; lean_object* v_r_4138_; 
v_res_4137_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___lam__1(v___f_4134_, v_tr1_4135_, v_tr2_4136_);
v_r_4138_ = lean_box(v_res_4137_);
return v_r_4138_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__4(lean_object* v_as_4139_, size_t v_i_4140_, size_t v_stop_4141_, lean_object* v_b_4142_){
_start:
{
uint8_t v___x_4143_; 
v___x_4143_ = lean_usize_dec_eq(v_i_4140_, v_stop_4141_);
if (v___x_4143_ == 0)
{
lean_object* v___x_4144_; lean_object* v___x_4145_; size_t v___x_4146_; size_t v___x_4147_; 
v___x_4144_ = lean_array_uget_borrowed(v_as_4139_, v_i_4140_);
v___x_4145_ = l_Array_append___redArg(v_b_4142_, v___x_4144_);
v___x_4146_ = ((size_t)1ULL);
v___x_4147_ = lean_usize_add(v_i_4140_, v___x_4146_);
v_i_4140_ = v___x_4147_;
v_b_4142_ = v___x_4145_;
goto _start;
}
else
{
return v_b_4142_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__4___boxed(lean_object* v_as_4149_, lean_object* v_i_4150_, lean_object* v_stop_4151_, lean_object* v_b_4152_){
_start:
{
size_t v_i_boxed_4153_; size_t v_stop_boxed_4154_; lean_object* v_res_4155_; 
v_i_boxed_4153_ = lean_unbox_usize(v_i_4150_);
lean_dec(v_i_4150_);
v_stop_boxed_4154_ = lean_unbox_usize(v_stop_4151_);
lean_dec(v_stop_4151_);
v_res_4155_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__4(v_as_4149_, v_i_boxed_4153_, v_stop_boxed_4154_, v_b_4152_);
lean_dec_ref(v_as_4149_);
return v_res_4155_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Firefox_Profile_export_spec__2(lean_object* v_opts_4156_, lean_object* v_as_4157_, size_t v_sz_4158_, size_t v_i_4159_, lean_object* v_b_4160_){
_start:
{
uint8_t v___x_4162_; 
v___x_4162_ = lean_usize_dec_lt(v_i_4159_, v_sz_4158_);
if (v___x_4162_ == 0)
{
uint8_t v_tag_4163_; 
v_tag_4163_ = 0;
struct lean_results_1 _res = {v_b_4160_, v_tag_4163_};
return _res;
}
else
{
lean_object* v_toThread_4164_; lean_object* v_stringMap_4165_; lean_object* v_funcMap_4166_; lean_object* v_stackMap_4167_; double v_lastTime_4168_; lean_object* v_a_4169_; lean_object* v_thread_4171_; double v___x_4180_; uint8_t v___x_4181_; 
v_toThread_4164_ = lean_ctor_get(v_b_4160_, 0);
lean_inc_ref(v_toThread_4164_);
v_stringMap_4165_ = lean_ctor_get(v_b_4160_, 1);
v_funcMap_4166_ = lean_ctor_get(v_b_4160_, 2);
v_stackMap_4167_ = lean_ctor_get(v_b_4160_, 3);
v_lastTime_4168_ = lean_ctor_get_float(v_b_4160_, sizeof(void*)*4);
v_a_4169_ = lean_array_uget_borrowed(v_as_4157_, v_i_4159_);
v___x_4180_ = lean_float_of_bits(0ULL);
v___x_4181_ = lean_float_decLt(v___x_4180_, v_lastTime_4168_);
if (v___x_4181_ == 0)
{
lean_dec_ref(v_toThread_4164_);
v_thread_4171_ = v_b_4160_;
goto v___jp_4170_;
}
else
{
lean_object* v___x_4182_; 
v___x_4182_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_getFirstStart_x3f(v_a_4169_);
if (lean_obj_tag(v___x_4182_) == 1)
{
lean_object* v___x_4184_; uint8_t v_isShared_4185_; uint8_t v_isSharedCheck_4244_; 
lean_inc_ref(v_stackMap_4167_);
lean_inc_ref(v_funcMap_4166_);
lean_inc_ref(v_stringMap_4165_);
v_isSharedCheck_4244_ = !lean_is_exclusive(v_b_4160_);
if (v_isSharedCheck_4244_ == 0)
{
lean_object* v_unused_4245_; lean_object* v_unused_4246_; lean_object* v_unused_4247_; lean_object* v_unused_4248_; 
v_unused_4245_ = lean_ctor_get(v_b_4160_, 3);
lean_dec(v_unused_4245_);
v_unused_4246_ = lean_ctor_get(v_b_4160_, 2);
lean_dec(v_unused_4246_);
v_unused_4247_ = lean_ctor_get(v_b_4160_, 1);
lean_dec(v_unused_4247_);
v_unused_4248_ = lean_ctor_get(v_b_4160_, 0);
lean_dec(v_unused_4248_);
v___x_4184_ = v_b_4160_;
v_isShared_4185_ = v_isSharedCheck_4244_;
goto v_resetjp_4183_;
}
else
{
lean_dec(v_b_4160_);
v___x_4184_ = lean_box(0);
v_isShared_4185_ = v_isSharedCheck_4244_;
goto v_resetjp_4183_;
}
v_resetjp_4183_:
{
lean_object* v_samples_4186_; lean_object* v_val_4187_; lean_object* v_name_4188_; lean_object* v_processType_4189_; uint8_t v_isMainThread_4190_; lean_object* v_markers_4191_; lean_object* v_stackTable_4192_; lean_object* v_frameTable_4193_; lean_object* v_resourceTable_4194_; lean_object* v_nativeSymbols_4195_; lean_object* v_stringArray_4196_; lean_object* v_funcTable_4197_; lean_object* v___x_4199_; uint8_t v_isShared_4200_; uint8_t v_isSharedCheck_4242_; 
v_samples_4186_ = lean_ctor_get(v_toThread_4164_, 2);
lean_inc_ref(v_samples_4186_);
v_val_4187_ = lean_ctor_get(v___x_4182_, 0);
lean_inc(v_val_4187_);
lean_dec_ref_known(v___x_4182_, 1);
v_name_4188_ = lean_ctor_get(v_toThread_4164_, 0);
v_processType_4189_ = lean_ctor_get(v_toThread_4164_, 1);
v_isMainThread_4190_ = lean_ctor_get_uint8(v_toThread_4164_, sizeof(void*)*10);
v_markers_4191_ = lean_ctor_get(v_toThread_4164_, 3);
v_stackTable_4192_ = lean_ctor_get(v_toThread_4164_, 4);
v_frameTable_4193_ = lean_ctor_get(v_toThread_4164_, 5);
v_resourceTable_4194_ = lean_ctor_get(v_toThread_4164_, 6);
v_nativeSymbols_4195_ = lean_ctor_get(v_toThread_4164_, 7);
v_stringArray_4196_ = lean_ctor_get(v_toThread_4164_, 8);
v_funcTable_4197_ = lean_ctor_get(v_toThread_4164_, 9);
v_isSharedCheck_4242_ = !lean_is_exclusive(v_toThread_4164_);
if (v_isSharedCheck_4242_ == 0)
{
lean_object* v_unused_4243_; 
v_unused_4243_ = lean_ctor_get(v_toThread_4164_, 2);
lean_dec(v_unused_4243_);
v___x_4199_ = v_toThread_4164_;
v_isShared_4200_ = v_isSharedCheck_4242_;
goto v_resetjp_4198_;
}
else
{
lean_inc(v_funcTable_4197_);
lean_inc(v_stringArray_4196_);
lean_inc(v_nativeSymbols_4195_);
lean_inc(v_resourceTable_4194_);
lean_inc(v_frameTable_4193_);
lean_inc(v_stackTable_4192_);
lean_inc(v_markers_4191_);
lean_inc(v_processType_4189_);
lean_inc(v_name_4188_);
lean_dec(v_toThread_4164_);
v___x_4199_ = lean_box(0);
v_isShared_4200_ = v_isSharedCheck_4242_;
goto v_resetjp_4198_;
}
v_resetjp_4198_:
{
lean_object* v_stack_4201_; lean_object* v_time_4202_; lean_object* v_weight_4203_; lean_object* v_threadCPUDelta_4204_; lean_object* v_length_4205_; lean_object* v___x_4207_; uint8_t v_isShared_4208_; uint8_t v_isSharedCheck_4240_; 
v_stack_4201_ = lean_ctor_get(v_samples_4186_, 0);
v_time_4202_ = lean_ctor_get(v_samples_4186_, 1);
v_weight_4203_ = lean_ctor_get(v_samples_4186_, 2);
v_threadCPUDelta_4204_ = lean_ctor_get(v_samples_4186_, 4);
v_length_4205_ = lean_ctor_get(v_samples_4186_, 5);
v_isSharedCheck_4240_ = !lean_is_exclusive(v_samples_4186_);
if (v_isSharedCheck_4240_ == 0)
{
lean_object* v_unused_4241_; 
v_unused_4241_ = lean_ctor_get(v_samples_4186_, 3);
lean_dec(v_unused_4241_);
v___x_4207_ = v_samples_4186_;
v_isShared_4208_ = v_isSharedCheck_4240_;
goto v_resetjp_4206_;
}
else
{
lean_inc(v_length_4205_);
lean_inc(v_threadCPUDelta_4204_);
lean_inc(v_weight_4203_);
lean_inc(v_time_4202_);
lean_inc(v_stack_4201_);
lean_dec(v_samples_4186_);
v___x_4207_ = lean_box(0);
v_isShared_4208_ = v_isSharedCheck_4240_;
goto v_resetjp_4206_;
}
v_resetjp_4206_:
{
lean_object* v___x_4209_; lean_object* v___x_4210_; lean_object* v___x_4211_; double v___x_4212_; double v___x_4213_; lean_object* v___x_4214_; lean_object* v___x_4215_; double v___x_4216_; double v___x_4217_; lean_object* v___x_4218_; lean_object* v___x_4219_; lean_object* v___x_4220_; lean_object* v___x_4221_; lean_object* v___x_4222_; lean_object* v___x_4223_; lean_object* v___x_4224_; lean_object* v___x_4225_; lean_object* v___x_4226_; lean_object* v___x_4227_; lean_object* v___x_4228_; lean_object* v___x_4229_; lean_object* v___x_4230_; lean_object* v___x_4232_; 
v___x_4209_ = lean_unsigned_to_nat(0u);
v___x_4210_ = lean_array_push(v_stack_4201_, v___x_4209_);
v___x_4211_ = lean_array_push(v___x_4210_, v___x_4209_);
v___x_4212_ = lean_float_of_bits(4652007308841189376ULL);
v___x_4213_ = lean_float_mul(v_lastTime_4168_, v___x_4212_);
v___x_4214_ = lean_box_float(v___x_4213_);
v___x_4215_ = lean_array_push(v_time_4202_, v___x_4214_);
v___x_4216_ = lean_unbox_float(v_val_4187_);
lean_dec(v_val_4187_);
v___x_4217_ = lean_float_mul(v___x_4216_, v___x_4212_);
v___x_4218_ = lean_box_float(v___x_4217_);
v___x_4219_ = lean_array_push(v___x_4215_, v___x_4218_);
v___x_4220_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___boxed__const__1));
v___x_4221_ = lean_array_push(v_weight_4203_, v___x_4220_);
v___x_4222_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___boxed__const__1));
v___x_4223_ = lean_array_push(v___x_4221_, v___x_4222_);
v___x_4224_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___closed__0));
v___x_4225_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___boxed__const__1));
v___x_4226_ = lean_array_push(v_threadCPUDelta_4204_, v___x_4225_);
v___x_4227_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___boxed__const__1));
v___x_4228_ = lean_array_push(v___x_4226_, v___x_4227_);
v___x_4229_ = lean_unsigned_to_nat(2u);
v___x_4230_ = lean_nat_add(v_length_4205_, v___x_4229_);
lean_dec(v_length_4205_);
if (v_isShared_4208_ == 0)
{
lean_ctor_set(v___x_4207_, 5, v___x_4230_);
lean_ctor_set(v___x_4207_, 4, v___x_4228_);
lean_ctor_set(v___x_4207_, 3, v___x_4224_);
lean_ctor_set(v___x_4207_, 2, v___x_4223_);
lean_ctor_set(v___x_4207_, 1, v___x_4219_);
lean_ctor_set(v___x_4207_, 0, v___x_4211_);
v___x_4232_ = v___x_4207_;
goto v_reusejp_4231_;
}
else
{
lean_object* v_reuseFailAlloc_4239_; 
v_reuseFailAlloc_4239_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_4239_, 0, v___x_4211_);
lean_ctor_set(v_reuseFailAlloc_4239_, 1, v___x_4219_);
lean_ctor_set(v_reuseFailAlloc_4239_, 2, v___x_4223_);
lean_ctor_set(v_reuseFailAlloc_4239_, 3, v___x_4224_);
lean_ctor_set(v_reuseFailAlloc_4239_, 4, v___x_4228_);
lean_ctor_set(v_reuseFailAlloc_4239_, 5, v___x_4230_);
v___x_4232_ = v_reuseFailAlloc_4239_;
goto v_reusejp_4231_;
}
v_reusejp_4231_:
{
lean_object* v___x_4234_; 
if (v_isShared_4200_ == 0)
{
lean_ctor_set(v___x_4199_, 2, v___x_4232_);
v___x_4234_ = v___x_4199_;
goto v_reusejp_4233_;
}
else
{
lean_object* v_reuseFailAlloc_4238_; 
v_reuseFailAlloc_4238_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_4238_, 0, v_name_4188_);
lean_ctor_set(v_reuseFailAlloc_4238_, 1, v_processType_4189_);
lean_ctor_set(v_reuseFailAlloc_4238_, 2, v___x_4232_);
lean_ctor_set(v_reuseFailAlloc_4238_, 3, v_markers_4191_);
lean_ctor_set(v_reuseFailAlloc_4238_, 4, v_stackTable_4192_);
lean_ctor_set(v_reuseFailAlloc_4238_, 5, v_frameTable_4193_);
lean_ctor_set(v_reuseFailAlloc_4238_, 6, v_resourceTable_4194_);
lean_ctor_set(v_reuseFailAlloc_4238_, 7, v_nativeSymbols_4195_);
lean_ctor_set(v_reuseFailAlloc_4238_, 8, v_stringArray_4196_);
lean_ctor_set(v_reuseFailAlloc_4238_, 9, v_funcTable_4197_);
lean_ctor_set_uint8(v_reuseFailAlloc_4238_, sizeof(void*)*10, v_isMainThread_4190_);
v___x_4234_ = v_reuseFailAlloc_4238_;
goto v_reusejp_4233_;
}
v_reusejp_4233_:
{
lean_object* v___x_4236_; 
if (v_isShared_4185_ == 0)
{
lean_ctor_set(v___x_4184_, 0, v___x_4234_);
v___x_4236_ = v___x_4184_;
goto v_reusejp_4235_;
}
else
{
lean_object* v_reuseFailAlloc_4237_; 
v_reuseFailAlloc_4237_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v_reuseFailAlloc_4237_, 0, v___x_4234_);
lean_ctor_set(v_reuseFailAlloc_4237_, 1, v_stringMap_4165_);
lean_ctor_set(v_reuseFailAlloc_4237_, 2, v_funcMap_4166_);
lean_ctor_set(v_reuseFailAlloc_4237_, 3, v_stackMap_4167_);
lean_ctor_set_float(v_reuseFailAlloc_4237_, sizeof(void*)*4, v_lastTime_4168_);
v___x_4236_ = v_reuseFailAlloc_4237_;
goto v_reusejp_4235_;
}
v_reusejp_4235_:
{
v_thread_4171_ = v___x_4236_;
goto v___jp_4170_;
}
}
}
}
}
}
}
else
{
lean_dec(v___x_4182_);
lean_dec_ref(v_toThread_4164_);
v_thread_4171_ = v_b_4160_;
goto v___jp_4170_;
}
}
v___jp_4170_:
{
lean_object* v___x_4172_; uint8_t v___x_4173_; lean_object* v___y_4174_; uint8_t v___y_4175_; 
v___x_4172_ = l_Lean_trace_profiler_output_pp;
v___x_4173_ = l_Lean_Option_get___at___00Lean_Firefox_Profile_export_spec__1(v_opts_4156_, v___x_4172_);
lean_inc(v_a_4169_);
{
struct lean_results_1 _res = l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace(v___x_4173_, v_thread_4171_, v_a_4169_);
v___y_4174_ = _res.v0;
v___y_4175_ = _res.v1;
}
if (v___y_4175_ == 0)
{
size_t v___x_4176_; size_t v___x_4177_; 
v___x_4176_ = ((size_t)1ULL);
v___x_4177_ = lean_usize_add(v_i_4159_, v___x_4176_);
v_i_4159_ = v___x_4177_;
v_b_4160_ = v___y_4174_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_4174_, v___y_4175_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Firefox_Profile_export_spec__2___boxed(lean_object* v_opts_4249_, lean_object* v_as_4250_, lean_object* v_sz_4251_, lean_object* v_i_4252_, lean_object* v_b_4253_, lean_object* v___y_4254_){
_start:
{
size_t v_sz_boxed_4255_; size_t v_i_boxed_4256_; lean_object* v_res_4257_; 
v_sz_boxed_4255_ = lean_unbox_usize(v_sz_4251_);
lean_dec(v_sz_4251_);
v_i_boxed_4256_ = lean_unbox_usize(v_i_4252_);
lean_dec(v_i_4252_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Firefox_Profile_export_spec__2(v_opts_4249_, v_as_4250_, v_sz_boxed_4255_, v_i_boxed_4256_, v_b_4253_);
v_res_4257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4257_, 0, _res.v0);
}
lean_dec_ref(v_as_4250_);
lean_dec_ref(v_opts_4249_);
return v_res_4257_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__5(size_t v_sz_4258_, size_t v_i_4259_, lean_object* v_bs_4260_){
_start:
{
uint8_t v___x_4261_; 
v___x_4261_ = lean_usize_dec_lt(v_i_4259_, v_sz_4258_);
if (v___x_4261_ == 0)
{
return v_bs_4260_;
}
else
{
lean_object* v_v_4262_; lean_object* v_traces_4263_; lean_object* v___x_4264_; lean_object* v_bs_x27_4265_; lean_object* v___x_4266_; size_t v___x_4267_; size_t v___x_4268_; lean_object* v___x_4269_; 
v_v_4262_ = lean_array_uget_borrowed(v_bs_4260_, v_i_4259_);
v_traces_4263_ = lean_ctor_get(v_v_4262_, 0);
lean_inc_ref(v_traces_4263_);
v___x_4264_ = lean_unsigned_to_nat(0u);
v_bs_x27_4265_ = lean_array_uset(v_bs_4260_, v_i_4259_, v___x_4264_);
v___x_4266_ = l_Lean_PersistentArray_toArray___redArg(v_traces_4263_);
lean_dec_ref(v_traces_4263_);
v___x_4267_ = ((size_t)1ULL);
v___x_4268_ = lean_usize_add(v_i_4259_, v___x_4267_);
v___x_4269_ = lean_array_uset(v_bs_x27_4265_, v_i_4259_, v___x_4266_);
v_i_4259_ = v___x_4268_;
v_bs_4260_ = v___x_4269_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__5___boxed(lean_object* v_sz_4271_, lean_object* v_i_4272_, lean_object* v_bs_4273_){
_start:
{
size_t v_sz_boxed_4274_; size_t v_i_boxed_4275_; lean_object* v_res_4276_; 
v_sz_boxed_4274_ = lean_unbox_usize(v_sz_4271_);
lean_dec(v_sz_4271_);
v_i_boxed_4275_ = lean_unbox_usize(v_i_4272_);
lean_dec(v_i_4272_);
v_res_4276_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__5(v_sz_boxed_4274_, v_i_boxed_4275_, v_bs_4273_);
return v_res_4276_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__3(size_t v_sz_4277_, size_t v_i_4278_, lean_object* v_bs_4279_){
_start:
{
uint8_t v___x_4280_; 
v___x_4280_ = lean_usize_dec_lt(v_i_4278_, v_sz_4277_);
if (v___x_4280_ == 0)
{
return v_bs_4279_;
}
else
{
lean_object* v_v_4281_; lean_object* v_msg_4282_; lean_object* v___x_4283_; lean_object* v_bs_x27_4284_; size_t v___x_4285_; size_t v___x_4286_; lean_object* v___x_4287_; 
v_v_4281_ = lean_array_uget_borrowed(v_bs_4279_, v_i_4278_);
v_msg_4282_ = lean_ctor_get(v_v_4281_, 1);
lean_inc_ref(v_msg_4282_);
v___x_4283_ = lean_unsigned_to_nat(0u);
v_bs_x27_4284_ = lean_array_uset(v_bs_4279_, v_i_4278_, v___x_4283_);
v___x_4285_ = ((size_t)1ULL);
v___x_4286_ = lean_usize_add(v_i_4278_, v___x_4285_);
v___x_4287_ = lean_array_uset(v_bs_x27_4284_, v_i_4278_, v_msg_4282_);
v_i_4278_ = v___x_4286_;
v_bs_4279_ = v___x_4287_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__3___boxed(lean_object* v_sz_4289_, lean_object* v_i_4290_, lean_object* v_bs_4291_){
_start:
{
size_t v_sz_boxed_4292_; size_t v_i_boxed_4293_; lean_object* v_res_4294_; 
v_sz_boxed_4292_ = lean_unbox_usize(v_sz_4289_);
lean_dec(v_sz_4289_);
v_i_boxed_4293_ = lean_unbox_usize(v_i_4290_);
lean_dec(v_i_4290_);
v_res_4294_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__3(v_sz_boxed_4292_, v_i_boxed_4293_, v_bs_4291_);
return v_res_4294_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__6(void){
_start:
{
lean_object* v___x_4305_; lean_object* v___x_4306_; lean_object* v___x_4307_; 
v___x_4305_ = lean_box(0);
v___x_4306_ = lean_unsigned_to_nat(16u);
v___x_4307_ = lean_mk_array(v___x_4306_, v___x_4305_);
return v___x_4307_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7(void){
_start:
{
lean_object* v___x_4308_; lean_object* v___x_4309_; lean_object* v___x_4310_; 
v___x_4308_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__6, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__6);
v___x_4309_ = lean_unsigned_to_nat(0u);
v___x_4310_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4310_, 0, v___x_4309_);
lean_ctor_set(v___x_4310_, 1, v___x_4308_);
return v___x_4310_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7(lean_object* v_opts_4316_, double v_startTime_4317_, double v___x_4318_, lean_object* v_name_4319_, size_t v_sz_4320_, size_t v_i_4321_, lean_object* v_bs_4322_){
_start:
{
uint8_t v___x_4324_; 
v___x_4324_ = lean_usize_dec_lt(v_i_4321_, v_sz_4320_);
if (v___x_4324_ == 0)
{
uint8_t v_tag_4325_; 
lean_dec_ref(v_name_4319_);
v_tag_4325_ = 0;
struct lean_results_1 _res = {v_bs_4322_, v_tag_4325_};
return _res;
}
else
{
lean_object* v_v_4326_; lean_object* v_fst_4327_; lean_object* v_snd_4328_; lean_object* v___x_4329_; lean_object* v_bs_x27_4330_; lean_object* v___y_4332_; lean_object* v_traces_4333_; uint64_t v___x_4344_; uint64_t v___x_4345_; uint8_t v___x_4346_; lean_object* v___y_4348_; lean_object* v___y_4349_; lean_object* v___y_4363_; lean_object* v___y_4364_; lean_object* v___y_4372_; lean_object* v___y_4373_; lean_object* v___y_4374_; lean_object* v___y_4375_; lean_object* v___y_4376_; lean_object* v___y_4377_; lean_object* v___y_4386_; lean_object* v___y_4387_; lean_object* v___y_4388_; lean_object* v___y_4389_; lean_object* v___y_4390_; lean_object* v___y_4391_; lean_object* v___y_4394_; 
v_v_4326_ = lean_array_uget_borrowed(v_bs_4322_, v_i_4321_);
v_fst_4327_ = lean_ctor_get(v_v_4326_, 0);
lean_inc(v_fst_4327_);
v_snd_4328_ = lean_ctor_get(v_v_4326_, 1);
lean_inc(v_snd_4328_);
v___x_4329_ = lean_unsigned_to_nat(0u);
v_bs_x27_4330_ = lean_array_uset(v_bs_4322_, v_i_4321_, v___x_4329_);
v___x_4344_ = 0ULL;
v___x_4345_ = lean_unbox_uint64(v_fst_4327_);
v___x_4346_ = lean_uint64_dec_eq(v___x_4345_, v___x_4344_);
if (v___x_4346_ == 0)
{
uint64_t v___x_4425_; lean_object* v___x_4426_; lean_object* v___x_4427_; 
v___x_4425_ = lean_unbox_uint64(v_fst_4327_);
lean_dec(v_fst_4327_);
v___x_4426_ = lean_uint64_to_nat(v___x_4425_);
v___x_4427_ = l_Nat_reprFast(v___x_4426_);
lean_dec(v___x_4426_);
v___y_4394_ = v___x_4427_;
goto v___jp_4393_;
}
else
{
lean_dec(v_fst_4327_);
lean_inc_ref(v_name_4319_);
v___y_4394_ = v_name_4319_;
goto v___jp_4393_;
}
v___jp_4331_:
{
size_t v_sz_4334_; size_t v___x_4335_; lean_object* v___y_4336_; uint8_t v___y_4337_; 
v_sz_4334_ = lean_array_size(v_traces_4333_);
v___x_4335_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Firefox_Profile_export_spec__2(v_opts_4316_, v_traces_4333_, v_sz_4334_, v___x_4335_, v___y_4332_);
v___y_4336_ = _res.v0;
v___y_4337_ = _res.v1;
}
lean_dec_ref(v_traces_4333_);
if (v___y_4337_ == 0)
{
size_t v___x_4338_; size_t v___x_4339_; lean_object* v___x_4340_; 
v___x_4338_ = ((size_t)1ULL);
v___x_4339_ = lean_usize_add(v_i_4321_, v___x_4338_);
v___x_4340_ = lean_array_uset(v_bs_x27_4330_, v_i_4321_, v___y_4336_);
v_i_4321_ = v___x_4339_;
v_bs_4322_ = v___x_4340_;
goto _start;
}
else
{
uint8_t v_tag_4343_; 
lean_dec_ref(v_bs_x27_4330_);
lean_dec_ref(v_name_4319_);
v_tag_4343_ = 1;
struct lean_results_1 _res = {v___y_4336_, v_tag_4343_};
return _res;
}
}
v___jp_4347_:
{
size_t v_sz_4350_; size_t v___x_4351_; lean_object* v___x_4352_; 
v_sz_4350_ = lean_array_size(v___y_4349_);
v___x_4351_ = ((size_t)0ULL);
v___x_4352_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__3(v_sz_4350_, v___x_4351_, v___y_4349_);
if (v___x_4346_ == 0)
{
v___y_4332_ = v___y_4348_;
v_traces_4333_ = v___x_4352_;
goto v___jp_4331_;
}
else
{
lean_object* v___x_4353_; lean_object* v___x_4354_; lean_object* v___x_4355_; lean_object* v___x_4356_; lean_object* v___x_4357_; lean_object* v___x_4358_; lean_object* v___x_4359_; lean_object* v___x_4360_; lean_object* v___x_4361_; 
v___x_4353_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__1));
v___x_4354_ = lean_box(0);
v___x_4355_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__2));
v___x_4356_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_4356_, 0, v___x_4353_);
lean_ctor_set(v___x_4356_, 1, v___x_4354_);
lean_ctor_set(v___x_4356_, 2, v___x_4355_);
lean_ctor_set_float(v___x_4356_, sizeof(void*)*3, v_startTime_4317_);
lean_ctor_set_float(v___x_4356_, sizeof(void*)*3 + 8, v___x_4318_);
lean_ctor_set_uint8(v___x_4356_, sizeof(void*)*3 + 16, v___x_4346_);
v___x_4357_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__4));
v___x_4358_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_4358_, 0, v___x_4356_);
lean_ctor_set(v___x_4358_, 1, v___x_4357_);
lean_ctor_set(v___x_4358_, 2, v___x_4352_);
v___x_4359_ = lean_unsigned_to_nat(1u);
v___x_4360_ = lean_mk_empty_array_with_capacity(v___x_4359_);
v___x_4361_ = lean_array_push(v___x_4360_, v___x_4358_);
v___y_4332_ = v___y_4348_;
v_traces_4333_ = v___x_4361_;
goto v___jp_4331_;
}
}
v___jp_4362_:
{
lean_object* v___x_4365_; lean_object* v___x_4366_; uint8_t v___x_4367_; 
v___x_4365_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__5));
v___x_4366_ = lean_array_get_size(v___y_4364_);
v___x_4367_ = lean_nat_dec_lt(v___x_4329_, v___x_4366_);
if (v___x_4367_ == 0)
{
lean_dec_ref(v___y_4364_);
v___y_4348_ = v___y_4363_;
v___y_4349_ = v___x_4365_;
goto v___jp_4347_;
}
else
{
size_t v___x_4368_; size_t v___x_4369_; lean_object* v___x_4370_; 
v___x_4368_ = ((size_t)0ULL);
v___x_4369_ = lean_usize_of_nat(v___x_4366_);
v___x_4370_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__4(v___y_4364_, v___x_4368_, v___x_4369_, v___x_4365_);
lean_dec_ref(v___y_4364_);
v___y_4348_ = v___y_4363_;
v___y_4349_ = v___x_4370_;
goto v___jp_4347_;
}
}
v___jp_4371_:
{
size_t v___x_4378_; lean_object* v___x_4379_; uint8_t v___x_4380_; 
v___x_4378_ = lean_usize_of_nat(v___y_4372_);
v___x_4379_ = lean_usize_to_nat(v___x_4378_);
v___x_4380_ = lean_nat_dec_eq(v___x_4379_, v___y_4372_);
lean_dec(v___x_4379_);
if (v___x_4380_ == 0)
{
lean_object* v___x_4381_; 
lean_inc_ref(v___y_4374_);
v___x_4381_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___y_4374_, v___y_4372_, v___y_4373_, v___y_4376_, v___y_4377_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_4377_);
lean_dec(v___y_4372_);
v___y_4363_ = v___y_4375_;
v___y_4364_ = v___x_4381_;
goto v___jp_4362_;
}
else
{
size_t v_lo_4382_; size_t v_hi_4383_; lean_object* v___x_4384_; 
lean_dec(v___y_4372_);
v_lo_4382_ = lean_usize_of_nat(v___y_4376_);
lean_dec(v___y_4376_);
v_hi_4383_ = lean_usize_of_nat(v___y_4377_);
lean_dec(v___y_4377_);
v___x_4384_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg(v___y_4373_, v_lo_4382_, v_hi_4383_, v_lo_4382_, v_lo_4382_);
v___y_4363_ = v___y_4375_;
v___y_4364_ = v___x_4384_;
goto v___jp_4362_;
}
}
v___jp_4385_:
{
uint8_t v___x_4392_; 
v___x_4392_ = lean_nat_dec_le(v___y_4391_, v___y_4387_);
if (v___x_4392_ == 0)
{
lean_dec(v___y_4387_);
lean_inc(v___y_4391_);
v___y_4372_ = v___y_4386_;
v___y_4373_ = v___y_4388_;
v___y_4374_ = v___y_4389_;
v___y_4375_ = v___y_4390_;
v___y_4376_ = v___y_4391_;
v___y_4377_ = v___y_4391_;
goto v___jp_4371_;
}
else
{
v___y_4372_ = v___y_4386_;
v___y_4373_ = v___y_4388_;
v___y_4374_ = v___y_4389_;
v___y_4375_ = v___y_4390_;
v___y_4376_ = v___y_4391_;
v___y_4377_ = v___y_4387_;
goto v___jp_4371_;
}
}
v___jp_4393_:
{
lean_object* v___x_4395_; lean_object* v_name_4396_; lean_object* v_processType_4397_; lean_object* v_samples_4398_; lean_object* v_markers_4399_; lean_object* v_stackTable_4400_; lean_object* v_frameTable_4401_; lean_object* v_resourceTable_4402_; lean_object* v_nativeSymbols_4403_; lean_object* v_stringArray_4404_; lean_object* v_funcTable_4405_; lean_object* v___x_4407_; uint8_t v_isShared_4408_; uint8_t v_isSharedCheck_4424_; 
v___x_4395_ = l_Lean_Firefox_Thread_new(v___y_4394_);
v_name_4396_ = lean_ctor_get(v___x_4395_, 0);
v_processType_4397_ = lean_ctor_get(v___x_4395_, 1);
v_samples_4398_ = lean_ctor_get(v___x_4395_, 2);
v_markers_4399_ = lean_ctor_get(v___x_4395_, 3);
v_stackTable_4400_ = lean_ctor_get(v___x_4395_, 4);
v_frameTable_4401_ = lean_ctor_get(v___x_4395_, 5);
v_resourceTable_4402_ = lean_ctor_get(v___x_4395_, 6);
v_nativeSymbols_4403_ = lean_ctor_get(v___x_4395_, 7);
v_stringArray_4404_ = lean_ctor_get(v___x_4395_, 8);
v_funcTable_4405_ = lean_ctor_get(v___x_4395_, 9);
v_isSharedCheck_4424_ = !lean_is_exclusive(v___x_4395_);
if (v_isSharedCheck_4424_ == 0)
{
v___x_4407_ = v___x_4395_;
v_isShared_4408_ = v_isSharedCheck_4424_;
goto v_resetjp_4406_;
}
else
{
lean_inc(v_funcTable_4405_);
lean_inc(v_stringArray_4404_);
lean_inc(v_nativeSymbols_4403_);
lean_inc(v_resourceTable_4402_);
lean_inc(v_frameTable_4401_);
lean_inc(v_stackTable_4400_);
lean_inc(v_markers_4399_);
lean_inc(v_samples_4398_);
lean_inc(v_processType_4397_);
lean_inc(v_name_4396_);
lean_dec(v___x_4395_);
v___x_4407_ = lean_box(0);
v_isShared_4408_ = v_isSharedCheck_4424_;
goto v_resetjp_4406_;
}
v_resetjp_4406_:
{
lean_object* v___x_4410_; 
if (v_isShared_4408_ == 0)
{
v___x_4410_ = v___x_4407_;
goto v_reusejp_4409_;
}
else
{
lean_object* v_reuseFailAlloc_4423_; 
v_reuseFailAlloc_4423_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_4423_, 0, v_name_4396_);
lean_ctor_set(v_reuseFailAlloc_4423_, 1, v_processType_4397_);
lean_ctor_set(v_reuseFailAlloc_4423_, 2, v_samples_4398_);
lean_ctor_set(v_reuseFailAlloc_4423_, 3, v_markers_4399_);
lean_ctor_set(v_reuseFailAlloc_4423_, 4, v_stackTable_4400_);
lean_ctor_set(v_reuseFailAlloc_4423_, 5, v_frameTable_4401_);
lean_ctor_set(v_reuseFailAlloc_4423_, 6, v_resourceTable_4402_);
lean_ctor_set(v_reuseFailAlloc_4423_, 7, v_nativeSymbols_4403_);
lean_ctor_set(v_reuseFailAlloc_4423_, 8, v_stringArray_4404_);
lean_ctor_set(v_reuseFailAlloc_4423_, 9, v_funcTable_4405_);
v___x_4410_ = v_reuseFailAlloc_4423_;
goto v_reusejp_4409_;
}
v_reusejp_4409_:
{
lean_object* v___x_4411_; double v___x_4412_; lean_object* v___x_4413_; size_t v_sz_4414_; size_t v___x_4415_; lean_object* v___x_4416_; lean_object* v___x_4417_; uint8_t v___x_4418_; 
lean_ctor_set_uint8(v___x_4410_, sizeof(void*)*10, v___x_4346_);
v___x_4411_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7);
v___x_4412_ = lean_float_of_bits(0ULL);
v___x_4413_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v___x_4413_, 0, v___x_4410_);
lean_ctor_set(v___x_4413_, 1, v___x_4411_);
lean_ctor_set(v___x_4413_, 2, v___x_4411_);
lean_ctor_set(v___x_4413_, 3, v___x_4411_);
lean_ctor_set_float(v___x_4413_, sizeof(void*)*4, v___x_4412_);
v_sz_4414_ = lean_array_size(v_snd_4328_);
v___x_4415_ = ((size_t)0ULL);
v___x_4416_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__5(v_sz_4414_, v___x_4415_, v_snd_4328_);
v___x_4417_ = lean_array_get_size(v___x_4416_);
v___x_4418_ = lean_nat_dec_eq(v___x_4417_, v___x_4329_);
if (v___x_4418_ == 0)
{
lean_object* v___f_4419_; lean_object* v___x_4420_; lean_object* v___x_4421_; uint8_t v___x_4422_; 
v___f_4419_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__9));
v___x_4420_ = lean_unsigned_to_nat(1u);
v___x_4421_ = lean_nat_sub(v___x_4417_, v___x_4420_);
v___x_4422_ = lean_nat_dec_le(v___x_4329_, v___x_4421_);
if (v___x_4422_ == 0)
{
lean_inc(v___x_4421_);
v___y_4386_ = v___x_4417_;
v___y_4387_ = v___x_4421_;
v___y_4388_ = v___x_4416_;
v___y_4389_ = v___f_4419_;
v___y_4390_ = v___x_4413_;
v___y_4391_ = v___x_4421_;
goto v___jp_4385_;
}
else
{
v___y_4386_ = v___x_4417_;
v___y_4387_ = v___x_4421_;
v___y_4388_ = v___x_4416_;
v___y_4389_ = v___f_4419_;
v___y_4390_ = v___x_4413_;
v___y_4391_ = v___x_4329_;
goto v___jp_4385_;
}
}
else
{
v___y_4363_ = v___x_4413_;
v___y_4364_ = v___x_4416_;
goto v___jp_4362_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___boxed(lean_object* v_opts_4428_, lean_object* v_startTime_4429_, lean_object* v___x_4430_, lean_object* v_name_4431_, lean_object* v_sz_4432_, lean_object* v_i_4433_, lean_object* v_bs_4434_, lean_object* v___y_4435_){
_start:
{
double v_startTime_boxed_4436_; double v___x_4123__boxed_4437_; size_t v_sz_boxed_4438_; size_t v_i_boxed_4439_; lean_object* v_res_4440_; 
v_startTime_boxed_4436_ = lean_unbox_float(v_startTime_4429_);
lean_dec_ref(v_startTime_4429_);
v___x_4123__boxed_4437_ = lean_unbox_float(v___x_4430_);
lean_dec_ref(v___x_4430_);
v_sz_boxed_4438_ = lean_unbox_usize(v_sz_4432_);
lean_dec(v_sz_4432_);
v_i_boxed_4439_ = lean_unbox_usize(v_i_4433_);
lean_dec(v_i_4433_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7(v_opts_4428_, v_startTime_boxed_4436_, v___x_4123__boxed_4437_, v_name_4431_, v_sz_boxed_4438_, v_i_boxed_4439_, v_bs_4434_);
v_res_4440_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4440_, 0, _res.v0);
}
lean_dec_ref(v_opts_4428_);
return v_res_4440_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2___redArg(uint64_t v_a_4441_, lean_object* v_x_4442_){
_start:
{
if (!lean_is_scalar(v_x_4442_))
{
lean_object* v_key_4444_; lean_object* v_tail_4445_; uint64_t v___x_4446_; uint8_t v___x_4447_; 
v_key_4444_ = lean_ctor_get(v_x_4442_, 0);
v_tail_4445_ = lean_ctor_get(v_x_4442_, 2);
v___x_4446_ = lean_unbox_uint64(v_key_4444_);
v___x_4447_ = lean_uint64_dec_eq(v___x_4446_, v_a_4441_);
if (v___x_4447_ == 0)
{
v_x_4442_ = v_tail_4445_;
goto _start;
}
else
{
return v___x_4447_;
}
}
else
{
uint8_t v___x_4443_; 
v___x_4443_ = 0;
return v___x_4443_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_a_4449_, lean_object* v_x_4450_){
_start:
{
uint64_t v_a_boxed_4451_; uint8_t v_res_4452_; lean_object* v_r_4453_; 
v_a_boxed_4451_ = lean_unbox_uint64(v_a_4449_);
lean_dec_ref(v_a_4449_);
v_res_4452_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2___redArg(v_a_boxed_4451_, v_x_4450_);
lean_dec(v_x_4450_);
v_r_4453_ = lean_box(v_res_4452_);
return v_r_4453_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___lam__0(lean_object* v_a_4456_, lean_object* v_x_4457_){
_start:
{
lean_object* v___y_4459_; 
if (!lean_is_scalar(v_x_4457_))
{
lean_object* v_val_4463_; 
v_val_4463_ = lean_ctor_get(v_x_4457_, 0);
lean_inc(v_val_4463_);
lean_dec_ref_known(v_x_4457_, 1);
v___y_4459_ = v_val_4463_;
goto v___jp_4458_;
}
else
{
lean_object* v___x_4462_; 
v___x_4462_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___lam__0___closed__0));
v___y_4459_ = v___x_4462_;
goto v___jp_4458_;
}
v___jp_4458_:
{
lean_object* v___x_4460_; lean_object* v___x_4461_; 
v___x_4460_ = lean_array_push(v___y_4459_, v_a_4456_);
v___x_4461_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4461_, 0, v___x_4460_);
return v___x_4461_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg(lean_object* v_a_4464_, uint64_t v_a_4465_, lean_object* v_x_4466_){
_start:
{
if (!lean_is_scalar(v_x_4466_))
{
lean_object* v_key_4472_; lean_object* v_value_4473_; lean_object* v_tail_4474_; lean_object* v___x_4476_; uint8_t v_isShared_4477_; uint8_t v_isSharedCheck_4491_; 
v_key_4472_ = lean_ctor_get(v_x_4466_, 0);
v_value_4473_ = lean_ctor_get(v_x_4466_, 1);
v_tail_4474_ = lean_ctor_get(v_x_4466_, 2);
v_isSharedCheck_4491_ = !lean_is_exclusive(v_x_4466_);
if (v_isSharedCheck_4491_ == 0)
{
v___x_4476_ = v_x_4466_;
v_isShared_4477_ = v_isSharedCheck_4491_;
goto v_resetjp_4475_;
}
else
{
lean_inc(v_tail_4474_);
lean_inc(v_value_4473_);
lean_inc(v_key_4472_);
lean_dec(v_x_4466_);
v___x_4476_ = lean_box(0);
v_isShared_4477_ = v_isSharedCheck_4491_;
goto v_resetjp_4475_;
}
v_resetjp_4475_:
{
uint64_t v___x_4478_; uint8_t v___x_4479_; 
v___x_4478_ = lean_unbox_uint64(v_key_4472_);
v___x_4479_ = lean_uint64_dec_eq(v___x_4478_, v_a_4465_);
if (v___x_4479_ == 0)
{
lean_object* v_tail_4480_; lean_object* v___x_4482_; 
v_tail_4480_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg(v_a_4464_, v_a_4465_, v_tail_4474_);
if (v_isShared_4477_ == 0)
{
lean_ctor_set(v___x_4476_, 2, v_tail_4480_);
v___x_4482_ = v___x_4476_;
goto v_reusejp_4481_;
}
else
{
lean_object* v_reuseFailAlloc_4483_; 
v_reuseFailAlloc_4483_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4483_, 0, v_key_4472_);
lean_ctor_set(v_reuseFailAlloc_4483_, 1, v_value_4473_);
lean_ctor_set(v_reuseFailAlloc_4483_, 2, v_tail_4480_);
v___x_4482_ = v_reuseFailAlloc_4483_;
goto v_reusejp_4481_;
}
v_reusejp_4481_:
{
return v___x_4482_;
}
}
else
{
lean_object* v___x_4484_; lean_object* v___x_4485_; lean_object* v_val_4486_; lean_object* v___x_4487_; lean_object* v___x_4489_; 
lean_dec(v_key_4472_);
v___x_4484_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4484_, 0, v_value_4473_);
v___x_4485_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___lam__0(v_a_4464_, v___x_4484_);
v_val_4486_ = lean_ctor_get(v___x_4485_, 0);
lean_inc(v_val_4486_);
lean_dec(v___x_4485_);
v___x_4487_ = lean_box_uint64(v_a_4465_);
if (v_isShared_4477_ == 0)
{
lean_ctor_set(v___x_4476_, 1, v_val_4486_);
lean_ctor_set(v___x_4476_, 0, v___x_4487_);
v___x_4489_ = v___x_4476_;
goto v_reusejp_4488_;
}
else
{
lean_object* v_reuseFailAlloc_4490_; 
v_reuseFailAlloc_4490_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4490_, 0, v___x_4487_);
lean_ctor_set(v_reuseFailAlloc_4490_, 1, v_val_4486_);
lean_ctor_set(v_reuseFailAlloc_4490_, 2, v_tail_4474_);
v___x_4489_ = v_reuseFailAlloc_4490_;
goto v_reusejp_4488_;
}
v_reusejp_4488_:
{
return v___x_4489_;
}
}
}
}
else
{
lean_object* v___x_4467_; lean_object* v___x_4468_; lean_object* v_val_4469_; lean_object* v___x_4470_; lean_object* v___x_4471_; 
v___x_4467_ = lean_box(0);
v___x_4468_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___lam__0(v_a_4464_, v___x_4467_);
v_val_4469_ = lean_ctor_get(v___x_4468_, 0);
lean_inc(v_val_4469_);
lean_dec(v___x_4468_);
v___x_4470_ = lean_box_uint64(v_a_4465_);
v___x_4471_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4471_, 0, v___x_4470_);
lean_ctor_set(v___x_4471_, 1, v_val_4469_);
lean_ctor_set(v___x_4471_, 2, v_x_4466_);
return v___x_4471_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___boxed(lean_object* v_a_4492_, lean_object* v_a_4493_, lean_object* v_x_4494_){
_start:
{
uint64_t v_a_boxed_4495_; lean_object* v_res_4496_; 
v_a_boxed_4495_ = lean_unbox_uint64(v_a_4493_);
lean_dec_ref(v_a_4493_);
v_res_4496_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg(v_a_4492_, v_a_boxed_4495_, v_x_4494_);
return v_res_4496_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14_spec__16___redArg(lean_object* v_x_4497_, lean_object* v_x_4498_){
_start:
{
if (!lean_is_scalar(v_x_4498_))
{
lean_object* v_key_4499_; lean_object* v_value_4500_; lean_object* v_tail_4501_; lean_object* v___x_4503_; uint8_t v_isShared_4504_; uint8_t v_isSharedCheck_4525_; 
v_key_4499_ = lean_ctor_get(v_x_4498_, 0);
v_value_4500_ = lean_ctor_get(v_x_4498_, 1);
v_tail_4501_ = lean_ctor_get(v_x_4498_, 2);
v_isSharedCheck_4525_ = !lean_is_exclusive(v_x_4498_);
if (v_isSharedCheck_4525_ == 0)
{
v___x_4503_ = v_x_4498_;
v_isShared_4504_ = v_isSharedCheck_4525_;
goto v_resetjp_4502_;
}
else
{
lean_inc(v_tail_4501_);
lean_inc(v_value_4500_);
lean_inc(v_key_4499_);
lean_dec(v_x_4498_);
v___x_4503_ = lean_box(0);
v_isShared_4504_ = v_isSharedCheck_4525_;
goto v_resetjp_4502_;
}
v_resetjp_4502_:
{
lean_object* v___x_4505_; uint64_t v___x_4506_; uint64_t v___x_4507_; uint64_t v___x_4508_; uint64_t v___x_4509_; uint64_t v_fold_4510_; uint64_t v___x_4511_; uint64_t v___x_4512_; uint64_t v___x_4513_; size_t v___x_4514_; size_t v___x_4515_; size_t v___x_4516_; size_t v___x_4517_; size_t v___x_4518_; lean_object* v___x_4519_; lean_object* v___x_4521_; 
v___x_4505_ = lean_array_get_size(v_x_4497_);
v___x_4506_ = 32ULL;
v___x_4507_ = lean_unbox_uint64(v_key_4499_);
v___x_4508_ = lean_uint64_shift_right(v___x_4507_, v___x_4506_);
v___x_4509_ = lean_unbox_uint64(v_key_4499_);
v_fold_4510_ = lean_uint64_xor(v___x_4509_, v___x_4508_);
v___x_4511_ = 16ULL;
v___x_4512_ = lean_uint64_shift_right(v_fold_4510_, v___x_4511_);
v___x_4513_ = lean_uint64_xor(v_fold_4510_, v___x_4512_);
v___x_4514_ = lean_uint64_to_usize(v___x_4513_);
v___x_4515_ = lean_usize_of_nat(v___x_4505_);
v___x_4516_ = ((size_t)1ULL);
v___x_4517_ = lean_usize_sub(v___x_4515_, v___x_4516_);
v___x_4518_ = lean_usize_land(v___x_4514_, v___x_4517_);
v___x_4519_ = lean_array_uget_borrowed(v_x_4497_, v___x_4518_);
lean_inc(v___x_4519_);
if (v_isShared_4504_ == 0)
{
lean_ctor_set(v___x_4503_, 2, v___x_4519_);
v___x_4521_ = v___x_4503_;
goto v_reusejp_4520_;
}
else
{
lean_object* v_reuseFailAlloc_4524_; 
v_reuseFailAlloc_4524_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4524_, 0, v_key_4499_);
lean_ctor_set(v_reuseFailAlloc_4524_, 1, v_value_4500_);
lean_ctor_set(v_reuseFailAlloc_4524_, 2, v___x_4519_);
v___x_4521_ = v_reuseFailAlloc_4524_;
goto v_reusejp_4520_;
}
v_reusejp_4520_:
{
lean_object* v___x_4522_; 
v___x_4522_ = lean_array_uset(v_x_4497_, v___x_4518_, v___x_4521_);
v_x_4497_ = v___x_4522_;
v_x_4498_ = v_tail_4501_;
goto _start;
}
}
}
else
{
return v_x_4497_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14___redArg(lean_object* v_i_4526_, lean_object* v_source_4527_, lean_object* v_target_4528_){
_start:
{
lean_object* v___x_4529_; uint8_t v___x_4530_; 
v___x_4529_ = lean_array_get_size(v_source_4527_);
v___x_4530_ = lean_nat_dec_lt(v_i_4526_, v___x_4529_);
if (v___x_4530_ == 0)
{
lean_dec_ref(v_source_4527_);
lean_dec(v_i_4526_);
return v_target_4528_;
}
else
{
lean_object* v_xs_4531_; lean_object* v_es_4532_; lean_object* v___x_4533_; lean_object* v_source_4534_; lean_object* v_target_4535_; lean_object* v___x_4536_; lean_object* v___x_4537_; 
v_xs_4531_ = lean_ensure_exclusive_array(v_source_4527_);
v_es_4532_ = lean_array_fget_borrowed(v_xs_4531_, v_i_4526_);
v___x_4533_ = lean_box(0);
v_source_4534_ = lean_array_fset_exclusive_no_dec(v_xs_4531_, v_i_4526_, v___x_4533_);
v_target_4535_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14_spec__16___redArg(v_target_4528_, v_es_4532_);
v___x_4536_ = lean_unsigned_to_nat(1u);
v___x_4537_ = lean_nat_add(v_i_4526_, v___x_4536_);
lean_dec(v_i_4526_);
v_i_4526_ = v___x_4537_;
v_source_4527_ = v_source_4534_;
v_target_4528_ = v_target_4535_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3___redArg(lean_object* v_data_4539_){
_start:
{
lean_object* v___x_4540_; lean_object* v___x_4541_; lean_object* v_nbuckets_4542_; lean_object* v___x_4543_; lean_object* v___x_4544_; lean_object* v___x_4545_; lean_object* v___x_4546_; lean_object* v___x_4547_; 
v___x_4540_ = lean_array_get_size(v_data_4539_);
v___x_4541_ = lean_unsigned_to_nat(2u);
v_nbuckets_4542_ = lean_nat_mul(v___x_4540_, v___x_4541_);
v___x_4543_ = lean_unsigned_to_nat(0u);
v___x_4544_ = lean_box(0);
v___x_4545_ = lean_mk_array(v_nbuckets_4542_, v___x_4544_);
v___x_4546_ = lean_array_propagate_mark(v_data_4539_, v___x_4545_);
v___x_4547_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14___redArg(v___x_4543_, v_data_4539_, v___x_4546_);
return v___x_4547_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0___redArg(lean_object* v_a_4548_, lean_object* v_m_4549_, uint64_t v_a_4550_){
_start:
{
lean_object* v_size_4551_; lean_object* v_buckets_4552_; lean_object* v___x_4554_; uint8_t v_isShared_4555_; uint8_t v_isSharedCheck_4602_; 
v_size_4551_ = lean_ctor_get(v_m_4549_, 0);
v_buckets_4552_ = lean_ctor_get(v_m_4549_, 1);
v_isSharedCheck_4602_ = !lean_is_exclusive(v_m_4549_);
if (v_isSharedCheck_4602_ == 0)
{
v___x_4554_ = v_m_4549_;
v_isShared_4555_ = v_isSharedCheck_4602_;
goto v_resetjp_4553_;
}
else
{
lean_inc(v_buckets_4552_);
lean_inc(v_size_4551_);
lean_dec(v_m_4549_);
v___x_4554_ = lean_box(0);
v_isShared_4555_ = v_isSharedCheck_4602_;
goto v_resetjp_4553_;
}
v_resetjp_4553_:
{
lean_object* v___x_4556_; uint64_t v___x_4557_; uint64_t v___x_4558_; uint64_t v_fold_4559_; uint64_t v___x_4560_; uint64_t v___x_4561_; uint64_t v___x_4562_; size_t v___x_4563_; size_t v___x_4564_; size_t v___x_4565_; size_t v___x_4566_; size_t v___x_4567_; lean_object* v_bkt_4568_; uint8_t v___x_4569_; 
v___x_4556_ = lean_array_get_size(v_buckets_4552_);
v___x_4557_ = 32ULL;
v___x_4558_ = lean_uint64_shift_right(v_a_4550_, v___x_4557_);
v_fold_4559_ = lean_uint64_xor(v_a_4550_, v___x_4558_);
v___x_4560_ = 16ULL;
v___x_4561_ = lean_uint64_shift_right(v_fold_4559_, v___x_4560_);
v___x_4562_ = lean_uint64_xor(v_fold_4559_, v___x_4561_);
v___x_4563_ = lean_uint64_to_usize(v___x_4562_);
v___x_4564_ = lean_usize_of_nat(v___x_4556_);
v___x_4565_ = ((size_t)1ULL);
v___x_4566_ = lean_usize_sub(v___x_4564_, v___x_4565_);
v___x_4567_ = lean_usize_land(v___x_4563_, v___x_4566_);
v_bkt_4568_ = lean_array_uget_borrowed(v_buckets_4552_, v___x_4567_);
v___x_4569_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2___redArg(v_a_4550_, v_bkt_4568_);
if (v___x_4569_ == 0)
{
lean_object* v___x_4570_; lean_object* v___x_4571_; lean_object* v___x_4572_; lean_object* v_size_x27_4573_; lean_object* v___x_4574_; lean_object* v___x_4575_; lean_object* v_buckets_x27_4576_; lean_object* v___x_4577_; lean_object* v___x_4578_; lean_object* v___x_4579_; lean_object* v___x_4580_; lean_object* v___x_4581_; uint8_t v___x_4582_; 
v___x_4570_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg___lam__0___closed__0));
v___x_4571_ = lean_array_push(v___x_4570_, v_a_4548_);
v___x_4572_ = lean_unsigned_to_nat(1u);
v_size_x27_4573_ = lean_nat_add(v_size_4551_, v___x_4572_);
lean_dec(v_size_4551_);
v___x_4574_ = lean_box_uint64(v_a_4550_);
lean_inc(v_bkt_4568_);
v___x_4575_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4575_, 0, v___x_4574_);
lean_ctor_set(v___x_4575_, 1, v___x_4571_);
lean_ctor_set(v___x_4575_, 2, v_bkt_4568_);
v_buckets_x27_4576_ = lean_array_uset(v_buckets_4552_, v___x_4567_, v___x_4575_);
v___x_4577_ = lean_unsigned_to_nat(4u);
v___x_4578_ = lean_nat_mul(v_size_x27_4573_, v___x_4577_);
v___x_4579_ = lean_unsigned_to_nat(3u);
v___x_4580_ = lean_nat_div(v___x_4578_, v___x_4579_);
lean_dec(v___x_4578_);
v___x_4581_ = lean_array_get_size(v_buckets_x27_4576_);
v___x_4582_ = lean_nat_dec_le(v___x_4580_, v___x_4581_);
lean_dec(v___x_4580_);
if (v___x_4582_ == 0)
{
lean_object* v_val_4583_; lean_object* v___x_4585_; 
v_val_4583_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3___redArg(v_buckets_x27_4576_);
if (v_isShared_4555_ == 0)
{
lean_ctor_set(v___x_4554_, 1, v_val_4583_);
lean_ctor_set(v___x_4554_, 0, v_size_x27_4573_);
v___x_4585_ = v___x_4554_;
goto v_reusejp_4584_;
}
else
{
lean_object* v_reuseFailAlloc_4586_; 
v_reuseFailAlloc_4586_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4586_, 0, v_size_x27_4573_);
lean_ctor_set(v_reuseFailAlloc_4586_, 1, v_val_4583_);
v___x_4585_ = v_reuseFailAlloc_4586_;
goto v_reusejp_4584_;
}
v_reusejp_4584_:
{
return v___x_4585_;
}
}
else
{
lean_object* v___x_4588_; 
if (v_isShared_4555_ == 0)
{
lean_ctor_set(v___x_4554_, 1, v_buckets_x27_4576_);
lean_ctor_set(v___x_4554_, 0, v_size_x27_4573_);
v___x_4588_ = v___x_4554_;
goto v_reusejp_4587_;
}
else
{
lean_object* v_reuseFailAlloc_4589_; 
v_reuseFailAlloc_4589_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4589_, 0, v_size_x27_4573_);
lean_ctor_set(v_reuseFailAlloc_4589_, 1, v_buckets_x27_4576_);
v___x_4588_ = v_reuseFailAlloc_4589_;
goto v_reusejp_4587_;
}
v_reusejp_4587_:
{
return v___x_4588_;
}
}
}
else
{
lean_object* v___x_4590_; lean_object* v_buckets_x27_4591_; lean_object* v_bkt_x27_4592_; lean_object* v___y_4594_; uint8_t v___x_4599_; 
lean_inc(v_bkt_4568_);
v___x_4590_ = lean_box(0);
v_buckets_x27_4591_ = lean_array_uset(v_buckets_4552_, v___x_4567_, v___x_4590_);
v_bkt_x27_4592_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg(v_a_4548_, v_a_4550_, v_bkt_4568_);
v___x_4599_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2___redArg(v_a_4550_, v_bkt_x27_4592_);
if (v___x_4599_ == 0)
{
lean_object* v___x_4600_; lean_object* v___x_4601_; 
v___x_4600_ = lean_unsigned_to_nat(1u);
v___x_4601_ = lean_nat_sub(v_size_4551_, v___x_4600_);
lean_dec(v_size_4551_);
v___y_4594_ = v___x_4601_;
goto v___jp_4593_;
}
else
{
v___y_4594_ = v_size_4551_;
goto v___jp_4593_;
}
v___jp_4593_:
{
lean_object* v___x_4595_; lean_object* v___x_4597_; 
v___x_4595_ = lean_array_uset(v_buckets_x27_4591_, v___x_4567_, v_bkt_x27_4592_);
if (v_isShared_4555_ == 0)
{
lean_ctor_set(v___x_4554_, 1, v___x_4595_);
lean_ctor_set(v___x_4554_, 0, v___y_4594_);
v___x_4597_ = v___x_4554_;
goto v_reusejp_4596_;
}
else
{
lean_object* v_reuseFailAlloc_4598_; 
v_reuseFailAlloc_4598_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4598_, 0, v___y_4594_);
lean_ctor_set(v_reuseFailAlloc_4598_, 1, v___x_4595_);
v___x_4597_ = v_reuseFailAlloc_4598_;
goto v_reusejp_4596_;
}
v_reusejp_4596_:
{
return v___x_4597_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0___redArg___boxed(lean_object* v_a_4603_, lean_object* v_m_4604_, lean_object* v_a_4605_){
_start:
{
uint64_t v_a_boxed_4606_; lean_object* v_res_4607_; 
v_a_boxed_4606_ = lean_unbox_uint64(v_a_4605_);
lean_dec_ref(v_a_4605_);
v_res_4607_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0___redArg(v_a_4603_, v_m_4604_, v_a_boxed_4606_);
return v_res_4607_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1___redArg(lean_object* v_key_4608_, lean_object* v_as_4609_, size_t v_sz_4610_, size_t v_i_4611_, lean_object* v_b_4612_){
_start:
{
uint8_t v___x_4613_; 
v___x_4613_ = lean_usize_dec_lt(v_i_4611_, v_sz_4610_);
if (v___x_4613_ == 0)
{
lean_dec_ref(v_key_4608_);
return v_b_4612_;
}
else
{
lean_object* v_a_4614_; lean_object* v___x_4615_; uint64_t v___x_4616_; lean_object* v___x_4617_; size_t v___x_4618_; size_t v___x_4619_; 
v_a_4614_ = lean_array_uget_borrowed(v_as_4609_, v_i_4611_);
lean_inc_ref(v_key_4608_);
lean_inc_n(v_a_4614_, 2);
v___x_4615_ = lean_apply_1(v_key_4608_, v_a_4614_);
v___x_4616_ = lean_unbox_uint64(v___x_4615_);
lean_dec_ref(v___x_4615_);
v___x_4617_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0___redArg(v_a_4614_, v_b_4612_, v___x_4616_);
v___x_4618_ = ((size_t)1ULL);
v___x_4619_ = lean_usize_add(v_i_4611_, v___x_4618_);
v_i_4611_ = v___x_4619_;
v_b_4612_ = v___x_4617_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1___redArg___boxed(lean_object* v_key_4621_, lean_object* v_as_4622_, lean_object* v_sz_4623_, lean_object* v_i_4624_, lean_object* v_b_4625_){
_start:
{
size_t v_sz_boxed_4626_; size_t v_i_boxed_4627_; lean_object* v_res_4628_; 
v_sz_boxed_4626_ = lean_unbox_usize(v_sz_4623_);
lean_dec(v_sz_4623_);
v_i_boxed_4627_ = lean_unbox_usize(v_i_4624_);
lean_dec(v_i_4624_);
v_res_4628_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1___redArg(v_key_4621_, v_as_4622_, v_sz_boxed_4626_, v_i_boxed_4627_, v_b_4625_);
lean_dec_ref(v_as_4622_);
return v_res_4628_;
}
}
static lean_object* _init_l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_4629_; lean_object* v___x_4630_; lean_object* v___x_4631_; 
v___x_4629_ = lean_box(0);
v___x_4630_ = lean_unsigned_to_nat(16u);
v___x_4631_ = lean_mk_array(v___x_4630_, v___x_4629_);
return v___x_4631_;
}
}
static lean_object* _init_l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_4632_; lean_object* v___x_4633_; lean_object* v_groups_4634_; 
v___x_4632_ = lean_obj_once(&l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__0, &l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__0_once, _init_l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__0);
v___x_4633_ = lean_unsigned_to_nat(0u);
v_groups_4634_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_groups_4634_, 0, v___x_4633_);
lean_ctor_set(v_groups_4634_, 1, v___x_4632_);
return v_groups_4634_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg(lean_object* v_key_4635_, lean_object* v_xs_4636_){
_start:
{
lean_object* v_groups_4637_; size_t v_sz_4638_; size_t v___x_4639_; lean_object* v___x_4640_; 
v_groups_4637_ = lean_obj_once(&l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__1, &l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__1_once, _init_l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___closed__1);
v_sz_4638_ = lean_array_size(v_xs_4636_);
v___x_4639_ = ((size_t)0ULL);
v___x_4640_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1___redArg(v_key_4635_, v_xs_4636_, v_sz_4638_, v___x_4639_, v_groups_4637_);
return v___x_4640_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg___boxed(lean_object* v_key_4641_, lean_object* v_xs_4642_){
_start:
{
lean_object* v_res_4643_; 
v_res_4643_ = l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg(v_key_4641_, v_xs_4642_);
lean_dec_ref(v_xs_4642_);
return v_res_4643_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Firefox_Profile_export_spec__10(lean_object* v_x_4644_, lean_object* v_x_4645_){
_start:
{
if (!lean_is_scalar(v_x_4645_))
{
lean_object* v_key_4646_; lean_object* v_value_4647_; lean_object* v_tail_4648_; lean_object* v___x_4649_; lean_object* v___x_4650_; 
v_key_4646_ = lean_ctor_get(v_x_4645_, 0);
v_value_4647_ = lean_ctor_get(v_x_4645_, 1);
v_tail_4648_ = lean_ctor_get(v_x_4645_, 2);
lean_inc(v_value_4647_);
lean_inc(v_key_4646_);
v___x_4649_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4649_, 0, v_key_4646_);
lean_ctor_set(v___x_4649_, 1, v_value_4647_);
v___x_4650_ = lean_array_push(v_x_4644_, v___x_4649_);
v_x_4644_ = v___x_4650_;
v_x_4645_ = v_tail_4648_;
goto _start;
}
else
{
return v_x_4644_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Firefox_Profile_export_spec__10___boxed(lean_object* v_x_4652_, lean_object* v_x_4653_){
_start:
{
lean_object* v_res_4654_; 
v_res_4654_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Firefox_Profile_export_spec__10(v_x_4652_, v_x_4653_);
lean_dec(v_x_4653_);
return v_res_4654_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__11(lean_object* v_as_4655_, size_t v_i_4656_, size_t v_stop_4657_, lean_object* v_b_4658_){
_start:
{
uint8_t v___x_4659_; 
v___x_4659_ = lean_usize_dec_eq(v_i_4656_, v_stop_4657_);
if (v___x_4659_ == 0)
{
lean_object* v___x_4660_; lean_object* v___x_4661_; size_t v___x_4662_; size_t v___x_4663_; 
v___x_4660_ = lean_array_uget_borrowed(v_as_4655_, v_i_4656_);
v___x_4661_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Firefox_Profile_export_spec__10(v_b_4658_, v___x_4660_);
v___x_4662_ = ((size_t)1ULL);
v___x_4663_ = lean_usize_add(v_i_4656_, v___x_4662_);
v_i_4656_ = v___x_4663_;
v_b_4658_ = v___x_4661_;
goto _start;
}
else
{
return v_b_4658_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__11___boxed(lean_object* v_as_4665_, lean_object* v_i_4666_, lean_object* v_stop_4667_, lean_object* v_b_4668_){
_start:
{
size_t v_i_boxed_4669_; size_t v_stop_boxed_4670_; lean_object* v_res_4671_; 
v_i_boxed_4669_ = lean_unbox_usize(v_i_4666_);
lean_dec(v_i_4666_);
v_stop_boxed_4670_ = lean_unbox_usize(v_stop_4667_);
lean_dec(v_stop_4667_);
v_res_4671_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__11(v_as_4665_, v_i_boxed_4669_, v_stop_boxed_4670_, v_b_4668_);
lean_dec_ref(v_as_4665_);
return v_res_4671_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__8(size_t v_sz_4672_, size_t v_i_4673_, lean_object* v_bs_4674_){
_start:
{
uint8_t v___x_4675_; 
v___x_4675_ = lean_usize_dec_lt(v_i_4673_, v_sz_4672_);
if (v___x_4675_ == 0)
{
return v_bs_4674_;
}
else
{
lean_object* v_v_4676_; lean_object* v_toThread_4677_; lean_object* v___x_4678_; lean_object* v_bs_x27_4679_; size_t v___x_4680_; size_t v___x_4681_; lean_object* v___x_4682_; 
v_v_4676_ = lean_array_uget_borrowed(v_bs_4674_, v_i_4673_);
v_toThread_4677_ = lean_ctor_get(v_v_4676_, 0);
lean_inc_ref(v_toThread_4677_);
v___x_4678_ = lean_unsigned_to_nat(0u);
v_bs_x27_4679_ = lean_array_uset(v_bs_4674_, v_i_4673_, v___x_4678_);
v___x_4680_ = ((size_t)1ULL);
v___x_4681_ = lean_usize_add(v_i_4673_, v___x_4680_);
v___x_4682_ = lean_array_uset(v_bs_x27_4679_, v_i_4673_, v_toThread_4677_);
v_i_4673_ = v___x_4681_;
v_bs_4674_ = v___x_4682_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__8___boxed(lean_object* v_sz_4684_, lean_object* v_i_4685_, lean_object* v_bs_4686_){
_start:
{
size_t v_sz_boxed_4687_; size_t v_i_boxed_4688_; lean_object* v_res_4689_; 
v_sz_boxed_4687_ = lean_unbox_usize(v_sz_4684_);
lean_dec(v_sz_4684_);
v_i_boxed_4688_ = lean_unbox_usize(v_i_4685_);
lean_dec(v_i_4685_);
v_res_4689_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__8(v_sz_boxed_4687_, v_i_boxed_4688_, v_bs_4686_);
return v_res_4689_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Firefox_Profile_export(lean_object* v_name_4698_, double v_startTime_4699_, lean_object* v_traceStates_4700_, lean_object* v_opts_4701_){
_start:
{
lean_object* v___f_4703_; lean_object* v___f_4704_; lean_object* v_tids_4705_; lean_object* v___x_4706_; lean_object* v_size_4707_; lean_object* v_buckets_4708_; double v___x_4709_; double v___x_4710_; double v___x_4711_; lean_object* v___y_4713_; lean_object* v___y_4714_; lean_object* v___y_4734_; lean_object* v___y_4735_; lean_object* v___y_4736_; lean_object* v___y_4737_; lean_object* v___y_4738_; lean_object* v___y_4747_; lean_object* v___y_4748_; lean_object* v___y_4749_; lean_object* v___y_4750_; lean_object* v___y_4751_; lean_object* v___y_4754_; lean_object* v___x_4761_; lean_object* v___x_4762_; lean_object* v___x_4763_; uint8_t v___x_4764_; 
v___f_4703_ = ((lean_object*)(l_Lean_Firefox_Profile_export___closed__0));
v___f_4704_ = ((lean_object*)(l_Lean_Firefox_Profile_export___closed__1));
v_tids_4705_ = l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg(v___f_4703_, v_traceStates_4700_);
v___x_4706_ = lean_io_mono_nanos_now();
v_size_4707_ = lean_ctor_get(v_tids_4705_, 0);
lean_inc(v_size_4707_);
v_buckets_4708_ = lean_ctor_get(v_tids_4705_, 1);
lean_inc_ref(v_buckets_4708_);
lean_dec_ref(v_tids_4705_);
v___x_4709_ = lean_float_of_nat(v___x_4706_);
lean_dec(v___x_4706_);
v___x_4710_ = lean_float_of_bits(4741671816366391296ULL);
v___x_4711_ = lean_float_div(v___x_4709_, v___x_4710_);
v___x_4761_ = lean_mk_empty_array_with_capacity(v_size_4707_);
lean_dec(v_size_4707_);
v___x_4762_ = lean_unsigned_to_nat(0u);
v___x_4763_ = lean_array_get_size(v_buckets_4708_);
v___x_4764_ = lean_nat_dec_lt(v___x_4762_, v___x_4763_);
if (v___x_4764_ == 0)
{
lean_dec_ref(v_buckets_4708_);
v___y_4754_ = v___x_4761_;
goto v___jp_4753_;
}
else
{
size_t v___x_4765_; size_t v___x_4766_; lean_object* v___x_4767_; 
v___x_4765_ = ((size_t)0ULL);
v___x_4766_ = lean_usize_of_nat(v___x_4763_);
v___x_4767_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_export_spec__11(v_buckets_4708_, v___x_4765_, v___x_4766_, v___x_4761_);
lean_dec_ref(v_buckets_4708_);
v___y_4754_ = v___x_4767_;
goto v___jp_4753_;
}
v___jp_4712_:
{
size_t v_sz_4715_; size_t v___x_4716_; lean_object* v___y_4717_; uint8_t v___y_4718_; 
v_sz_4715_ = lean_array_size(v___y_4714_);
v___x_4716_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7(v_opts_4701_, v_startTime_4699_, v___x_4711_, v_name_4698_, v_sz_4715_, v___x_4716_, v___y_4714_);
v___y_4717_ = _res.v0;
v___y_4718_ = _res.v1;
}
if (v___y_4718_ == 0)
{
double v___x_4719_; double v___x_4720_; double v___x_4721_; lean_object* v___x_4722_; lean_object* v___x_4723_; lean_object* v___x_4724_; lean_object* v___x_4725_; lean_object* v___x_4726_; lean_object* v___x_4727_; size_t v_sz_4728_; lean_object* v___x_4729_; lean_object* v___x_4730_; uint8_t v_tag_4731_; 
v___x_4719_ = lean_float_of_bits(0ULL);
v___x_4720_ = lean_float_of_bits(4652007308841189376ULL);
v___x_4721_ = lean_float_mul(v_startTime_4699_, v___x_4720_);
v___x_4722_ = ((lean_object*)(l_Lean_Firefox_categories));
v___x_4723_ = ((lean_object*)(l_Lean_Firefox_Profile_export___closed__2));
v___x_4724_ = lean_unsigned_to_nat(48u);
v___x_4725_ = lean_mk_empty_array_with_capacity(v___y_4713_);
v___x_4726_ = ((lean_object*)(l_Lean_Firefox_Profile_export___closed__5));
lean_inc_ref(v___x_4725_);
v___x_4727_ = lean_alloc_ctor(0, 6, 16);
lean_ctor_set(v___x_4727_, 0, v___x_4722_);
lean_ctor_set(v___x_4727_, 1, v___y_4713_);
lean_ctor_set(v___x_4727_, 2, v___x_4723_);
lean_ctor_set(v___x_4727_, 3, v___x_4724_);
lean_ctor_set(v___x_4727_, 4, v___x_4725_);
lean_ctor_set(v___x_4727_, 5, v___x_4726_);
lean_ctor_set_float(v___x_4727_, sizeof(void*)*6, v___x_4719_);
lean_ctor_set_float(v___x_4727_, sizeof(void*)*6 + 8, v___x_4721_);
v_sz_4728_ = lean_array_size(v___y_4717_);
v___x_4729_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__8(v_sz_4728_, v___x_4716_, v___y_4717_);
v___x_4730_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4730_, 0, v___x_4727_);
lean_ctor_set(v___x_4730_, 1, v___x_4725_);
lean_ctor_set(v___x_4730_, 2, v___x_4729_);
v_tag_4731_ = 0;
struct lean_results_1 _res = {v___x_4730_, v_tag_4731_};
return _res;
}
else
{
uint8_t v_tag_4732_; 
lean_dec(v___y_4713_);
v_tag_4732_ = 1;
struct lean_results_1 _res = {v___y_4717_, v_tag_4732_};
return _res;
}
}
v___jp_4733_:
{
size_t v___x_4739_; lean_object* v___x_4740_; uint8_t v___x_4741_; 
v___x_4739_ = lean_usize_of_nat(v___y_4736_);
v___x_4740_ = lean_usize_to_nat(v___x_4739_);
v___x_4741_ = lean_nat_dec_eq(v___x_4740_, v___y_4736_);
lean_dec(v___x_4740_);
if (v___x_4741_ == 0)
{
lean_object* v___x_4742_; 
v___x_4742_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_4704_, v___y_4736_, v___y_4737_, v___y_4734_, v___y_4738_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_4738_);
lean_dec(v___y_4736_);
v___y_4713_ = v___y_4735_;
v___y_4714_ = v___x_4742_;
goto v___jp_4712_;
}
else
{
size_t v_lo_4743_; size_t v_hi_4744_; lean_object* v___x_4745_; 
lean_dec(v___y_4736_);
v_lo_4743_ = lean_usize_of_nat(v___y_4734_);
lean_dec(v___y_4734_);
v_hi_4744_ = lean_usize_of_nat(v___y_4738_);
lean_dec(v___y_4738_);
v___x_4745_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg(v___y_4737_, v_lo_4743_, v_hi_4744_, v_lo_4743_, v_lo_4743_);
v___y_4713_ = v___y_4735_;
v___y_4714_ = v___x_4745_;
goto v___jp_4712_;
}
}
v___jp_4746_:
{
uint8_t v___x_4752_; 
v___x_4752_ = lean_nat_dec_le(v___y_4751_, v___y_4747_);
if (v___x_4752_ == 0)
{
lean_dec(v___y_4747_);
lean_inc(v___y_4751_);
v___y_4734_ = v___y_4751_;
v___y_4735_ = v___y_4749_;
v___y_4736_ = v___y_4748_;
v___y_4737_ = v___y_4750_;
v___y_4738_ = v___y_4751_;
goto v___jp_4733_;
}
else
{
v___y_4734_ = v___y_4751_;
v___y_4735_ = v___y_4749_;
v___y_4736_ = v___y_4748_;
v___y_4737_ = v___y_4750_;
v___y_4738_ = v___y_4747_;
goto v___jp_4733_;
}
}
v___jp_4753_:
{
lean_object* v___x_4755_; lean_object* v___x_4756_; uint8_t v___x_4757_; 
v___x_4755_ = lean_unsigned_to_nat(0u);
v___x_4756_ = lean_array_get_size(v___y_4754_);
v___x_4757_ = lean_nat_dec_eq(v___x_4756_, v___x_4755_);
if (v___x_4757_ == 0)
{
lean_object* v___x_4758_; lean_object* v___x_4759_; uint8_t v___x_4760_; 
v___x_4758_ = lean_unsigned_to_nat(1u);
v___x_4759_ = lean_nat_sub(v___x_4756_, v___x_4758_);
v___x_4760_ = lean_nat_dec_le(v___x_4755_, v___x_4759_);
if (v___x_4760_ == 0)
{
lean_inc(v___x_4759_);
v___y_4747_ = v___x_4759_;
v___y_4748_ = v___x_4756_;
v___y_4749_ = v___x_4755_;
v___y_4750_ = v___y_4754_;
v___y_4751_ = v___x_4759_;
goto v___jp_4746_;
}
else
{
v___y_4747_ = v___x_4759_;
v___y_4748_ = v___x_4756_;
v___y_4749_ = v___x_4755_;
v___y_4750_ = v___y_4754_;
v___y_4751_ = v___x_4755_;
goto v___jp_4746_;
}
}
else
{
v___y_4713_ = v___x_4755_;
v___y_4714_ = v___y_4754_;
goto v___jp_4712_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_Profile_export___boxed(lean_object* v_name_4768_, lean_object* v_startTime_4769_, lean_object* v_traceStates_4770_, lean_object* v_opts_4771_, lean_object* v_a_4772_){
_start:
{
double v_startTime_boxed_4773_; lean_object* v_res_4774_; 
v_startTime_boxed_4773_ = lean_unbox_float(v_startTime_4769_);
lean_dec_ref(v_startTime_4769_);
{
struct lean_results_1 _res = l_Lean_Firefox_Profile_export(v_name_4768_, v_startTime_boxed_4773_, v_traceStates_4770_, v_opts_4771_);
v_res_4774_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4774_, 0, _res.v0);
}
lean_dec_ref(v_opts_4771_);
lean_dec_ref(v_traceStates_4770_);
return v_res_4774_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0(lean_object* v_00_u03b2_4775_, lean_object* v_key_4776_, lean_object* v_xs_4777_){
_start:
{
lean_object* v___x_4778_; 
v___x_4778_ = l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___redArg(v_key_4776_, v_xs_4777_);
return v___x_4778_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0___boxed(lean_object* v_00_u03b2_4779_, lean_object* v_key_4780_, lean_object* v_xs_4781_){
_start:
{
lean_object* v_res_4782_; 
v_res_4782_ = l_Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0(v_00_u03b2_4779_, v_key_4780_, v_xs_4781_);
lean_dec_ref(v_xs_4781_);
return v_res_4782_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6(lean_object* v_n_4783_, lean_object* v_as_4784_, size_t v_lo_4785_, size_t v_hi_4786_, size_t v_i_4787_, size_t v_k_4788_, lean_object* v_hli_4789_, lean_object* v_hik_4790_, lean_object* v_hkh_4791_, lean_object* v_hhn_4792_){
_start:
{
lean_object* v___x_4793_; 
v___x_4793_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___redArg(v_as_4784_, v_lo_4785_, v_hi_4786_, v_i_4787_, v_k_4788_);
return v___x_4793_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6___boxed(lean_object* v_n_4794_, lean_object* v_as_4795_, lean_object* v_lo_4796_, lean_object* v_hi_4797_, lean_object* v_i_4798_, lean_object* v_k_4799_, lean_object* v_hli_4800_, lean_object* v_hik_4801_, lean_object* v_hkh_4802_, lean_object* v_hhn_4803_){
_start:
{
size_t v_lo_boxed_4804_; size_t v_hi_boxed_4805_; size_t v_i_boxed_4806_; size_t v_k_boxed_4807_; lean_object* v_res_4808_; 
v_lo_boxed_4804_ = lean_unbox_usize(v_lo_4796_);
lean_dec(v_lo_4796_);
v_hi_boxed_4805_ = lean_unbox_usize(v_hi_4797_);
lean_dec(v_hi_4797_);
v_i_boxed_4806_ = lean_unbox_usize(v_i_4798_);
lean_dec(v_i_4798_);
v_k_boxed_4807_ = lean_unbox_usize(v_k_4799_);
lean_dec(v_k_4799_);
v_res_4808_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__6(v_n_4794_, v_as_4795_, v_lo_boxed_4804_, v_hi_boxed_4805_, v_i_boxed_4806_, v_k_boxed_4807_, v_hli_4800_, v_hik_4801_, v_hkh_4802_, v_hhn_4803_);
lean_dec(v_n_4794_);
return v_res_4808_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__9(lean_object* v_n_4809_, lean_object* v_as_4810_, size_t v_lo_4811_, size_t v_hi_4812_, size_t v_i_4813_, size_t v_k_4814_, lean_object* v_hli_4815_, lean_object* v_hik_4816_, lean_object* v_hkh_4817_, lean_object* v_hhn_4818_){
_start:
{
lean_object* v___x_4819_; 
v___x_4819_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__9___redArg(v_as_4810_, v_lo_4811_, v_hi_4812_, v_i_4813_, v_k_4814_);
return v___x_4819_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__9___boxed(lean_object* v_n_4820_, lean_object* v_as_4821_, lean_object* v_lo_4822_, lean_object* v_hi_4823_, lean_object* v_i_4824_, lean_object* v_k_4825_, lean_object* v_hli_4826_, lean_object* v_hik_4827_, lean_object* v_hkh_4828_, lean_object* v_hhn_4829_){
_start:
{
size_t v_lo_boxed_4830_; size_t v_hi_boxed_4831_; size_t v_i_boxed_4832_; size_t v_k_boxed_4833_; lean_object* v_res_4834_; 
v_lo_boxed_4830_ = lean_unbox_usize(v_lo_4822_);
lean_dec(v_lo_4822_);
v_hi_boxed_4831_ = lean_unbox_usize(v_hi_4823_);
lean_dec(v_hi_4823_);
v_i_boxed_4832_ = lean_unbox_usize(v_i_4824_);
lean_dec(v_i_4824_);
v_k_boxed_4833_ = lean_unbox_usize(v_k_4825_);
lean_dec(v_k_4825_);
v_res_4834_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Firefox_Profile_export_spec__9(v_n_4820_, v_as_4821_, v_lo_boxed_4830_, v_hi_boxed_4831_, v_i_boxed_4832_, v_k_boxed_4833_, v_hli_4826_, v_hik_4827_, v_hkh_4828_, v_hhn_4829_);
lean_dec(v_n_4820_);
return v_res_4834_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0(lean_object* v_00_u03b2_4835_, lean_object* v_a_4836_, lean_object* v_m_4837_, uint64_t v_a_4838_){
_start:
{
lean_object* v___x_4839_; 
v___x_4839_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0___redArg(v_a_4836_, v_m_4837_, v_a_4838_);
return v___x_4839_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0___boxed(lean_object* v_00_u03b2_4840_, lean_object* v_a_4841_, lean_object* v_m_4842_, lean_object* v_a_4843_){
_start:
{
uint64_t v_a_boxed_4844_; lean_object* v_res_4845_; 
v_a_boxed_4844_ = lean_unbox_uint64(v_a_4843_);
lean_dec_ref(v_a_4843_);
v_res_4845_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0(v_00_u03b2_4840_, v_a_4841_, v_m_4842_, v_a_boxed_4844_);
return v_res_4845_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1(lean_object* v_00_u03b2_4846_, lean_object* v_key_4847_, lean_object* v_as_4848_, size_t v_sz_4849_, size_t v_i_4850_, lean_object* v_b_4851_){
_start:
{
lean_object* v___x_4852_; 
v___x_4852_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1___redArg(v_key_4847_, v_as_4848_, v_sz_4849_, v_i_4850_, v_b_4851_);
return v___x_4852_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1___boxed(lean_object* v_00_u03b2_4853_, lean_object* v_key_4854_, lean_object* v_as_4855_, lean_object* v_sz_4856_, lean_object* v_i_4857_, lean_object* v_b_4858_){
_start:
{
size_t v_sz_boxed_4859_; size_t v_i_boxed_4860_; lean_object* v_res_4861_; 
v_sz_boxed_4859_ = lean_unbox_usize(v_sz_4856_);
lean_dec(v_sz_4856_);
v_i_boxed_4860_ = lean_unbox_usize(v_i_4857_);
lean_dec(v_i_4857_);
v_res_4861_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__1(v_00_u03b2_4853_, v_key_4854_, v_as_4855_, v_sz_boxed_4859_, v_i_boxed_4860_, v_b_4858_);
lean_dec_ref(v_as_4855_);
return v_res_4861_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_4862_, uint64_t v_a_4863_, lean_object* v_x_4864_){
_start:
{
uint8_t v___x_4865_; 
v___x_4865_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2___redArg(v_a_4863_, v_x_4864_);
return v___x_4865_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_4866_, lean_object* v_a_4867_, lean_object* v_x_4868_){
_start:
{
uint64_t v_a_boxed_4869_; uint8_t v_res_4870_; lean_object* v_r_4871_; 
v_a_boxed_4869_ = lean_unbox_uint64(v_a_4867_);
lean_dec_ref(v_a_4867_);
v_res_4870_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__2(v_00_u03b2_4866_, v_a_boxed_4869_, v_x_4868_);
lean_dec(v_x_4868_);
v_r_4871_ = lean_box(v_res_4870_);
return v_r_4871_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3(lean_object* v_00_u03b2_4872_, lean_object* v_data_4873_){
_start:
{
lean_object* v___x_4874_; 
v___x_4874_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3___redArg(v_data_4873_);
return v___x_4874_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4(lean_object* v_00_u03b2_4875_, lean_object* v_a_4876_, uint64_t v_a_4877_, lean_object* v_x_4878_){
_start:
{
lean_object* v___x_4879_; 
v___x_4879_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___redArg(v_a_4876_, v_a_4877_, v_x_4878_);
return v___x_4879_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4___boxed(lean_object* v_00_u03b2_4880_, lean_object* v_a_4881_, lean_object* v_a_4882_, lean_object* v_x_4883_){
_start:
{
uint64_t v_a_boxed_4884_; lean_object* v_res_4885_; 
v_a_boxed_4884_ = lean_unbox_uint64(v_a_4882_);
lean_dec_ref(v_a_4882_);
v_res_4885_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__4(v_00_u03b2_4880_, v_a_4881_, v_a_boxed_4884_, v_x_4883_);
return v_res_4885_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14(lean_object* v_00_u03b2_4886_, lean_object* v_i_4887_, lean_object* v_source_4888_, lean_object* v_target_4889_){
_start:
{
lean_object* v___x_4890_; 
v___x_4890_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14___redArg(v_i_4887_, v_source_4888_, v_target_4889_);
return v___x_4890_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14_spec__16(lean_object* v_00_u03b2_4891_, lean_object* v_x_4892_, lean_object* v_x_4893_){
_start:
{
lean_object* v___x_4894_; 
v___x_4894_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00Lean_Firefox_Profile_export_spec__0_spec__0_spec__3_spec__14_spec__16___redArg(v_x_4892_, v_x_4893_);
return v___x_4894_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_getStrIdx(lean_object* v_s_4895_, lean_object* v_a_4896_){
_start:
{
lean_object* v_toThreadWithMaps_4897_; lean_object* v_sampleMap_4898_; lean_object* v_toThread_4899_; lean_object* v_stringMap_4900_; lean_object* v_funcMap_4901_; lean_object* v_stackMap_4902_; double v_lastTime_4903_; lean_object* v___x_4905_; uint8_t v_isShared_4906_; uint8_t v_isSharedCheck_4944_; 
v_toThreadWithMaps_4897_ = lean_ctor_get(v_a_4896_, 0);
lean_inc_ref(v_toThreadWithMaps_4897_);
v_sampleMap_4898_ = lean_ctor_get(v_a_4896_, 1);
v_toThread_4899_ = lean_ctor_get(v_toThreadWithMaps_4897_, 0);
v_stringMap_4900_ = lean_ctor_get(v_toThreadWithMaps_4897_, 1);
v_funcMap_4901_ = lean_ctor_get(v_toThreadWithMaps_4897_, 2);
v_stackMap_4902_ = lean_ctor_get(v_toThreadWithMaps_4897_, 3);
v_lastTime_4903_ = lean_ctor_get_float(v_toThreadWithMaps_4897_, sizeof(void*)*4);
v_isSharedCheck_4944_ = !lean_is_exclusive(v_toThreadWithMaps_4897_);
if (v_isSharedCheck_4944_ == 0)
{
v___x_4905_ = v_toThreadWithMaps_4897_;
v_isShared_4906_ = v_isSharedCheck_4944_;
goto v_resetjp_4904_;
}
else
{
lean_inc(v_stackMap_4902_);
lean_inc(v_funcMap_4901_);
lean_inc(v_stringMap_4900_);
lean_inc(v_toThread_4899_);
lean_dec(v_toThreadWithMaps_4897_);
v___x_4905_ = lean_box(0);
v_isShared_4906_ = v_isSharedCheck_4944_;
goto v_resetjp_4904_;
}
v_resetjp_4904_:
{
lean_object* v___x_4907_; 
v___x_4907_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__6___redArg(v_stringMap_4900_, v_s_4895_);
if (lean_obj_tag(v___x_4907_) == 1)
{
lean_object* v_val_4908_; lean_object* v___x_4909_; 
lean_del_object(v___x_4905_);
lean_dec_ref(v_stackMap_4902_);
lean_dec_ref(v_funcMap_4901_);
lean_dec_ref(v_stringMap_4900_);
lean_dec_ref(v_toThread_4899_);
lean_dec_ref(v_s_4895_);
v_val_4908_ = lean_ctor_get(v___x_4907_, 0);
lean_inc(v_val_4908_);
lean_dec_ref_known(v___x_4907_, 1);
v___x_4909_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4909_, 0, v_val_4908_);
lean_ctor_set(v___x_4909_, 1, v_a_4896_);
return v___x_4909_;
}
else
{
lean_object* v___x_4911_; uint8_t v_isShared_4912_; uint8_t v_isSharedCheck_4941_; 
lean_inc_ref(v_sampleMap_4898_);
lean_dec(v___x_4907_);
v_isSharedCheck_4941_ = !lean_is_exclusive(v_a_4896_);
if (v_isSharedCheck_4941_ == 0)
{
lean_object* v_unused_4942_; lean_object* v_unused_4943_; 
v_unused_4942_ = lean_ctor_get(v_a_4896_, 1);
lean_dec(v_unused_4942_);
v_unused_4943_ = lean_ctor_get(v_a_4896_, 0);
lean_dec(v_unused_4943_);
v___x_4911_ = v_a_4896_;
v_isShared_4912_ = v_isSharedCheck_4941_;
goto v_resetjp_4910_;
}
else
{
lean_dec(v_a_4896_);
v___x_4911_ = lean_box(0);
v_isShared_4912_ = v_isSharedCheck_4941_;
goto v_resetjp_4910_;
}
v_resetjp_4910_:
{
lean_object* v_size_4913_; lean_object* v_name_4914_; lean_object* v_processType_4915_; uint8_t v_isMainThread_4916_; lean_object* v_samples_4917_; lean_object* v_markers_4918_; lean_object* v_stackTable_4919_; lean_object* v_frameTable_4920_; lean_object* v_resourceTable_4921_; lean_object* v_nativeSymbols_4922_; lean_object* v_stringArray_4923_; lean_object* v_funcTable_4924_; lean_object* v___x_4926_; uint8_t v_isShared_4927_; uint8_t v_isSharedCheck_4940_; 
v_size_4913_ = lean_ctor_get(v_stringMap_4900_, 0);
lean_inc(v_size_4913_);
v_name_4914_ = lean_ctor_get(v_toThread_4899_, 0);
v_processType_4915_ = lean_ctor_get(v_toThread_4899_, 1);
v_isMainThread_4916_ = lean_ctor_get_uint8(v_toThread_4899_, sizeof(void*)*10);
v_samples_4917_ = lean_ctor_get(v_toThread_4899_, 2);
v_markers_4918_ = lean_ctor_get(v_toThread_4899_, 3);
v_stackTable_4919_ = lean_ctor_get(v_toThread_4899_, 4);
v_frameTable_4920_ = lean_ctor_get(v_toThread_4899_, 5);
v_resourceTable_4921_ = lean_ctor_get(v_toThread_4899_, 6);
v_nativeSymbols_4922_ = lean_ctor_get(v_toThread_4899_, 7);
v_stringArray_4923_ = lean_ctor_get(v_toThread_4899_, 8);
v_funcTable_4924_ = lean_ctor_get(v_toThread_4899_, 9);
v_isSharedCheck_4940_ = !lean_is_exclusive(v_toThread_4899_);
if (v_isSharedCheck_4940_ == 0)
{
v___x_4926_ = v_toThread_4899_;
v_isShared_4927_ = v_isSharedCheck_4940_;
goto v_resetjp_4925_;
}
else
{
lean_inc(v_funcTable_4924_);
lean_inc(v_stringArray_4923_);
lean_inc(v_nativeSymbols_4922_);
lean_inc(v_resourceTable_4921_);
lean_inc(v_frameTable_4920_);
lean_inc(v_stackTable_4919_);
lean_inc(v_markers_4918_);
lean_inc(v_samples_4917_);
lean_inc(v_processType_4915_);
lean_inc(v_name_4914_);
lean_dec(v_toThread_4899_);
v___x_4926_ = lean_box(0);
v_isShared_4927_ = v_isSharedCheck_4940_;
goto v_resetjp_4925_;
}
v_resetjp_4925_:
{
lean_object* v___x_4928_; lean_object* v___x_4930_; 
lean_inc_ref(v_s_4895_);
v___x_4928_ = lean_array_push(v_stringArray_4923_, v_s_4895_);
if (v_isShared_4927_ == 0)
{
lean_ctor_set(v___x_4926_, 8, v___x_4928_);
v___x_4930_ = v___x_4926_;
goto v_reusejp_4929_;
}
else
{
lean_object* v_reuseFailAlloc_4939_; 
v_reuseFailAlloc_4939_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_4939_, 0, v_name_4914_);
lean_ctor_set(v_reuseFailAlloc_4939_, 1, v_processType_4915_);
lean_ctor_set(v_reuseFailAlloc_4939_, 2, v_samples_4917_);
lean_ctor_set(v_reuseFailAlloc_4939_, 3, v_markers_4918_);
lean_ctor_set(v_reuseFailAlloc_4939_, 4, v_stackTable_4919_);
lean_ctor_set(v_reuseFailAlloc_4939_, 5, v_frameTable_4920_);
lean_ctor_set(v_reuseFailAlloc_4939_, 6, v_resourceTable_4921_);
lean_ctor_set(v_reuseFailAlloc_4939_, 7, v_nativeSymbols_4922_);
lean_ctor_set(v_reuseFailAlloc_4939_, 8, v___x_4928_);
lean_ctor_set(v_reuseFailAlloc_4939_, 9, v_funcTable_4924_);
lean_ctor_set_uint8(v_reuseFailAlloc_4939_, sizeof(void*)*10, v_isMainThread_4916_);
v___x_4930_ = v_reuseFailAlloc_4939_;
goto v_reusejp_4929_;
}
v_reusejp_4929_:
{
lean_object* v___x_4931_; lean_object* v___x_4933_; 
lean_inc(v_size_4913_);
v___x_4931_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__7___redArg(v_stringMap_4900_, v_s_4895_, v_size_4913_);
if (v_isShared_4906_ == 0)
{
lean_ctor_set(v___x_4905_, 1, v___x_4931_);
lean_ctor_set(v___x_4905_, 0, v___x_4930_);
v___x_4933_ = v___x_4905_;
goto v_reusejp_4932_;
}
else
{
lean_object* v_reuseFailAlloc_4938_; 
v_reuseFailAlloc_4938_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v_reuseFailAlloc_4938_, 0, v___x_4930_);
lean_ctor_set(v_reuseFailAlloc_4938_, 1, v___x_4931_);
lean_ctor_set(v_reuseFailAlloc_4938_, 2, v_funcMap_4901_);
lean_ctor_set(v_reuseFailAlloc_4938_, 3, v_stackMap_4902_);
lean_ctor_set_float(v_reuseFailAlloc_4938_, sizeof(void*)*4, v_lastTime_4903_);
v___x_4933_ = v_reuseFailAlloc_4938_;
goto v_reusejp_4932_;
}
v_reusejp_4932_:
{
lean_object* v___x_4935_; 
if (v_isShared_4912_ == 0)
{
lean_ctor_set(v___x_4911_, 0, v___x_4933_);
v___x_4935_ = v___x_4911_;
goto v_reusejp_4934_;
}
else
{
lean_object* v_reuseFailAlloc_4937_; 
v_reuseFailAlloc_4937_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4937_, 0, v___x_4933_);
lean_ctor_set(v_reuseFailAlloc_4937_, 1, v_sampleMap_4898_);
v___x_4935_ = v_reuseFailAlloc_4937_;
goto v_reusejp_4934_;
}
v_reusejp_4934_:
{
lean_object* v___x_4936_; 
v___x_4936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4936_, 0, v_size_4913_);
lean_ctor_set(v___x_4936_, 1, v___x_4935_);
return v___x_4936_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideStacks(lean_object* v_add_4945_, lean_object* v_oldStackIdx_4946_, lean_object* v_a_4947_){
_start:
{
lean_object* v_stackTable_4948_; lean_object* v_frameTable_4949_; lean_object* v_stringArray_4950_; lean_object* v_funcTable_4951_; lean_object* v_frame_4952_; lean_object* v_category_4953_; lean_object* v_subcategory_4954_; lean_object* v_prefix_4955_; lean_object* v___x_4956_; lean_object* v___x_4957_; lean_object* v___y_4959_; lean_object* v_fst_4960_; lean_object* v_snd_4961_; lean_object* v_toThread_4962_; lean_object* v_stringMap_4963_; lean_object* v_funcMap_4964_; lean_object* v_stackMap_4965_; double v_lastTime_4966_; lean_object* v_sampleMap_4967_; lean_object* v___x_5015_; lean_object* v_fst_5017_; lean_object* v_snd_5018_; lean_object* v_oldParentStackIdx_x3f_5099_; 
v_stackTable_4948_ = lean_ctor_get(v_add_4945_, 4);
v_frameTable_4949_ = lean_ctor_get(v_add_4945_, 5);
v_stringArray_4950_ = lean_ctor_get(v_add_4945_, 8);
v_funcTable_4951_ = lean_ctor_get(v_add_4945_, 9);
v_frame_4952_ = lean_ctor_get(v_stackTable_4948_, 0);
v_category_4953_ = lean_ctor_get(v_stackTable_4948_, 1);
v_subcategory_4954_ = lean_ctor_get(v_stackTable_4948_, 2);
v_prefix_4955_ = lean_ctor_get(v_stackTable_4948_, 3);
v___x_4956_ = lean_box(0);
v___x_4957_ = lean_unsigned_to_nat(0u);
v___x_5015_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__2));
v_oldParentStackIdx_x3f_5099_ = lean_array_get(v___x_4956_, v_prefix_4955_, v_oldStackIdx_4946_);
if (!lean_is_scalar(v_oldParentStackIdx_x3f_5099_))
{
lean_object* v_val_5100_; lean_object* v___x_5102_; uint8_t v_isShared_5103_; uint8_t v_isSharedCheck_5110_; 
v_val_5100_ = lean_ctor_get(v_oldParentStackIdx_x3f_5099_, 0);
v_isSharedCheck_5110_ = !lean_is_exclusive(v_oldParentStackIdx_x3f_5099_);
if (v_isSharedCheck_5110_ == 0)
{
v___x_5102_ = v_oldParentStackIdx_x3f_5099_;
v_isShared_5103_ = v_isSharedCheck_5110_;
goto v_resetjp_5101_;
}
else
{
lean_inc(v_val_5100_);
lean_dec(v_oldParentStackIdx_x3f_5099_);
v___x_5102_ = lean_box(0);
v_isShared_5103_ = v_isSharedCheck_5110_;
goto v_resetjp_5101_;
}
v_resetjp_5101_:
{
lean_object* v___x_5104_; lean_object* v_fst_5105_; lean_object* v_snd_5106_; lean_object* v___x_5108_; 
v___x_5104_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideStacks(v_add_4945_, v_val_5100_, v_a_4947_);
lean_dec(v_val_5100_);
v_fst_5105_ = lean_ctor_get(v___x_5104_, 0);
lean_inc(v_fst_5105_);
v_snd_5106_ = lean_ctor_get(v___x_5104_, 1);
lean_inc(v_snd_5106_);
lean_dec_ref(v___x_5104_);
if (v_isShared_5103_ == 0)
{
lean_ctor_set(v___x_5102_, 0, v_fst_5105_);
v___x_5108_ = v___x_5102_;
goto v_reusejp_5107_;
}
else
{
lean_object* v_reuseFailAlloc_5109_; 
v_reuseFailAlloc_5109_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5109_, 0, v_fst_5105_);
v___x_5108_ = v_reuseFailAlloc_5109_;
goto v_reusejp_5107_;
}
v_reusejp_5107_:
{
v_fst_5017_ = v___x_5108_;
v_snd_5018_ = v_snd_5106_;
goto v___jp_5016_;
}
}
}
else
{
v_fst_5017_ = v_oldParentStackIdx_x3f_5099_;
v_snd_5018_ = v_a_4947_;
goto v___jp_5016_;
}
v___jp_4958_:
{
lean_object* v___x_4968_; lean_object* v___x_4969_; 
lean_inc(v___y_4959_);
lean_inc(v_fst_4960_);
v___x_4968_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4968_, 0, v_fst_4960_);
lean_ctor_set(v___x_4968_, 1, v___y_4959_);
v___x_4969_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__1___redArg(v_stackMap_4965_, v___x_4968_);
if (lean_obj_tag(v___x_4969_) == 1)
{
lean_object* v_val_4970_; lean_object* v___x_4971_; 
lean_dec_ref_known(v___x_4968_, 2);
lean_dec_ref(v_sampleMap_4967_);
lean_dec_ref(v_stackMap_4965_);
lean_dec_ref(v_funcMap_4964_);
lean_dec_ref(v_stringMap_4963_);
lean_dec_ref(v_toThread_4962_);
lean_dec(v_fst_4960_);
lean_dec(v___y_4959_);
v_val_4970_ = lean_ctor_get(v___x_4969_, 0);
lean_inc(v_val_4970_);
lean_dec_ref_known(v___x_4969_, 1);
v___x_4971_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4971_, 0, v_val_4970_);
lean_ctor_set(v___x_4971_, 1, v_snd_4961_);
return v___x_4971_;
}
else
{
lean_object* v_stackTable_4972_; lean_object* v_name_4973_; lean_object* v_processType_4974_; uint8_t v_isMainThread_4975_; lean_object* v_samples_4976_; lean_object* v_markers_4977_; lean_object* v_frameTable_4978_; lean_object* v_resourceTable_4979_; lean_object* v_nativeSymbols_4980_; lean_object* v_stringArray_4981_; lean_object* v_funcTable_4982_; lean_object* v___x_4984_; uint8_t v_isShared_4985_; uint8_t v_isSharedCheck_5014_; 
lean_dec(v___x_4969_);
lean_dec_ref(v_snd_4961_);
v_stackTable_4972_ = lean_ctor_get(v_toThread_4962_, 4);
v_name_4973_ = lean_ctor_get(v_toThread_4962_, 0);
v_processType_4974_ = lean_ctor_get(v_toThread_4962_, 1);
v_isMainThread_4975_ = lean_ctor_get_uint8(v_toThread_4962_, sizeof(void*)*10);
v_samples_4976_ = lean_ctor_get(v_toThread_4962_, 2);
v_markers_4977_ = lean_ctor_get(v_toThread_4962_, 3);
v_frameTable_4978_ = lean_ctor_get(v_toThread_4962_, 5);
v_resourceTable_4979_ = lean_ctor_get(v_toThread_4962_, 6);
v_nativeSymbols_4980_ = lean_ctor_get(v_toThread_4962_, 7);
v_stringArray_4981_ = lean_ctor_get(v_toThread_4962_, 8);
v_funcTable_4982_ = lean_ctor_get(v_toThread_4962_, 9);
v_isSharedCheck_5014_ = !lean_is_exclusive(v_toThread_4962_);
if (v_isSharedCheck_5014_ == 0)
{
v___x_4984_ = v_toThread_4962_;
v_isShared_4985_ = v_isSharedCheck_5014_;
goto v_resetjp_4983_;
}
else
{
lean_inc(v_funcTable_4982_);
lean_inc(v_stringArray_4981_);
lean_inc(v_nativeSymbols_4980_);
lean_inc(v_resourceTable_4979_);
lean_inc(v_frameTable_4978_);
lean_inc(v_stackTable_4972_);
lean_inc(v_markers_4977_);
lean_inc(v_samples_4976_);
lean_inc(v_processType_4974_);
lean_inc(v_name_4973_);
lean_dec(v_toThread_4962_);
v___x_4984_ = lean_box(0);
v_isShared_4985_ = v_isSharedCheck_5014_;
goto v_resetjp_4983_;
}
v_resetjp_4983_:
{
lean_object* v_frame_4986_; lean_object* v_category_4987_; lean_object* v_subcategory_4988_; lean_object* v_prefix_4989_; lean_object* v_length_4990_; lean_object* v___x_4992_; uint8_t v_isShared_4993_; uint8_t v_isSharedCheck_5013_; 
v_frame_4986_ = lean_ctor_get(v_stackTable_4972_, 0);
v_category_4987_ = lean_ctor_get(v_stackTable_4972_, 1);
v_subcategory_4988_ = lean_ctor_get(v_stackTable_4972_, 2);
v_prefix_4989_ = lean_ctor_get(v_stackTable_4972_, 3);
v_length_4990_ = lean_ctor_get(v_stackTable_4972_, 4);
v_isSharedCheck_5013_ = !lean_is_exclusive(v_stackTable_4972_);
if (v_isSharedCheck_5013_ == 0)
{
v___x_4992_ = v_stackTable_4972_;
v_isShared_4993_ = v_isSharedCheck_5013_;
goto v_resetjp_4991_;
}
else
{
lean_inc(v_length_4990_);
lean_inc(v_prefix_4989_);
lean_inc(v_subcategory_4988_);
lean_inc(v_category_4987_);
lean_inc(v_frame_4986_);
lean_dec(v_stackTable_4972_);
v___x_4992_ = lean_box(0);
v_isShared_4993_ = v_isSharedCheck_5013_;
goto v_resetjp_4991_;
}
v_resetjp_4991_:
{
lean_object* v_size_4994_; lean_object* v___x_4995_; lean_object* v___x_4996_; lean_object* v___x_4997_; lean_object* v___x_4998_; lean_object* v___x_4999_; lean_object* v___x_5000_; lean_object* v___x_5001_; lean_object* v___x_5002_; lean_object* v___x_5004_; 
v_size_4994_ = lean_ctor_get(v_stackMap_4965_, 0);
lean_inc(v_size_4994_);
v___x_4995_ = lean_array_push(v_frame_4986_, v_fst_4960_);
v___x_4996_ = lean_array_get_borrowed(v___x_4957_, v_category_4953_, v_oldStackIdx_4946_);
lean_inc(v___x_4996_);
v___x_4997_ = lean_array_push(v_category_4987_, v___x_4996_);
v___x_4998_ = lean_array_get_borrowed(v___x_4957_, v_subcategory_4954_, v_oldStackIdx_4946_);
lean_inc(v___x_4998_);
v___x_4999_ = lean_array_push(v_subcategory_4988_, v___x_4998_);
v___x_5000_ = lean_array_push(v_prefix_4989_, v___y_4959_);
v___x_5001_ = lean_unsigned_to_nat(1u);
v___x_5002_ = lean_nat_add(v_length_4990_, v___x_5001_);
lean_dec(v_length_4990_);
if (v_isShared_4993_ == 0)
{
lean_ctor_set(v___x_4992_, 4, v___x_5002_);
lean_ctor_set(v___x_4992_, 3, v___x_5000_);
lean_ctor_set(v___x_4992_, 2, v___x_4999_);
lean_ctor_set(v___x_4992_, 1, v___x_4997_);
lean_ctor_set(v___x_4992_, 0, v___x_4995_);
v___x_5004_ = v___x_4992_;
goto v_reusejp_5003_;
}
else
{
lean_object* v_reuseFailAlloc_5012_; 
v_reuseFailAlloc_5012_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5012_, 0, v___x_4995_);
lean_ctor_set(v_reuseFailAlloc_5012_, 1, v___x_4997_);
lean_ctor_set(v_reuseFailAlloc_5012_, 2, v___x_4999_);
lean_ctor_set(v_reuseFailAlloc_5012_, 3, v___x_5000_);
lean_ctor_set(v_reuseFailAlloc_5012_, 4, v___x_5002_);
v___x_5004_ = v_reuseFailAlloc_5012_;
goto v_reusejp_5003_;
}
v_reusejp_5003_:
{
lean_object* v___x_5005_; lean_object* v___x_5007_; 
lean_inc(v_size_4994_);
v___x_5005_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__2___redArg(v_stackMap_4965_, v___x_4968_, v_size_4994_);
if (v_isShared_4985_ == 0)
{
lean_ctor_set(v___x_4984_, 4, v___x_5004_);
v___x_5007_ = v___x_4984_;
goto v_reusejp_5006_;
}
else
{
lean_object* v_reuseFailAlloc_5011_; 
v_reuseFailAlloc_5011_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_5011_, 0, v_name_4973_);
lean_ctor_set(v_reuseFailAlloc_5011_, 1, v_processType_4974_);
lean_ctor_set(v_reuseFailAlloc_5011_, 2, v_samples_4976_);
lean_ctor_set(v_reuseFailAlloc_5011_, 3, v_markers_4977_);
lean_ctor_set(v_reuseFailAlloc_5011_, 4, v___x_5004_);
lean_ctor_set(v_reuseFailAlloc_5011_, 5, v_frameTable_4978_);
lean_ctor_set(v_reuseFailAlloc_5011_, 6, v_resourceTable_4979_);
lean_ctor_set(v_reuseFailAlloc_5011_, 7, v_nativeSymbols_4980_);
lean_ctor_set(v_reuseFailAlloc_5011_, 8, v_stringArray_4981_);
lean_ctor_set(v_reuseFailAlloc_5011_, 9, v_funcTable_4982_);
lean_ctor_set_uint8(v_reuseFailAlloc_5011_, sizeof(void*)*10, v_isMainThread_4975_);
v___x_5007_ = v_reuseFailAlloc_5011_;
goto v_reusejp_5006_;
}
v_reusejp_5006_:
{
lean_object* v___x_5008_; lean_object* v___x_5009_; lean_object* v___x_5010_; 
v___x_5008_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v___x_5008_, 0, v___x_5007_);
lean_ctor_set(v___x_5008_, 1, v_stringMap_4963_);
lean_ctor_set(v___x_5008_, 2, v_funcMap_4964_);
lean_ctor_set(v___x_5008_, 3, v___x_5005_);
lean_ctor_set_float(v___x_5008_, sizeof(void*)*4, v_lastTime_4966_);
v___x_5009_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5009_, 0, v___x_5008_);
lean_ctor_set(v___x_5009_, 1, v_sampleMap_4967_);
v___x_5010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5010_, 0, v_size_4994_);
lean_ctor_set(v___x_5010_, 1, v___x_5009_);
return v___x_5010_;
}
}
}
}
}
}
v___jp_5016_:
{
lean_object* v_func_5019_; lean_object* v_name_5020_; lean_object* v___x_5021_; lean_object* v___x_5022_; lean_object* v___x_5023_; lean_object* v___x_5024_; lean_object* v___x_5025_; lean_object* v_snd_5026_; lean_object* v_toThreadWithMaps_5027_; lean_object* v_fst_5028_; lean_object* v_sampleMap_5029_; lean_object* v_toThread_5030_; lean_object* v_stringMap_5031_; lean_object* v_funcMap_5032_; lean_object* v_stackMap_5033_; double v_lastTime_5034_; lean_object* v___x_5036_; uint8_t v_isShared_5037_; uint8_t v_isSharedCheck_5098_; 
v_func_5019_ = lean_ctor_get(v_frameTable_4949_, 4);
v_name_5020_ = lean_ctor_get(v_funcTable_4951_, 0);
v___x_5021_ = lean_array_get_borrowed(v___x_4957_, v_frame_4952_, v_oldStackIdx_4946_);
v___x_5022_ = lean_array_get_borrowed(v___x_4957_, v_func_5019_, v___x_5021_);
v___x_5023_ = lean_array_get_borrowed(v___x_4957_, v_name_5020_, v___x_5022_);
v___x_5024_ = lean_array_get_borrowed(v___x_5015_, v_stringArray_4950_, v___x_5023_);
lean_inc(v___x_5024_);
v___x_5025_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_getStrIdx(v___x_5024_, v_snd_5018_);
v_snd_5026_ = lean_ctor_get(v___x_5025_, 1);
lean_inc(v_snd_5026_);
v_toThreadWithMaps_5027_ = lean_ctor_get(v_snd_5026_, 0);
lean_inc_ref(v_toThreadWithMaps_5027_);
v_fst_5028_ = lean_ctor_get(v___x_5025_, 0);
lean_inc(v_fst_5028_);
lean_dec_ref(v___x_5025_);
v_sampleMap_5029_ = lean_ctor_get(v_snd_5026_, 1);
lean_inc_ref(v_sampleMap_5029_);
v_toThread_5030_ = lean_ctor_get(v_toThreadWithMaps_5027_, 0);
v_stringMap_5031_ = lean_ctor_get(v_toThreadWithMaps_5027_, 1);
v_funcMap_5032_ = lean_ctor_get(v_toThreadWithMaps_5027_, 2);
v_stackMap_5033_ = lean_ctor_get(v_toThreadWithMaps_5027_, 3);
v_lastTime_5034_ = lean_ctor_get_float(v_toThreadWithMaps_5027_, sizeof(void*)*4);
v_isSharedCheck_5098_ = !lean_is_exclusive(v_toThreadWithMaps_5027_);
if (v_isSharedCheck_5098_ == 0)
{
v___x_5036_ = v_toThreadWithMaps_5027_;
v_isShared_5037_ = v_isSharedCheck_5098_;
goto v_resetjp_5035_;
}
else
{
lean_inc(v_stackMap_5033_);
lean_inc(v_funcMap_5032_);
lean_inc(v_stringMap_5031_);
lean_inc(v_toThread_5030_);
lean_dec(v_toThreadWithMaps_5027_);
v___x_5036_ = lean_box(0);
v_isShared_5037_ = v_isSharedCheck_5098_;
goto v_resetjp_5035_;
}
v_resetjp_5035_:
{
lean_object* v___x_5038_; 
v___x_5038_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3___redArg(v_funcMap_5032_, v_fst_5028_);
if (lean_obj_tag(v___x_5038_) == 1)
{
lean_object* v_val_5039_; 
lean_del_object(v___x_5036_);
lean_dec(v_fst_5028_);
v_val_5039_ = lean_ctor_get(v___x_5038_, 0);
lean_inc(v_val_5039_);
lean_dec_ref_known(v___x_5038_, 1);
v___y_4959_ = v_fst_5017_;
v_fst_4960_ = v_val_5039_;
v_snd_4961_ = v_snd_5026_;
v_toThread_4962_ = v_toThread_5030_;
v_stringMap_4963_ = v_stringMap_5031_;
v_funcMap_4964_ = v_funcMap_5032_;
v_stackMap_4965_ = v_stackMap_5033_;
v_lastTime_4966_ = v_lastTime_5034_;
v_sampleMap_4967_ = v_sampleMap_5029_;
goto v___jp_4958_;
}
else
{
lean_object* v___x_5041_; uint8_t v_isShared_5042_; uint8_t v_isSharedCheck_5095_; 
lean_dec(v___x_5038_);
v_isSharedCheck_5095_ = !lean_is_exclusive(v_snd_5026_);
if (v_isSharedCheck_5095_ == 0)
{
lean_object* v_unused_5096_; lean_object* v_unused_5097_; 
v_unused_5096_ = lean_ctor_get(v_snd_5026_, 1);
lean_dec(v_unused_5096_);
v_unused_5097_ = lean_ctor_get(v_snd_5026_, 0);
lean_dec(v_unused_5097_);
v___x_5041_ = v_snd_5026_;
v_isShared_5042_ = v_isSharedCheck_5095_;
goto v_resetjp_5040_;
}
else
{
lean_dec(v_snd_5026_);
v___x_5041_ = lean_box(0);
v_isShared_5042_ = v_isSharedCheck_5095_;
goto v_resetjp_5040_;
}
v_resetjp_5040_:
{
lean_object* v_size_5043_; lean_object* v_name_5044_; lean_object* v_processType_5045_; uint8_t v_isMainThread_5046_; lean_object* v_samples_5047_; lean_object* v_markers_5048_; lean_object* v_stackTable_5049_; lean_object* v_frameTable_5050_; lean_object* v_resourceTable_5051_; lean_object* v_nativeSymbols_5052_; lean_object* v_stringArray_5053_; lean_object* v_funcTable_5054_; lean_object* v___x_5056_; uint8_t v_isShared_5057_; uint8_t v_isSharedCheck_5094_; 
v_size_5043_ = lean_ctor_get(v_funcMap_5032_, 0);
lean_inc(v_size_5043_);
v_name_5044_ = lean_ctor_get(v_toThread_5030_, 0);
v_processType_5045_ = lean_ctor_get(v_toThread_5030_, 1);
v_isMainThread_5046_ = lean_ctor_get_uint8(v_toThread_5030_, sizeof(void*)*10);
v_samples_5047_ = lean_ctor_get(v_toThread_5030_, 2);
v_markers_5048_ = lean_ctor_get(v_toThread_5030_, 3);
v_stackTable_5049_ = lean_ctor_get(v_toThread_5030_, 4);
v_frameTable_5050_ = lean_ctor_get(v_toThread_5030_, 5);
v_resourceTable_5051_ = lean_ctor_get(v_toThread_5030_, 6);
v_nativeSymbols_5052_ = lean_ctor_get(v_toThread_5030_, 7);
v_stringArray_5053_ = lean_ctor_get(v_toThread_5030_, 8);
v_funcTable_5054_ = lean_ctor_get(v_toThread_5030_, 9);
v_isSharedCheck_5094_ = !lean_is_exclusive(v_toThread_5030_);
if (v_isSharedCheck_5094_ == 0)
{
v___x_5056_ = v_toThread_5030_;
v_isShared_5057_ = v_isSharedCheck_5094_;
goto v_resetjp_5055_;
}
else
{
lean_inc(v_funcTable_5054_);
lean_inc(v_stringArray_5053_);
lean_inc(v_nativeSymbols_5052_);
lean_inc(v_resourceTable_5051_);
lean_inc(v_frameTable_5050_);
lean_inc(v_stackTable_5049_);
lean_inc(v_markers_5048_);
lean_inc(v_samples_5047_);
lean_inc(v_processType_5045_);
lean_inc(v_name_5044_);
lean_dec(v_toThread_5030_);
v___x_5056_ = lean_box(0);
v_isShared_5057_ = v_isSharedCheck_5094_;
goto v_resetjp_5055_;
}
v_resetjp_5055_:
{
lean_object* v___x_5058_; lean_object* v___x_5059_; lean_object* v___x_5060_; lean_object* v_name_5061_; lean_object* v_resource_5062_; lean_object* v_fileName_5063_; lean_object* v_lineNumber_5064_; lean_object* v_columnNumber_5065_; lean_object* v_length_5066_; lean_object* v___x_5068_; uint8_t v_isShared_5069_; uint8_t v_isSharedCheck_5091_; 
v___x_5058_ = lean_unsigned_to_nat(1u);
v___x_5059_ = lean_obj_once(&l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__1, &l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__1_once, _init_l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__1);
lean_inc(v_size_5043_);
v___x_5060_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_5060_, 0, v___x_5059_);
lean_ctor_set(v___x_5060_, 1, v___x_4957_);
lean_ctor_set(v___x_5060_, 2, v___x_4956_);
lean_ctor_set(v___x_5060_, 3, v___x_4956_);
lean_ctor_set(v___x_5060_, 4, v_size_5043_);
lean_ctor_set(v___x_5060_, 5, v___x_4956_);
lean_ctor_set(v___x_5060_, 6, v___x_4956_);
lean_ctor_set(v___x_5060_, 7, v___x_4956_);
lean_ctor_set(v___x_5060_, 8, v___x_4956_);
lean_ctor_set(v___x_5060_, 9, v___x_4956_);
v_name_5061_ = lean_ctor_get(v_funcTable_5054_, 0);
v_resource_5062_ = lean_ctor_get(v_funcTable_5054_, 3);
v_fileName_5063_ = lean_ctor_get(v_funcTable_5054_, 4);
v_lineNumber_5064_ = lean_ctor_get(v_funcTable_5054_, 5);
v_columnNumber_5065_ = lean_ctor_get(v_funcTable_5054_, 6);
v_length_5066_ = lean_ctor_get(v_funcTable_5054_, 7);
v_isSharedCheck_5091_ = !lean_is_exclusive(v_funcTable_5054_);
if (v_isSharedCheck_5091_ == 0)
{
lean_object* v_unused_5092_; lean_object* v_unused_5093_; 
v_unused_5092_ = lean_ctor_get(v_funcTable_5054_, 2);
lean_dec(v_unused_5092_);
v_unused_5093_ = lean_ctor_get(v_funcTable_5054_, 1);
lean_dec(v_unused_5093_);
v___x_5068_ = v_funcTable_5054_;
v_isShared_5069_ = v_isSharedCheck_5091_;
goto v_resetjp_5067_;
}
else
{
lean_inc(v_length_5066_);
lean_inc(v_columnNumber_5065_);
lean_inc(v_lineNumber_5064_);
lean_inc(v_fileName_5063_);
lean_inc(v_resource_5062_);
lean_inc(v_name_5061_);
lean_dec(v_funcTable_5054_);
v___x_5068_ = lean_box(0);
v_isShared_5069_ = v_isSharedCheck_5091_;
goto v_resetjp_5067_;
}
v_resetjp_5067_:
{
lean_object* v___x_5070_; lean_object* v___x_5071_; lean_object* v___x_5072_; lean_object* v___x_5073_; lean_object* v___x_5074_; lean_object* v___x_5075_; lean_object* v___x_5076_; lean_object* v___x_5077_; lean_object* v___x_5079_; 
v___x_5070_ = l_Lean_Firefox_FrameTable_push(v_frameTable_5050_, v___x_5060_);
lean_inc(v_fst_5028_);
v___x_5071_ = lean_array_push(v_name_5061_, v_fst_5028_);
v___x_5072_ = ((lean_object*)(l___private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go___closed__2));
v___x_5073_ = lean_array_push(v_resource_5062_, v___x_5059_);
v___x_5074_ = lean_array_push(v_fileName_5063_, v___x_4956_);
v___x_5075_ = lean_array_push(v_lineNumber_5064_, v___x_4956_);
v___x_5076_ = lean_array_push(v_columnNumber_5065_, v___x_4956_);
v___x_5077_ = lean_nat_add(v_length_5066_, v___x_5058_);
lean_dec(v_length_5066_);
if (v_isShared_5069_ == 0)
{
lean_ctor_set(v___x_5068_, 7, v___x_5077_);
lean_ctor_set(v___x_5068_, 6, v___x_5076_);
lean_ctor_set(v___x_5068_, 5, v___x_5075_);
lean_ctor_set(v___x_5068_, 4, v___x_5074_);
lean_ctor_set(v___x_5068_, 3, v___x_5073_);
lean_ctor_set(v___x_5068_, 2, v___x_5072_);
lean_ctor_set(v___x_5068_, 1, v___x_5072_);
lean_ctor_set(v___x_5068_, 0, v___x_5071_);
v___x_5079_ = v___x_5068_;
goto v_reusejp_5078_;
}
else
{
lean_object* v_reuseFailAlloc_5090_; 
v_reuseFailAlloc_5090_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_5090_, 0, v___x_5071_);
lean_ctor_set(v_reuseFailAlloc_5090_, 1, v___x_5072_);
lean_ctor_set(v_reuseFailAlloc_5090_, 2, v___x_5072_);
lean_ctor_set(v_reuseFailAlloc_5090_, 3, v___x_5073_);
lean_ctor_set(v_reuseFailAlloc_5090_, 4, v___x_5074_);
lean_ctor_set(v_reuseFailAlloc_5090_, 5, v___x_5075_);
lean_ctor_set(v_reuseFailAlloc_5090_, 6, v___x_5076_);
lean_ctor_set(v_reuseFailAlloc_5090_, 7, v___x_5077_);
v___x_5079_ = v_reuseFailAlloc_5090_;
goto v_reusejp_5078_;
}
v_reusejp_5078_:
{
lean_object* v___x_5081_; 
if (v_isShared_5057_ == 0)
{
lean_ctor_set(v___x_5056_, 9, v___x_5079_);
lean_ctor_set(v___x_5056_, 5, v___x_5070_);
v___x_5081_ = v___x_5056_;
goto v_reusejp_5080_;
}
else
{
lean_object* v_reuseFailAlloc_5089_; 
v_reuseFailAlloc_5089_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_5089_, 0, v_name_5044_);
lean_ctor_set(v_reuseFailAlloc_5089_, 1, v_processType_5045_);
lean_ctor_set(v_reuseFailAlloc_5089_, 2, v_samples_5047_);
lean_ctor_set(v_reuseFailAlloc_5089_, 3, v_markers_5048_);
lean_ctor_set(v_reuseFailAlloc_5089_, 4, v_stackTable_5049_);
lean_ctor_set(v_reuseFailAlloc_5089_, 5, v___x_5070_);
lean_ctor_set(v_reuseFailAlloc_5089_, 6, v_resourceTable_5051_);
lean_ctor_set(v_reuseFailAlloc_5089_, 7, v_nativeSymbols_5052_);
lean_ctor_set(v_reuseFailAlloc_5089_, 8, v_stringArray_5053_);
lean_ctor_set(v_reuseFailAlloc_5089_, 9, v___x_5079_);
lean_ctor_set_uint8(v_reuseFailAlloc_5089_, sizeof(void*)*10, v_isMainThread_5046_);
v___x_5081_ = v_reuseFailAlloc_5089_;
goto v_reusejp_5080_;
}
v_reusejp_5080_:
{
lean_object* v___x_5082_; lean_object* v___x_5084_; 
lean_inc(v_size_5043_);
v___x_5082_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4___redArg(v_funcMap_5032_, v_fst_5028_, v_size_5043_);
lean_inc_ref(v_stackMap_5033_);
lean_inc_ref(v___x_5082_);
lean_inc_ref(v_stringMap_5031_);
lean_inc_ref(v___x_5081_);
if (v_isShared_5037_ == 0)
{
lean_ctor_set(v___x_5036_, 2, v___x_5082_);
lean_ctor_set(v___x_5036_, 0, v___x_5081_);
v___x_5084_ = v___x_5036_;
goto v_reusejp_5083_;
}
else
{
lean_object* v_reuseFailAlloc_5088_; 
v_reuseFailAlloc_5088_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v_reuseFailAlloc_5088_, 0, v___x_5081_);
lean_ctor_set(v_reuseFailAlloc_5088_, 1, v_stringMap_5031_);
lean_ctor_set(v_reuseFailAlloc_5088_, 2, v___x_5082_);
lean_ctor_set(v_reuseFailAlloc_5088_, 3, v_stackMap_5033_);
lean_ctor_set_float(v_reuseFailAlloc_5088_, sizeof(void*)*4, v_lastTime_5034_);
v___x_5084_ = v_reuseFailAlloc_5088_;
goto v_reusejp_5083_;
}
v_reusejp_5083_:
{
lean_object* v___x_5086_; 
lean_inc_ref(v_sampleMap_5029_);
if (v_isShared_5042_ == 0)
{
lean_ctor_set(v___x_5041_, 0, v___x_5084_);
v___x_5086_ = v___x_5041_;
goto v_reusejp_5085_;
}
else
{
lean_object* v_reuseFailAlloc_5087_; 
v_reuseFailAlloc_5087_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5087_, 0, v___x_5084_);
lean_ctor_set(v_reuseFailAlloc_5087_, 1, v_sampleMap_5029_);
v___x_5086_ = v_reuseFailAlloc_5087_;
goto v_reusejp_5085_;
}
v_reusejp_5085_:
{
v___y_4959_ = v_fst_5017_;
v_fst_4960_ = v_size_5043_;
v_snd_4961_ = v___x_5086_;
v_toThread_4962_ = v___x_5081_;
v_stringMap_4963_ = v_stringMap_5031_;
v_funcMap_4964_ = v___x_5082_;
v_stackMap_4965_ = v_stackMap_5033_;
v_lastTime_4966_ = v_lastTime_5034_;
v_sampleMap_4967_ = v_sampleMap_5029_;
goto v___jp_4958_;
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
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideStacks___boxed(lean_object* v_add_5111_, lean_object* v_oldStackIdx_5112_, lean_object* v_a_5113_){
_start:
{
lean_object* v_res_5114_; 
v_res_5114_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideStacks(v_add_5111_, v_oldStackIdx_5112_, v_a_5113_);
lean_dec(v_oldStackIdx_5112_);
lean_dec_ref(v_add_5111_);
return v_res_5114_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg___boxed__const__1(void){
_start:
{
double v___x_5115_; lean_object* v___x_5116_; 
v___x_5115_ = l_Lean_Firefox_instInhabitedMilliseconds_default;
v___x_5116_ = lean_box_float(v___x_5115_);
return v___x_5116_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg(lean_object* v_upperBound_5119_, lean_object* v___x_5120_, lean_object* v_add_5121_, lean_object* v_a_5122_, lean_object* v_b_5123_, lean_object* v___y_5124_){
_start:
{
lean_object* v_a_5126_; lean_object* v_snd_5127_; uint8_t v___x_5131_; 
v___x_5131_ = lean_nat_dec_lt(v_a_5122_, v_upperBound_5119_);
if (v___x_5131_ == 0)
{
lean_object* v___x_5132_; 
lean_dec(v_a_5122_);
v___x_5132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5132_, 0, v_b_5123_);
lean_ctor_set(v___x_5132_, 1, v___y_5124_);
return v___x_5132_;
}
else
{
lean_object* v_stack_5133_; lean_object* v_weight_5134_; lean_object* v___x_5135_; lean_object* v___x_5136_; lean_object* v___x_5137_; lean_object* v_snd_5138_; lean_object* v_fst_5139_; lean_object* v_toThreadWithMaps_5140_; lean_object* v_sampleMap_5141_; lean_object* v___x_5143_; uint8_t v_isShared_5144_; uint8_t v_isSharedCheck_5270_; 
v_stack_5133_ = lean_ctor_get(v___x_5120_, 0);
v_weight_5134_ = lean_ctor_get(v___x_5120_, 2);
v___x_5135_ = lean_unsigned_to_nat(0u);
v___x_5136_ = lean_array_get_borrowed(v___x_5135_, v_stack_5133_, v_a_5122_);
v___x_5137_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideStacks(v_add_5121_, v___x_5136_, v___y_5124_);
v_snd_5138_ = lean_ctor_get(v___x_5137_, 1);
lean_inc(v_snd_5138_);
v_fst_5139_ = lean_ctor_get(v___x_5137_, 0);
lean_inc(v_fst_5139_);
lean_dec_ref(v___x_5137_);
v_toThreadWithMaps_5140_ = lean_ctor_get(v_snd_5138_, 0);
v_sampleMap_5141_ = lean_ctor_get(v_snd_5138_, 1);
v_isSharedCheck_5270_ = !lean_is_exclusive(v_snd_5138_);
if (v_isSharedCheck_5270_ == 0)
{
v___x_5143_ = v_snd_5138_;
v_isShared_5144_ = v_isSharedCheck_5270_;
goto v_resetjp_5142_;
}
else
{
lean_inc(v_sampleMap_5141_);
lean_inc(v_toThreadWithMaps_5140_);
lean_dec(v_snd_5138_);
v___x_5143_ = lean_box(0);
v_isShared_5144_ = v_isSharedCheck_5270_;
goto v_resetjp_5142_;
}
v_resetjp_5142_:
{
lean_object* v___x_5145_; lean_object* v___x_5146_; 
v___x_5145_ = lean_box(0);
v___x_5146_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__3___redArg(v_sampleMap_5141_, v_fst_5139_);
if (lean_obj_tag(v___x_5146_) == 1)
{
lean_object* v_toThread_5147_; lean_object* v_samples_5148_; lean_object* v_val_5149_; lean_object* v_stringMap_5150_; lean_object* v_funcMap_5151_; lean_object* v_stackMap_5152_; double v_lastTime_5153_; lean_object* v___x_5155_; uint8_t v_isShared_5156_; uint8_t v_isSharedCheck_5203_; 
lean_dec(v_fst_5139_);
v_toThread_5147_ = lean_ctor_get(v_toThreadWithMaps_5140_, 0);
lean_inc_ref(v_toThread_5147_);
v_samples_5148_ = lean_ctor_get(v_toThread_5147_, 2);
lean_inc_ref(v_samples_5148_);
v_val_5149_ = lean_ctor_get(v___x_5146_, 0);
lean_inc(v_val_5149_);
lean_dec_ref_known(v___x_5146_, 1);
v_stringMap_5150_ = lean_ctor_get(v_toThreadWithMaps_5140_, 1);
v_funcMap_5151_ = lean_ctor_get(v_toThreadWithMaps_5140_, 2);
v_stackMap_5152_ = lean_ctor_get(v_toThreadWithMaps_5140_, 3);
v_lastTime_5153_ = lean_ctor_get_float(v_toThreadWithMaps_5140_, sizeof(void*)*4);
v_isSharedCheck_5203_ = !lean_is_exclusive(v_toThreadWithMaps_5140_);
if (v_isSharedCheck_5203_ == 0)
{
lean_object* v_unused_5204_; 
v_unused_5204_ = lean_ctor_get(v_toThreadWithMaps_5140_, 0);
lean_dec(v_unused_5204_);
v___x_5155_ = v_toThreadWithMaps_5140_;
v_isShared_5156_ = v_isSharedCheck_5203_;
goto v_resetjp_5154_;
}
else
{
lean_inc(v_stackMap_5152_);
lean_inc(v_funcMap_5151_);
lean_inc(v_stringMap_5150_);
lean_dec(v_toThreadWithMaps_5140_);
v___x_5155_ = lean_box(0);
v_isShared_5156_ = v_isSharedCheck_5203_;
goto v_resetjp_5154_;
}
v_resetjp_5154_:
{
lean_object* v_name_5157_; lean_object* v_processType_5158_; uint8_t v_isMainThread_5159_; lean_object* v_markers_5160_; lean_object* v_stackTable_5161_; lean_object* v_frameTable_5162_; lean_object* v_resourceTable_5163_; lean_object* v_nativeSymbols_5164_; lean_object* v_stringArray_5165_; lean_object* v_funcTable_5166_; lean_object* v___x_5168_; uint8_t v_isShared_5169_; uint8_t v_isSharedCheck_5201_; 
v_name_5157_ = lean_ctor_get(v_toThread_5147_, 0);
v_processType_5158_ = lean_ctor_get(v_toThread_5147_, 1);
v_isMainThread_5159_ = lean_ctor_get_uint8(v_toThread_5147_, sizeof(void*)*10);
v_markers_5160_ = lean_ctor_get(v_toThread_5147_, 3);
v_stackTable_5161_ = lean_ctor_get(v_toThread_5147_, 4);
v_frameTable_5162_ = lean_ctor_get(v_toThread_5147_, 5);
v_resourceTable_5163_ = lean_ctor_get(v_toThread_5147_, 6);
v_nativeSymbols_5164_ = lean_ctor_get(v_toThread_5147_, 7);
v_stringArray_5165_ = lean_ctor_get(v_toThread_5147_, 8);
v_funcTable_5166_ = lean_ctor_get(v_toThread_5147_, 9);
v_isSharedCheck_5201_ = !lean_is_exclusive(v_toThread_5147_);
if (v_isSharedCheck_5201_ == 0)
{
lean_object* v_unused_5202_; 
v_unused_5202_ = lean_ctor_get(v_toThread_5147_, 2);
lean_dec(v_unused_5202_);
v___x_5168_ = v_toThread_5147_;
v_isShared_5169_ = v_isSharedCheck_5201_;
goto v_resetjp_5167_;
}
else
{
lean_inc(v_funcTable_5166_);
lean_inc(v_stringArray_5165_);
lean_inc(v_nativeSymbols_5164_);
lean_inc(v_resourceTable_5163_);
lean_inc(v_frameTable_5162_);
lean_inc(v_stackTable_5161_);
lean_inc(v_markers_5160_);
lean_inc(v_processType_5158_);
lean_inc(v_name_5157_);
lean_dec(v_toThread_5147_);
v___x_5168_ = lean_box(0);
v_isShared_5169_ = v_isSharedCheck_5201_;
goto v_resetjp_5167_;
}
v_resetjp_5167_:
{
lean_object* v_stack_5170_; lean_object* v_time_5171_; lean_object* v_weight_5172_; lean_object* v_weightType_5173_; lean_object* v_threadCPUDelta_5174_; lean_object* v_length_5175_; lean_object* v___x_5177_; uint8_t v_isShared_5178_; uint8_t v_isSharedCheck_5200_; 
v_stack_5170_ = lean_ctor_get(v_samples_5148_, 0);
v_time_5171_ = lean_ctor_get(v_samples_5148_, 1);
v_weight_5172_ = lean_ctor_get(v_samples_5148_, 2);
v_weightType_5173_ = lean_ctor_get(v_samples_5148_, 3);
v_threadCPUDelta_5174_ = lean_ctor_get(v_samples_5148_, 4);
v_length_5175_ = lean_ctor_get(v_samples_5148_, 5);
v_isSharedCheck_5200_ = !lean_is_exclusive(v_samples_5148_);
if (v_isSharedCheck_5200_ == 0)
{
v___x_5177_ = v_samples_5148_;
v_isShared_5178_ = v_isSharedCheck_5200_;
goto v_resetjp_5176_;
}
else
{
lean_inc(v_length_5175_);
lean_inc(v_threadCPUDelta_5174_);
lean_inc(v_weightType_5173_);
lean_inc(v_weight_5172_);
lean_inc(v_time_5171_);
lean_inc(v_stack_5170_);
lean_dec(v_samples_5148_);
v___x_5177_ = lean_box(0);
v_isShared_5178_ = v_isSharedCheck_5200_;
goto v_resetjp_5176_;
}
v_resetjp_5176_:
{
lean_object* v___x_5179_; lean_object* v___x_5180_; lean_object* v___x_5181_; lean_object* v___x_5182_; double v___x_5183_; double v___x_5184_; double v___x_5185_; lean_object* v___x_5186_; lean_object* v___x_5187_; lean_object* v___x_5189_; 
v___x_5179_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg___boxed__const__1;
v___x_5180_ = lean_array_get_borrowed(v___x_5179_, v_weight_5172_, v_val_5149_);
v___x_5181_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg___boxed__const__1;
v___x_5182_ = lean_array_get_borrowed(v___x_5181_, v_weight_5134_, v_a_5122_);
v___x_5183_ = lean_unbox_float(v___x_5180_);
v___x_5184_ = lean_unbox_float(v___x_5182_);
v___x_5185_ = lean_float_add(v___x_5183_, v___x_5184_);
v___x_5186_ = lean_box_float(v___x_5185_);
v___x_5187_ = lean_array_set(v_weight_5172_, v_val_5149_, v___x_5186_);
lean_dec(v_val_5149_);
if (v_isShared_5178_ == 0)
{
lean_ctor_set(v___x_5177_, 2, v___x_5187_);
v___x_5189_ = v___x_5177_;
goto v_reusejp_5188_;
}
else
{
lean_object* v_reuseFailAlloc_5199_; 
v_reuseFailAlloc_5199_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_5199_, 0, v_stack_5170_);
lean_ctor_set(v_reuseFailAlloc_5199_, 1, v_time_5171_);
lean_ctor_set(v_reuseFailAlloc_5199_, 2, v___x_5187_);
lean_ctor_set(v_reuseFailAlloc_5199_, 3, v_weightType_5173_);
lean_ctor_set(v_reuseFailAlloc_5199_, 4, v_threadCPUDelta_5174_);
lean_ctor_set(v_reuseFailAlloc_5199_, 5, v_length_5175_);
v___x_5189_ = v_reuseFailAlloc_5199_;
goto v_reusejp_5188_;
}
v_reusejp_5188_:
{
lean_object* v___x_5191_; 
if (v_isShared_5169_ == 0)
{
lean_ctor_set(v___x_5168_, 2, v___x_5189_);
v___x_5191_ = v___x_5168_;
goto v_reusejp_5190_;
}
else
{
lean_object* v_reuseFailAlloc_5198_; 
v_reuseFailAlloc_5198_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_5198_, 0, v_name_5157_);
lean_ctor_set(v_reuseFailAlloc_5198_, 1, v_processType_5158_);
lean_ctor_set(v_reuseFailAlloc_5198_, 2, v___x_5189_);
lean_ctor_set(v_reuseFailAlloc_5198_, 3, v_markers_5160_);
lean_ctor_set(v_reuseFailAlloc_5198_, 4, v_stackTable_5161_);
lean_ctor_set(v_reuseFailAlloc_5198_, 5, v_frameTable_5162_);
lean_ctor_set(v_reuseFailAlloc_5198_, 6, v_resourceTable_5163_);
lean_ctor_set(v_reuseFailAlloc_5198_, 7, v_nativeSymbols_5164_);
lean_ctor_set(v_reuseFailAlloc_5198_, 8, v_stringArray_5165_);
lean_ctor_set(v_reuseFailAlloc_5198_, 9, v_funcTable_5166_);
lean_ctor_set_uint8(v_reuseFailAlloc_5198_, sizeof(void*)*10, v_isMainThread_5159_);
v___x_5191_ = v_reuseFailAlloc_5198_;
goto v_reusejp_5190_;
}
v_reusejp_5190_:
{
lean_object* v___x_5193_; 
if (v_isShared_5156_ == 0)
{
lean_ctor_set(v___x_5155_, 0, v___x_5191_);
v___x_5193_ = v___x_5155_;
goto v_reusejp_5192_;
}
else
{
lean_object* v_reuseFailAlloc_5197_; 
v_reuseFailAlloc_5197_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v_reuseFailAlloc_5197_, 0, v___x_5191_);
lean_ctor_set(v_reuseFailAlloc_5197_, 1, v_stringMap_5150_);
lean_ctor_set(v_reuseFailAlloc_5197_, 2, v_funcMap_5151_);
lean_ctor_set(v_reuseFailAlloc_5197_, 3, v_stackMap_5152_);
lean_ctor_set_float(v_reuseFailAlloc_5197_, sizeof(void*)*4, v_lastTime_5153_);
v___x_5193_ = v_reuseFailAlloc_5197_;
goto v_reusejp_5192_;
}
v_reusejp_5192_:
{
lean_object* v___x_5195_; 
if (v_isShared_5144_ == 0)
{
lean_ctor_set(v___x_5143_, 0, v___x_5193_);
v___x_5195_ = v___x_5143_;
goto v_reusejp_5194_;
}
else
{
lean_object* v_reuseFailAlloc_5196_; 
v_reuseFailAlloc_5196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5196_, 0, v___x_5193_);
lean_ctor_set(v_reuseFailAlloc_5196_, 1, v_sampleMap_5141_);
v___x_5195_ = v_reuseFailAlloc_5196_;
goto v_reusejp_5194_;
}
v_reusejp_5194_:
{
v_a_5126_ = v___x_5145_;
v_snd_5127_ = v___x_5195_;
goto v___jp_5125_;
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
lean_object* v_toThread_5205_; lean_object* v_samples_5206_; lean_object* v_stringMap_5207_; lean_object* v_funcMap_5208_; lean_object* v_stackMap_5209_; double v_lastTime_5210_; lean_object* v___x_5212_; uint8_t v_isShared_5213_; uint8_t v_isSharedCheck_5268_; 
lean_dec(v___x_5146_);
v_toThread_5205_ = lean_ctor_get(v_toThreadWithMaps_5140_, 0);
lean_inc_ref(v_toThread_5205_);
v_samples_5206_ = lean_ctor_get(v_toThread_5205_, 2);
lean_inc_ref(v_samples_5206_);
v_stringMap_5207_ = lean_ctor_get(v_toThreadWithMaps_5140_, 1);
v_funcMap_5208_ = lean_ctor_get(v_toThreadWithMaps_5140_, 2);
v_stackMap_5209_ = lean_ctor_get(v_toThreadWithMaps_5140_, 3);
v_lastTime_5210_ = lean_ctor_get_float(v_toThreadWithMaps_5140_, sizeof(void*)*4);
v_isSharedCheck_5268_ = !lean_is_exclusive(v_toThreadWithMaps_5140_);
if (v_isSharedCheck_5268_ == 0)
{
lean_object* v_unused_5269_; 
v_unused_5269_ = lean_ctor_get(v_toThreadWithMaps_5140_, 0);
lean_dec(v_unused_5269_);
v___x_5212_ = v_toThreadWithMaps_5140_;
v_isShared_5213_ = v_isSharedCheck_5268_;
goto v_resetjp_5211_;
}
else
{
lean_inc(v_stackMap_5209_);
lean_inc(v_funcMap_5208_);
lean_inc(v_stringMap_5207_);
lean_dec(v_toThreadWithMaps_5140_);
v___x_5212_ = lean_box(0);
v_isShared_5213_ = v_isSharedCheck_5268_;
goto v_resetjp_5211_;
}
v_resetjp_5211_:
{
lean_object* v_name_5214_; lean_object* v_processType_5215_; uint8_t v_isMainThread_5216_; lean_object* v_markers_5217_; lean_object* v_stackTable_5218_; lean_object* v_frameTable_5219_; lean_object* v_resourceTable_5220_; lean_object* v_nativeSymbols_5221_; lean_object* v_stringArray_5222_; lean_object* v_funcTable_5223_; lean_object* v___x_5225_; uint8_t v_isShared_5226_; uint8_t v_isSharedCheck_5266_; 
v_name_5214_ = lean_ctor_get(v_toThread_5205_, 0);
v_processType_5215_ = lean_ctor_get(v_toThread_5205_, 1);
v_isMainThread_5216_ = lean_ctor_get_uint8(v_toThread_5205_, sizeof(void*)*10);
v_markers_5217_ = lean_ctor_get(v_toThread_5205_, 3);
v_stackTable_5218_ = lean_ctor_get(v_toThread_5205_, 4);
v_frameTable_5219_ = lean_ctor_get(v_toThread_5205_, 5);
v_resourceTable_5220_ = lean_ctor_get(v_toThread_5205_, 6);
v_nativeSymbols_5221_ = lean_ctor_get(v_toThread_5205_, 7);
v_stringArray_5222_ = lean_ctor_get(v_toThread_5205_, 8);
v_funcTable_5223_ = lean_ctor_get(v_toThread_5205_, 9);
v_isSharedCheck_5266_ = !lean_is_exclusive(v_toThread_5205_);
if (v_isSharedCheck_5266_ == 0)
{
lean_object* v_unused_5267_; 
v_unused_5267_ = lean_ctor_get(v_toThread_5205_, 2);
lean_dec(v_unused_5267_);
v___x_5225_ = v_toThread_5205_;
v_isShared_5226_ = v_isSharedCheck_5266_;
goto v_resetjp_5224_;
}
else
{
lean_inc(v_funcTable_5223_);
lean_inc(v_stringArray_5222_);
lean_inc(v_nativeSymbols_5221_);
lean_inc(v_resourceTable_5220_);
lean_inc(v_frameTable_5219_);
lean_inc(v_stackTable_5218_);
lean_inc(v_markers_5217_);
lean_inc(v_processType_5215_);
lean_inc(v_name_5214_);
lean_dec(v_toThread_5205_);
v___x_5225_ = lean_box(0);
v_isShared_5226_ = v_isSharedCheck_5266_;
goto v_resetjp_5224_;
}
v_resetjp_5224_:
{
lean_object* v_stack_5227_; lean_object* v_time_5228_; lean_object* v_weight_5229_; lean_object* v_threadCPUDelta_5230_; lean_object* v_length_5231_; lean_object* v___x_5233_; uint8_t v_isShared_5234_; uint8_t v_isSharedCheck_5264_; 
v_stack_5227_ = lean_ctor_get(v_samples_5206_, 0);
v_time_5228_ = lean_ctor_get(v_samples_5206_, 1);
v_weight_5229_ = lean_ctor_get(v_samples_5206_, 2);
v_threadCPUDelta_5230_ = lean_ctor_get(v_samples_5206_, 4);
v_length_5231_ = lean_ctor_get(v_samples_5206_, 5);
v_isSharedCheck_5264_ = !lean_is_exclusive(v_samples_5206_);
if (v_isSharedCheck_5264_ == 0)
{
lean_object* v_unused_5265_; 
v_unused_5265_ = lean_ctor_get(v_samples_5206_, 3);
lean_dec(v_unused_5265_);
v___x_5233_ = v_samples_5206_;
v_isShared_5234_ = v_isSharedCheck_5264_;
goto v_resetjp_5232_;
}
else
{
lean_inc(v_length_5231_);
lean_inc(v_threadCPUDelta_5230_);
lean_inc(v_weight_5229_);
lean_inc(v_time_5228_);
lean_inc(v_stack_5227_);
lean_dec(v_samples_5206_);
v___x_5233_ = lean_box(0);
v_isShared_5234_ = v_isSharedCheck_5264_;
goto v_resetjp_5232_;
}
v_resetjp_5232_:
{
lean_object* v_size_5235_; lean_object* v___x_5236_; lean_object* v___x_5237_; double v___x_5238_; double v___x_5239_; double v___x_5240_; lean_object* v___x_5241_; lean_object* v___x_5242_; lean_object* v___x_5243_; lean_object* v___x_5244_; lean_object* v___x_5245_; lean_object* v___x_5246_; lean_object* v___x_5247_; lean_object* v___x_5248_; lean_object* v___x_5249_; lean_object* v___x_5250_; lean_object* v___x_5252_; 
v_size_5235_ = lean_ctor_get(v_sampleMap_5141_, 0);
lean_inc(v_size_5235_);
v___x_5236_ = lean_array_get_size(v_time_5228_);
lean_inc(v_fst_5139_);
v___x_5237_ = lean_array_push(v_stack_5227_, v_fst_5139_);
v___x_5238_ = lean_float_of_nat(v___x_5236_);
v___x_5239_ = lean_float_of_bits(4652007308841189376ULL);
v___x_5240_ = lean_float_mul(v___x_5238_, v___x_5239_);
v___x_5241_ = lean_box_float(v___x_5240_);
v___x_5242_ = lean_array_push(v_time_5228_, v___x_5241_);
v___x_5243_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg___boxed__const__1;
v___x_5244_ = lean_array_get_borrowed(v___x_5243_, v_weight_5134_, v_a_5122_);
lean_inc(v___x_5244_);
v___x_5245_ = lean_array_push(v_weight_5229_, v___x_5244_);
v___x_5246_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__0___closed__0));
v___x_5247_ = lean_unsigned_to_nat(1u);
v___x_5248_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg___boxed__const__2));
v___x_5249_ = lean_array_push(v_threadCPUDelta_5230_, v___x_5248_);
v___x_5250_ = lean_nat_add(v_length_5231_, v___x_5247_);
lean_dec(v_length_5231_);
if (v_isShared_5234_ == 0)
{
lean_ctor_set(v___x_5233_, 5, v___x_5250_);
lean_ctor_set(v___x_5233_, 4, v___x_5249_);
lean_ctor_set(v___x_5233_, 3, v___x_5246_);
lean_ctor_set(v___x_5233_, 2, v___x_5245_);
lean_ctor_set(v___x_5233_, 1, v___x_5242_);
lean_ctor_set(v___x_5233_, 0, v___x_5237_);
v___x_5252_ = v___x_5233_;
goto v_reusejp_5251_;
}
else
{
lean_object* v_reuseFailAlloc_5263_; 
v_reuseFailAlloc_5263_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_5263_, 0, v___x_5237_);
lean_ctor_set(v_reuseFailAlloc_5263_, 1, v___x_5242_);
lean_ctor_set(v_reuseFailAlloc_5263_, 2, v___x_5245_);
lean_ctor_set(v_reuseFailAlloc_5263_, 3, v___x_5246_);
lean_ctor_set(v_reuseFailAlloc_5263_, 4, v___x_5249_);
lean_ctor_set(v_reuseFailAlloc_5263_, 5, v___x_5250_);
v___x_5252_ = v_reuseFailAlloc_5263_;
goto v_reusejp_5251_;
}
v_reusejp_5251_:
{
lean_object* v___x_5253_; lean_object* v___x_5255_; 
v___x_5253_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_addTrace_go_spec__4___redArg(v_sampleMap_5141_, v_fst_5139_, v_size_5235_);
if (v_isShared_5226_ == 0)
{
lean_ctor_set(v___x_5225_, 2, v___x_5252_);
v___x_5255_ = v___x_5225_;
goto v_reusejp_5254_;
}
else
{
lean_object* v_reuseFailAlloc_5262_; 
v_reuseFailAlloc_5262_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_5262_, 0, v_name_5214_);
lean_ctor_set(v_reuseFailAlloc_5262_, 1, v_processType_5215_);
lean_ctor_set(v_reuseFailAlloc_5262_, 2, v___x_5252_);
lean_ctor_set(v_reuseFailAlloc_5262_, 3, v_markers_5217_);
lean_ctor_set(v_reuseFailAlloc_5262_, 4, v_stackTable_5218_);
lean_ctor_set(v_reuseFailAlloc_5262_, 5, v_frameTable_5219_);
lean_ctor_set(v_reuseFailAlloc_5262_, 6, v_resourceTable_5220_);
lean_ctor_set(v_reuseFailAlloc_5262_, 7, v_nativeSymbols_5221_);
lean_ctor_set(v_reuseFailAlloc_5262_, 8, v_stringArray_5222_);
lean_ctor_set(v_reuseFailAlloc_5262_, 9, v_funcTable_5223_);
lean_ctor_set_uint8(v_reuseFailAlloc_5262_, sizeof(void*)*10, v_isMainThread_5216_);
v___x_5255_ = v_reuseFailAlloc_5262_;
goto v_reusejp_5254_;
}
v_reusejp_5254_:
{
lean_object* v___x_5257_; 
if (v_isShared_5213_ == 0)
{
lean_ctor_set(v___x_5212_, 0, v___x_5255_);
v___x_5257_ = v___x_5212_;
goto v_reusejp_5256_;
}
else
{
lean_object* v_reuseFailAlloc_5261_; 
v_reuseFailAlloc_5261_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v_reuseFailAlloc_5261_, 0, v___x_5255_);
lean_ctor_set(v_reuseFailAlloc_5261_, 1, v_stringMap_5207_);
lean_ctor_set(v_reuseFailAlloc_5261_, 2, v_funcMap_5208_);
lean_ctor_set(v_reuseFailAlloc_5261_, 3, v_stackMap_5209_);
lean_ctor_set_float(v_reuseFailAlloc_5261_, sizeof(void*)*4, v_lastTime_5210_);
v___x_5257_ = v_reuseFailAlloc_5261_;
goto v_reusejp_5256_;
}
v_reusejp_5256_:
{
lean_object* v___x_5259_; 
if (v_isShared_5144_ == 0)
{
lean_ctor_set(v___x_5143_, 1, v___x_5253_);
lean_ctor_set(v___x_5143_, 0, v___x_5257_);
v___x_5259_ = v___x_5143_;
goto v_reusejp_5258_;
}
else
{
lean_object* v_reuseFailAlloc_5260_; 
v_reuseFailAlloc_5260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5260_, 0, v___x_5257_);
lean_ctor_set(v_reuseFailAlloc_5260_, 1, v___x_5253_);
v___x_5259_ = v_reuseFailAlloc_5260_;
goto v_reusejp_5258_;
}
v_reusejp_5258_:
{
v_a_5126_ = v___x_5145_;
v_snd_5127_ = v___x_5259_;
goto v___jp_5125_;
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
v___jp_5125_:
{
lean_object* v___x_5128_; lean_object* v___x_5129_; 
v___x_5128_ = lean_unsigned_to_nat(1u);
v___x_5129_ = lean_nat_add(v_a_5122_, v___x_5128_);
lean_dec(v_a_5122_);
v_a_5122_ = v___x_5129_;
v_b_5123_ = v_a_5126_;
v___y_5124_ = v_snd_5127_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg___boxed(lean_object* v_upperBound_5271_, lean_object* v___x_5272_, lean_object* v_add_5273_, lean_object* v_a_5274_, lean_object* v_b_5275_, lean_object* v___y_5276_){
_start:
{
lean_object* v_res_5277_; 
v_res_5277_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg(v_upperBound_5271_, v___x_5272_, v_add_5273_, v_a_5274_, v_b_5275_, v___y_5276_);
lean_dec_ref(v_add_5273_);
lean_dec_ref(v___x_5272_);
lean_dec(v_upperBound_5271_);
return v_res_5277_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples(lean_object* v_add_5278_, lean_object* v_a_5279_){
_start:
{
lean_object* v_samples_5280_; lean_object* v_length_5281_; lean_object* v___x_5282_; lean_object* v___x_5283_; lean_object* v___x_5284_; lean_object* v_snd_5285_; lean_object* v___x_5287_; uint8_t v_isShared_5288_; uint8_t v_isSharedCheck_5292_; 
v_samples_5280_ = lean_ctor_get(v_add_5278_, 2);
v_length_5281_ = lean_ctor_get(v_samples_5280_, 5);
v___x_5282_ = lean_unsigned_to_nat(0u);
v___x_5283_ = lean_box(0);
v___x_5284_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg(v_length_5281_, v_samples_5280_, v_add_5278_, v___x_5282_, v___x_5283_, v_a_5279_);
v_snd_5285_ = lean_ctor_get(v___x_5284_, 1);
v_isSharedCheck_5292_ = !lean_is_exclusive(v___x_5284_);
if (v_isSharedCheck_5292_ == 0)
{
lean_object* v_unused_5293_; 
v_unused_5293_ = lean_ctor_get(v___x_5284_, 0);
lean_dec(v_unused_5293_);
v___x_5287_ = v___x_5284_;
v_isShared_5288_ = v_isSharedCheck_5292_;
goto v_resetjp_5286_;
}
else
{
lean_inc(v_snd_5285_);
lean_dec(v___x_5284_);
v___x_5287_ = lean_box(0);
v_isShared_5288_ = v_isSharedCheck_5292_;
goto v_resetjp_5286_;
}
v_resetjp_5286_:
{
lean_object* v___x_5290_; 
if (v_isShared_5288_ == 0)
{
lean_ctor_set(v___x_5287_, 0, v___x_5283_);
v___x_5290_ = v___x_5287_;
goto v_reusejp_5289_;
}
else
{
lean_object* v_reuseFailAlloc_5291_; 
v_reuseFailAlloc_5291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5291_, 0, v___x_5283_);
lean_ctor_set(v_reuseFailAlloc_5291_, 1, v_snd_5285_);
v___x_5290_ = v_reuseFailAlloc_5291_;
goto v_reusejp_5289_;
}
v_reusejp_5289_:
{
return v___x_5290_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples___boxed(lean_object* v_add_5294_, lean_object* v_a_5295_){
_start:
{
lean_object* v_res_5296_; 
v_res_5296_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples(v_add_5294_, v_a_5295_);
lean_dec_ref(v_add_5294_);
return v_res_5296_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0(lean_object* v_upperBound_5297_, lean_object* v___x_5298_, lean_object* v_add_5299_, lean_object* v_inst_5300_, lean_object* v_R_5301_, lean_object* v_a_5302_, lean_object* v_b_5303_, lean_object* v_c_5304_, lean_object* v___y_5305_){
_start:
{
lean_object* v___x_5306_; 
v___x_5306_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___redArg(v_upperBound_5297_, v___x_5298_, v_add_5299_, v_a_5302_, v_b_5303_, v___y_5305_);
return v___x_5306_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0___boxed(lean_object* v_upperBound_5307_, lean_object* v___x_5308_, lean_object* v_add_5309_, lean_object* v_inst_5310_, lean_object* v_R_5311_, lean_object* v_a_5312_, lean_object* v_b_5313_, lean_object* v_c_5314_, lean_object* v___y_5315_){
_start:
{
lean_object* v_res_5316_; 
v_res_5316_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples_spec__0(v_upperBound_5307_, v___x_5308_, v_add_5309_, v_inst_5310_, v_R_5311_, v_a_5312_, v_b_5313_, v_c_5314_, v___y_5315_);
lean_dec_ref(v_add_5309_);
lean_dec_ref(v___x_5308_);
lean_dec(v_upperBound_5307_);
return v_res_5316_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads(lean_object* v_thread_5317_, lean_object* v_add_5318_){
_start:
{
lean_object* v___x_5319_; lean_object* v_snd_5320_; 
v___x_5319_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads_collideSamples(v_add_5318_, v_thread_5317_);
v_snd_5320_ = lean_ctor_get(v___x_5319_, 1);
lean_inc(v_snd_5320_);
lean_dec_ref(v___x_5319_);
return v_snd_5320_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads___boxed(lean_object* v_thread_5321_, lean_object* v_add_5322_){
_start:
{
lean_object* v_res_5323_; 
v_res_5323_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads(v_thread_5321_, v_add_5322_);
lean_dec_ref(v_add_5322_);
return v_res_5323_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_collide_spec__1(size_t v_sz_5324_, size_t v_i_5325_, lean_object* v_bs_5326_){
_start:
{
uint8_t v___x_5327_; 
v___x_5327_ = lean_usize_dec_lt(v_i_5325_, v_sz_5324_);
if (v___x_5327_ == 0)
{
return v_bs_5326_;
}
else
{
lean_object* v_v_5328_; lean_object* v_threads_5329_; lean_object* v___x_5330_; lean_object* v_bs_x27_5331_; size_t v___x_5332_; size_t v___x_5333_; lean_object* v___x_5334_; 
v_v_5328_ = lean_array_uget_borrowed(v_bs_5326_, v_i_5325_);
v_threads_5329_ = lean_ctor_get(v_v_5328_, 2);
lean_inc_ref(v_threads_5329_);
v___x_5330_ = lean_unsigned_to_nat(0u);
v_bs_x27_5331_ = lean_array_uset(v_bs_5326_, v_i_5325_, v___x_5330_);
v___x_5332_ = ((size_t)1ULL);
v___x_5333_ = lean_usize_add(v_i_5325_, v___x_5332_);
v___x_5334_ = lean_array_uset(v_bs_x27_5331_, v_i_5325_, v_threads_5329_);
v_i_5325_ = v___x_5333_;
v_bs_5326_ = v___x_5334_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_collide_spec__1___boxed(lean_object* v_sz_5336_, lean_object* v_i_5337_, lean_object* v_bs_5338_){
_start:
{
size_t v_sz_boxed_5339_; size_t v_i_boxed_5340_; lean_object* v_res_5341_; 
v_sz_boxed_5339_ = lean_unbox_usize(v_sz_5336_);
lean_dec(v_sz_5336_);
v_i_boxed_5340_ = lean_unbox_usize(v_i_5337_);
lean_dec(v_i_5337_);
v_res_5341_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_collide_spec__1(v_sz_boxed_5339_, v_i_boxed_5340_, v_bs_5338_);
return v_res_5341_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__0(lean_object* v_as_5342_, size_t v_i_5343_, size_t v_stop_5344_, lean_object* v_b_5345_){
_start:
{
uint8_t v___x_5346_; 
v___x_5346_ = lean_usize_dec_eq(v_i_5343_, v_stop_5344_);
if (v___x_5346_ == 0)
{
lean_object* v___x_5347_; lean_object* v___x_5348_; size_t v___x_5349_; size_t v___x_5350_; 
v___x_5347_ = lean_array_uget_borrowed(v_as_5342_, v_i_5343_);
v___x_5348_ = l___private_Lean_Util_Profiler_0__Lean_Firefox_collideThreads(v_b_5345_, v___x_5347_);
v___x_5349_ = ((size_t)1ULL);
v___x_5350_ = lean_usize_add(v_i_5343_, v___x_5349_);
v_i_5343_ = v___x_5350_;
v_b_5345_ = v___x_5348_;
goto _start;
}
else
{
return v_b_5345_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__0___boxed(lean_object* v_as_5352_, lean_object* v_i_5353_, lean_object* v_stop_5354_, lean_object* v_b_5355_){
_start:
{
size_t v_i_boxed_5356_; size_t v_stop_boxed_5357_; lean_object* v_res_5358_; 
v_i_boxed_5356_ = lean_unbox_usize(v_i_5353_);
lean_dec(v_i_5353_);
v_stop_boxed_5357_ = lean_unbox_usize(v_stop_5354_);
lean_dec(v_stop_5354_);
v_res_5358_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__0(v_as_5352_, v_i_boxed_5356_, v_stop_boxed_5357_, v_b_5355_);
lean_dec_ref(v_as_5352_);
return v_res_5358_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__2(lean_object* v_as_5359_, size_t v_i_5360_, size_t v_stop_5361_, lean_object* v_b_5362_){
_start:
{
uint8_t v___x_5363_; 
v___x_5363_ = lean_usize_dec_eq(v_i_5360_, v_stop_5361_);
if (v___x_5363_ == 0)
{
lean_object* v___x_5364_; lean_object* v___x_5365_; size_t v___x_5366_; size_t v___x_5367_; 
v___x_5364_ = lean_array_uget_borrowed(v_as_5359_, v_i_5360_);
v___x_5365_ = l_Array_append___redArg(v_b_5362_, v___x_5364_);
v___x_5366_ = ((size_t)1ULL);
v___x_5367_ = lean_usize_add(v_i_5360_, v___x_5366_);
v_i_5360_ = v___x_5367_;
v_b_5362_ = v___x_5365_;
goto _start;
}
else
{
return v_b_5362_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__2___boxed(lean_object* v_as_5369_, lean_object* v_i_5370_, lean_object* v_stop_5371_, lean_object* v_b_5372_){
_start:
{
size_t v_i_boxed_5373_; size_t v_stop_boxed_5374_; lean_object* v_res_5375_; 
v_i_boxed_5373_ = lean_unbox_usize(v_i_5370_);
lean_dec(v_i_5370_);
v_stop_boxed_5374_ = lean_unbox_usize(v_stop_5371_);
lean_dec(v_stop_5371_);
v_res_5375_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__2(v_as_5369_, v_i_boxed_5373_, v_stop_boxed_5374_, v_b_5372_);
lean_dec_ref(v_as_5369_);
return v_res_5375_;
}
}
static lean_object* _init_l_Lean_Firefox_Profile_collide___closed__1(void){
_start:
{
lean_object* v___x_5377_; lean_object* v___x_5378_; 
v___x_5377_ = ((lean_object*)(l_Lean_Firefox_Profile_collide___closed__0));
v___x_5378_ = l_Lean_Firefox_Thread_new(v___x_5377_);
return v___x_5378_;
}
}
static lean_object* _init_l_Lean_Firefox_Profile_collide___closed__2(void){
_start:
{
double v___x_5379_; lean_object* v___x_5380_; lean_object* v___x_5381_; lean_object* v___x_5382_; 
v___x_5379_ = lean_float_of_bits(0ULL);
v___x_5380_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7);
v___x_5381_ = lean_obj_once(&l_Lean_Firefox_Profile_collide___closed__1, &l_Lean_Firefox_Profile_collide___closed__1_once, _init_l_Lean_Firefox_Profile_collide___closed__1);
v___x_5382_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v___x_5382_, 0, v___x_5381_);
lean_ctor_set(v___x_5382_, 1, v___x_5380_);
lean_ctor_set(v___x_5382_, 2, v___x_5380_);
lean_ctor_set(v___x_5382_, 3, v___x_5380_);
lean_ctor_set_float(v___x_5382_, sizeof(void*)*4, v___x_5379_);
return v___x_5382_;
}
}
static lean_object* _init_l_Lean_Firefox_Profile_collide___closed__3(void){
_start:
{
lean_object* v___x_5383_; lean_object* v___x_5384_; lean_object* v___x_5385_; 
v___x_5383_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_export_spec__7___closed__7);
v___x_5384_ = lean_obj_once(&l_Lean_Firefox_Profile_collide___closed__2, &l_Lean_Firefox_Profile_collide___closed__2_once, _init_l_Lean_Firefox_Profile_collide___closed__2);
v___x_5385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5385_, 0, v___x_5384_);
lean_ctor_set(v___x_5385_, 1, v___x_5383_);
return v___x_5385_;
}
}
LEAN_EXPORT lean_object* l_Lean_Firefox_Profile_collide(lean_object* v_ps_5388_){
_start:
{
lean_object* v___x_5389_; lean_object* v___x_5390_; uint8_t v___x_5391_; 
v___x_5389_ = lean_unsigned_to_nat(0u);
v___x_5390_ = lean_array_get_size(v_ps_5388_);
v___x_5391_ = lean_nat_dec_lt(v___x_5389_, v___x_5390_);
if (v___x_5391_ == 0)
{
lean_object* v___x_5392_; 
lean_dec_ref(v_ps_5388_);
v___x_5392_ = lean_box(0);
return v___x_5392_;
}
else
{
lean_object* v___x_5393_; lean_object* v___y_5395_; lean_object* v___x_5412_; lean_object* v___y_5414_; size_t v_sz_5420_; size_t v___x_5421_; lean_object* v___x_5422_; lean_object* v___x_5423_; lean_object* v___x_5424_; uint8_t v___x_5425_; 
v___x_5393_ = lean_array_fget(v_ps_5388_, v___x_5389_);
v___x_5412_ = lean_obj_once(&l_Lean_Firefox_Profile_collide___closed__3, &l_Lean_Firefox_Profile_collide___closed__3_once, _init_l_Lean_Firefox_Profile_collide___closed__3);
v_sz_5420_ = lean_array_size(v_ps_5388_);
v___x_5421_ = ((size_t)0ULL);
v___x_5422_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Firefox_Profile_collide_spec__1(v_sz_5420_, v___x_5421_, v_ps_5388_);
v___x_5423_ = ((lean_object*)(l_Lean_Firefox_Profile_collide___closed__4));
v___x_5424_ = lean_array_get_size(v___x_5422_);
v___x_5425_ = lean_nat_dec_lt(v___x_5389_, v___x_5424_);
if (v___x_5425_ == 0)
{
lean_dec_ref(v___x_5422_);
v___y_5414_ = v___x_5423_;
goto v___jp_5413_;
}
else
{
size_t v___x_5426_; lean_object* v___x_5427_; 
v___x_5426_ = lean_usize_of_nat(v___x_5424_);
v___x_5427_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__2(v___x_5422_, v___x_5421_, v___x_5426_, v___x_5423_);
lean_dec_ref(v___x_5422_);
v___y_5414_ = v___x_5427_;
goto v___jp_5413_;
}
v___jp_5394_:
{
lean_object* v_toThreadWithMaps_5396_; lean_object* v_meta_5397_; lean_object* v_libs_5398_; lean_object* v___x_5400_; uint8_t v_isShared_5401_; uint8_t v_isSharedCheck_5410_; 
v_toThreadWithMaps_5396_ = lean_ctor_get(v___y_5395_, 0);
lean_inc_ref(v_toThreadWithMaps_5396_);
lean_dec_ref(v___y_5395_);
v_meta_5397_ = lean_ctor_get(v___x_5393_, 0);
v_libs_5398_ = lean_ctor_get(v___x_5393_, 1);
v_isSharedCheck_5410_ = !lean_is_exclusive(v___x_5393_);
if (v_isSharedCheck_5410_ == 0)
{
lean_object* v_unused_5411_; 
v_unused_5411_ = lean_ctor_get(v___x_5393_, 2);
lean_dec(v_unused_5411_);
v___x_5400_ = v___x_5393_;
v_isShared_5401_ = v_isSharedCheck_5410_;
goto v_resetjp_5399_;
}
else
{
lean_inc(v_libs_5398_);
lean_inc(v_meta_5397_);
lean_dec(v___x_5393_);
v___x_5400_ = lean_box(0);
v_isShared_5401_ = v_isSharedCheck_5410_;
goto v_resetjp_5399_;
}
v_resetjp_5399_:
{
lean_object* v_toThread_5402_; lean_object* v___x_5403_; lean_object* v___x_5404_; lean_object* v___x_5405_; lean_object* v___x_5407_; 
v_toThread_5402_ = lean_ctor_get(v_toThreadWithMaps_5396_, 0);
lean_inc_ref(v_toThread_5402_);
lean_dec_ref(v_toThreadWithMaps_5396_);
v___x_5403_ = lean_unsigned_to_nat(1u);
v___x_5404_ = lean_mk_empty_array_with_capacity(v___x_5403_);
v___x_5405_ = lean_array_push(v___x_5404_, v_toThread_5402_);
if (v_isShared_5401_ == 0)
{
lean_ctor_set(v___x_5400_, 2, v___x_5405_);
v___x_5407_ = v___x_5400_;
goto v_reusejp_5406_;
}
else
{
lean_object* v_reuseFailAlloc_5409_; 
v_reuseFailAlloc_5409_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5409_, 0, v_meta_5397_);
lean_ctor_set(v_reuseFailAlloc_5409_, 1, v_libs_5398_);
lean_ctor_set(v_reuseFailAlloc_5409_, 2, v___x_5405_);
v___x_5407_ = v_reuseFailAlloc_5409_;
goto v_reusejp_5406_;
}
v_reusejp_5406_:
{
lean_object* v___x_5408_; 
v___x_5408_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5408_, 0, v___x_5407_);
return v___x_5408_;
}
}
}
v___jp_5413_:
{
lean_object* v___x_5415_; uint8_t v___x_5416_; 
v___x_5415_ = lean_array_get_size(v___y_5414_);
v___x_5416_ = lean_nat_dec_lt(v___x_5389_, v___x_5415_);
if (v___x_5416_ == 0)
{
lean_dec_ref(v___y_5414_);
v___y_5395_ = v___x_5412_;
goto v___jp_5394_;
}
else
{
size_t v___x_5417_; size_t v___x_5418_; lean_object* v___x_5419_; 
v___x_5417_ = ((size_t)0ULL);
v___x_5418_ = lean_usize_of_nat(v___x_5415_);
v___x_5419_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Firefox_Profile_collide_spec__0(v___y_5414_, v___x_5417_, v___x_5418_, v___x_5412_);
lean_dec_ref(v___y_5414_);
v___y_5395_ = v___x_5419_;
goto v___jp_5394_;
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
