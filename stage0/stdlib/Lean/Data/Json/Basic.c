// Lean compiler output
// Module: Lean.Data.Json.Basic
// Imports: public import Init.Data.Range public import Init.Data.OfScientific public import Init.Data.Hashable public import Std.Data.TreeMap.Raw.Basic public import Init.Data.Ord.String import Init.Data.Range.Polymorphic.Iterators import Init.Data.Range.Polymorphic.Nat import Init.Data.String.Substring import Init.Data.ToString.Macro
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
uint8_t lean_string_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_string_compare(lean_object*, lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_float_to_string(double);
lean_object* l_Lean_Syntax_decodeScientificLitVal_x3f(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_pow(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint64_t lean_string_hash(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_Substring_Raw_nextn(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_string_utf8_prev(lean_object*, lean_object*);
uint32_t lean_string_utf8_get(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_extract(lean_object*, lean_object*, lean_object*);
lean_object* l_Int_repr(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
double l_Float_ofScientific(lean_object*, uint8_t, lean_object*);
double lean_float_negate(double);
uint8_t lean_float_isnan(double);
uint8_t lean_float_isinf(double);
uint8_t lean_float_beq(double, double);
uint8_t lean_float_decLt(double, double);
double lean_float_of_nat(lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
double lean_float_mul(double, double);
LEAN_EXPORT uint8_t l_Lean_instDecidableEqJsonNumber_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instDecidableEqJsonNumber_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_instDecidableEqJsonNumber(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instDecidableEqJsonNumber___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_instHashableJsonNumber_hash___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instHashableJsonNumber_hash___closed__0;
LEAN_EXPORT uint64_t l_Lean_instHashableJsonNumber_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instHashableJsonNumber_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_instHashableJsonNumber___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instHashableJsonNumber_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instHashableJsonNumber___closed__0 = (const lean_object*)&l_Lean_instHashableJsonNumber___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instHashableJsonNumber = (const lean_object*)&l_Lean_instHashableJsonNumber___closed__0_value;
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_JsonNumber_fromNat_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonNumber_fromNat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonNumber_fromInt(lean_object*);
static const lean_closure_object l_Lean_JsonNumber_instCoeNat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_JsonNumber_fromNat, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_JsonNumber_instCoeNat___closed__0 = (const lean_object*)&l_Lean_JsonNumber_instCoeNat___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_JsonNumber_instCoeNat = (const lean_object*)&l_Lean_JsonNumber_instCoeNat___closed__0_value;
static const lean_closure_object l_Lean_JsonNumber_instCoeInt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_JsonNumber_fromInt, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_JsonNumber_instCoeInt___closed__0 = (const lean_object*)&l_Lean_JsonNumber_instCoeInt___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_JsonNumber_instCoeInt = (const lean_object*)&l_Lean_JsonNumber_instCoeInt___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_JsonNumber_instOfNat(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_countDigits_loop(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_countDigits(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_JsonNumber_normalize_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_JsonNumber_normalize_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_JsonNumber_normalize___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonNumber_normalize___closed__0;
static lean_once_cell_t l_Lean_JsonNumber_normalize___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonNumber_normalize___closed__1;
static lean_once_cell_t l_Lean_JsonNumber_normalize___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonNumber_normalize___closed__2;
static lean_once_cell_t l_Lean_JsonNumber_normalize___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonNumber_normalize___closed__3;
LEAN_EXPORT lean_object* l_Lean_JsonNumber_normalize(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_JsonNumber_normalize_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_JsonNumber_normalize_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_JsonNumber_lt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonNumber_lt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonNumber_ltProp;
LEAN_EXPORT uint8_t l_Lean_JsonNumber_instDecidableLt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonNumber_instDecidableLt___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_JsonNumber_instOrd___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonNumber_instOrd___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_JsonNumber_instOrd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_JsonNumber_instOrd___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_JsonNumber_instOrd___closed__0 = (const lean_object*)&l_Lean_JsonNumber_instOrd___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_JsonNumber_instOrd = (const lean_object*)&l_Lean_JsonNumber_instOrd___closed__0_value;
LEAN_EXPORT lean_object* l_Substring_Raw_takeRightWhileAux___at___00Lean_JsonNumber_toString_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_takeRightWhileAux___at___00Lean_JsonNumber_toString_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_JsonNumber_toString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lean_JsonNumber_toString___closed__0 = (const lean_object*)&l_Lean_JsonNumber_toString___closed__0_value;
static const lean_string_object l_Lean_JsonNumber_toString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "e"};
static const lean_object* l_Lean_JsonNumber_toString___closed__1 = (const lean_object*)&l_Lean_JsonNumber_toString___closed__1_value;
static const lean_string_object l_Lean_JsonNumber_toString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_JsonNumber_toString___closed__2 = (const lean_object*)&l_Lean_JsonNumber_toString___closed__2_value;
static lean_once_cell_t l_Lean_JsonNumber_toString___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonNumber_toString___closed__3;
static const lean_string_object l_Lean_JsonNumber_toString___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "-"};
static const lean_object* l_Lean_JsonNumber_toString___closed__4 = (const lean_object*)&l_Lean_JsonNumber_toString___closed__4_value;
static const lean_string_object l_Lean_JsonNumber_toString___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "0"};
static const lean_object* l_Lean_JsonNumber_toString___closed__5 = (const lean_object*)&l_Lean_JsonNumber_toString___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_JsonNumber_toString(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonNumber_shiftl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonNumber_shiftl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonNumber_shiftr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonNumber_shiftr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_JsonNumber_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_JsonNumber_toString, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_JsonNumber_instToString___closed__0 = (const lean_object*)&l_Lean_JsonNumber_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_JsonNumber_instToString = (const lean_object*)&l_Lean_JsonNumber_instToString___closed__0_value;
static const lean_string_object l_Lean_JsonNumber_instRepr___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⟨"};
static const lean_object* l_Lean_JsonNumber_instRepr___lam__0___closed__0 = (const lean_object*)&l_Lean_JsonNumber_instRepr___lam__0___closed__0_value;
static const lean_string_object l_Lean_JsonNumber_instRepr___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_JsonNumber_instRepr___lam__0___closed__1 = (const lean_object*)&l_Lean_JsonNumber_instRepr___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_JsonNumber_instRepr___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_JsonNumber_instRepr___lam__0___closed__1_value)}};
static const lean_object* l_Lean_JsonNumber_instRepr___lam__0___closed__2 = (const lean_object*)&l_Lean_JsonNumber_instRepr___lam__0___closed__2_value;
static const lean_string_object l_Lean_JsonNumber_instRepr___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⟩"};
static const lean_object* l_Lean_JsonNumber_instRepr___lam__0___closed__3 = (const lean_object*)&l_Lean_JsonNumber_instRepr___lam__0___closed__3_value;
static lean_once_cell_t l_Lean_JsonNumber_instRepr___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonNumber_instRepr___lam__0___closed__4;
static lean_once_cell_t l_Lean_JsonNumber_instRepr___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonNumber_instRepr___lam__0___closed__5;
static const lean_ctor_object l_Lean_JsonNumber_instRepr___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_JsonNumber_instRepr___lam__0___closed__0_value)}};
static const lean_object* l_Lean_JsonNumber_instRepr___lam__0___closed__6 = (const lean_object*)&l_Lean_JsonNumber_instRepr___lam__0___closed__6_value;
static const lean_ctor_object l_Lean_JsonNumber_instRepr___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_JsonNumber_instRepr___lam__0___closed__3_value)}};
static const lean_object* l_Lean_JsonNumber_instRepr___lam__0___closed__7 = (const lean_object*)&l_Lean_JsonNumber_instRepr___lam__0___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_JsonNumber_instRepr___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonNumber_instRepr___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_JsonNumber_instRepr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_JsonNumber_instRepr___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_JsonNumber_instRepr___closed__0 = (const lean_object*)&l_Lean_JsonNumber_instRepr___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_JsonNumber_instRepr = (const lean_object*)&l_Lean_JsonNumber_instRepr___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_JsonNumber_instOfScientific___lam__0(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonNumber_instOfScientific___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_JsonNumber_instOfScientific___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_JsonNumber_instOfScientific___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_JsonNumber_instOfScientific___closed__0 = (const lean_object*)&l_Lean_JsonNumber_instOfScientific___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_JsonNumber_instOfScientific = (const lean_object*)&l_Lean_JsonNumber_instOfScientific___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_JsonNumber_instNeg___lam__0(lean_object*);
static const lean_closure_object l_Lean_JsonNumber_instNeg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_JsonNumber_instNeg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_JsonNumber_instNeg___closed__0 = (const lean_object*)&l_Lean_JsonNumber_instNeg___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_JsonNumber_instNeg = (const lean_object*)&l_Lean_JsonNumber_instNeg___closed__0_value;
static lean_once_cell_t l_Lean_JsonNumber_instInhabited___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonNumber_instInhabited___closed__0;
LEAN_EXPORT lean_object* l_Lean_JsonNumber_instInhabited;
static lean_once_cell_t l_Lean_JsonNumber_toFloat___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_JsonNumber_toFloat___closed__0;
static lean_once_cell_t l_Lean_JsonNumber_toFloat___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_JsonNumber_toFloat___closed__1;
LEAN_EXPORT double l_Lean_JsonNumber_toFloat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_JsonNumber_toFloat___boxed(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21_spec__0(lean_object*);
static const lean_string_object l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Data.Json.Basic"};
static const lean_object* l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21___closed__0 = (const lean_object*)&l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21___closed__0_value;
static const lean_string_object l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 67, .m_capacity = 67, .m_length = 66, .m_data = "_private.Lean.Data.Json.Basic.0.Lean.JsonNumber.fromPositiveFloat!"};
static const lean_object* l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21___closed__1 = (const lean_object*)&l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21___closed__1_value;
static const lean_string_object l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Failed to parse "};
static const lean_object* l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21___closed__2 = (const lean_object*)&l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21(double);
LEAN_EXPORT lean_object* l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21___boxed(lean_object*);
static lean_once_cell_t l_Lean_JsonNumber_fromFloat_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_JsonNumber_fromFloat_x3f___closed__0;
static lean_once_cell_t l_Lean_JsonNumber_fromFloat_x3f___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_JsonNumber_fromFloat_x3f___closed__1;
static lean_once_cell_t l_Lean_JsonNumber_fromFloat_x3f___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_JsonNumber_fromFloat_x3f___closed__2;
static const lean_string_object l_Lean_JsonNumber_fromFloat_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "-Infinity"};
static const lean_object* l_Lean_JsonNumber_fromFloat_x3f___closed__3 = (const lean_object*)&l_Lean_JsonNumber_fromFloat_x3f___closed__3_value;
static const lean_ctor_object l_Lean_JsonNumber_fromFloat_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_JsonNumber_fromFloat_x3f___closed__3_value)}};
static const lean_object* l_Lean_JsonNumber_fromFloat_x3f___closed__4 = (const lean_object*)&l_Lean_JsonNumber_fromFloat_x3f___closed__4_value;
static const lean_string_object l_Lean_JsonNumber_fromFloat_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Infinity"};
static const lean_object* l_Lean_JsonNumber_fromFloat_x3f___closed__5 = (const lean_object*)&l_Lean_JsonNumber_fromFloat_x3f___closed__5_value;
static const lean_ctor_object l_Lean_JsonNumber_fromFloat_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_JsonNumber_fromFloat_x3f___closed__5_value)}};
static const lean_object* l_Lean_JsonNumber_fromFloat_x3f___closed__6 = (const lean_object*)&l_Lean_JsonNumber_fromFloat_x3f___closed__6_value;
static const lean_string_object l_Lean_JsonNumber_fromFloat_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "NaN"};
static const lean_object* l_Lean_JsonNumber_fromFloat_x3f___closed__7 = (const lean_object*)&l_Lean_JsonNumber_fromFloat_x3f___closed__7_value;
static const lean_ctor_object l_Lean_JsonNumber_fromFloat_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_JsonNumber_fromFloat_x3f___closed__7_value)}};
static const lean_object* l_Lean_JsonNumber_fromFloat_x3f___closed__8 = (const lean_object*)&l_Lean_JsonNumber_fromFloat_x3f___closed__8_value;
LEAN_EXPORT lean_object* l_Lean_JsonNumber_fromFloat_x3f(double);
LEAN_EXPORT lean_object* l_Lean_JsonNumber_fromFloat_x3f___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_strLt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_strLt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_null_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_null_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_bool_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_bool_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_num_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_num_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_str_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_str_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_arr_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_arr_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_obj_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_obj_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedJson_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedJson;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__1_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__1_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__2___redArg___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3___closed__0_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3___closed__1_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3___closed__2_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3___closed__2_value)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3___closed__3 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3___closed__3_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Json_instBEq___private__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_instBEq___private__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Json_instBEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Json_instBEq___private__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Json_instBEq___closed__0 = (const lean_object*)&l_Lean_Json_instBEq___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Json_instBEq = (const lean_object*)&l_Lean_Json_instBEq___closed__0_value;
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__0(lean_object*, size_t, size_t, uint64_t);
LEAN_EXPORT uint64_t l___private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27(lean_object*);
LEAN_EXPORT uint64_t l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__1_spec__1(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__1_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27___boxed(lean_object*);
LEAN_EXPORT uint64_t l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__1(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Json_instHashable___private__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_instHashable___private__1___boxed(lean_object*);
static const lean_closure_object l_Lean_Json_instHashable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Json_instHashable___private__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Json_instHashable___closed__0 = (const lean_object*)&l_Lean_Json_instHashable___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Json_instHashable = (const lean_object*)&l_Lean_Json_instHashable___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_mkObj_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_mkObj(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_mkObj___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_mkObj_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_instCoeNat___lam__0(lean_object*);
static const lean_closure_object l_Lean_Json_instCoeNat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Json_instCoeNat___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Json_instCoeNat___closed__0 = (const lean_object*)&l_Lean_Json_instCoeNat___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Json_instCoeNat = (const lean_object*)&l_Lean_Json_instCoeNat___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Json_instCoeInt___lam__0(lean_object*);
static const lean_closure_object l_Lean_Json_instCoeInt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Json_instCoeInt___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Json_instCoeInt___closed__0 = (const lean_object*)&l_Lean_Json_instCoeInt___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Json_instCoeInt = (const lean_object*)&l_Lean_Json_instCoeInt___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Json_instCoeString___lam__0(lean_object*);
static const lean_closure_object l_Lean_Json_instCoeString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Json_instCoeString___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Json_instCoeString___closed__0 = (const lean_object*)&l_Lean_Json_instCoeString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Json_instCoeString = (const lean_object*)&l_Lean_Json_instCoeString___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Json_instCoeBool___lam__0(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Json_instCoeBool___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Json_instCoeBool___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Json_instCoeBool___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Json_instCoeBool___closed__0 = (const lean_object*)&l_Lean_Json_instCoeBool___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Json_instCoeBool = (const lean_object*)&l_Lean_Json_instCoeBool___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Json_instOfNat(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Json_isNull(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_isNull___boxed(lean_object*);
static const lean_string_object l_Lean_Json_getObj_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "object expected"};
static const lean_object* l_Lean_Json_getObj_x3f___closed__0 = (const lean_object*)&l_Lean_Json_getObj_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Json_getObj_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Json_getObj_x3f___closed__0_value)}};
static const lean_object* l_Lean_Json_getObj_x3f___closed__1 = (const lean_object*)&l_Lean_Json_getObj_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Json_getObj_x3f(lean_object*);
static const lean_string_object l_Lean_Json_getArr_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "array expected"};
static const lean_object* l_Lean_Json_getArr_x3f___closed__0 = (const lean_object*)&l_Lean_Json_getArr_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Json_getArr_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Json_getArr_x3f___closed__0_value)}};
static const lean_object* l_Lean_Json_getArr_x3f___closed__1 = (const lean_object*)&l_Lean_Json_getArr_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Json_getArr_x3f(lean_object*);
static const lean_string_object l_Lean_Json_getStr_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "String expected"};
static const lean_object* l_Lean_Json_getStr_x3f___closed__0 = (const lean_object*)&l_Lean_Json_getStr_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Json_getStr_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Json_getStr_x3f___closed__0_value)}};
static const lean_object* l_Lean_Json_getStr_x3f___closed__1 = (const lean_object*)&l_Lean_Json_getStr_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Json_getStr_x3f(lean_object*);
static const lean_string_object l_Lean_Json_getNat_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Natural number expected"};
static const lean_object* l_Lean_Json_getNat_x3f___closed__0 = (const lean_object*)&l_Lean_Json_getNat_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Json_getNat_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Json_getNat_x3f___closed__0_value)}};
static const lean_object* l_Lean_Json_getNat_x3f___closed__1 = (const lean_object*)&l_Lean_Json_getNat_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Json_getNat_x3f(lean_object*);
static const lean_string_object l_Lean_Json_getInt_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Integer expected"};
static const lean_object* l_Lean_Json_getInt_x3f___closed__0 = (const lean_object*)&l_Lean_Json_getInt_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Json_getInt_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Json_getInt_x3f___closed__0_value)}};
static const lean_object* l_Lean_Json_getInt_x3f___closed__1 = (const lean_object*)&l_Lean_Json_getInt_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Json_getInt_x3f(lean_object*);
static const lean_string_object l_Lean_Json_getBool_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Bool expected"};
static const lean_object* l_Lean_Json_getBool_x3f___closed__0 = (const lean_object*)&l_Lean_Json_getBool_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Json_getBool_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Json_getBool_x3f___closed__0_value)}};
static const lean_object* l_Lean_Json_getBool_x3f___closed__1 = (const lean_object*)&l_Lean_Json_getBool_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Json_getBool_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getBool_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_Json_getNum_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "number expected"};
static const lean_object* l_Lean_Json_getNum_x3f___closed__0 = (const lean_object*)&l_Lean_Json_getNum_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Json_getNum_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Json_getNum_x3f___closed__0_value)}};
static const lean_object* l_Lean_Json_getNum_x3f___closed__1 = (const lean_object*)&l_Lean_Json_getNum_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Json_getNum_x3f(lean_object*);
static const lean_string_object l_Lean_Json_getObjVal_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "property not found: "};
static const lean_object* l_Lean_Json_getObjVal_x3f___closed__0 = (const lean_object*)&l_Lean_Json_getObjVal_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Json_getObjVal_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Json_getObj_x3f___closed__0_value)}};
static const lean_object* l_Lean_Json_getObjVal_x3f___closed__1 = (const lean_object*)&l_Lean_Json_getObjVal_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Json_getObjVal_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjVal_x3f___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Json_getArrVal_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "index out of bounds: "};
static const lean_object* l_Lean_Json_getArrVal_x3f___closed__0 = (const lean_object*)&l_Lean_Json_getArrVal_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Json_getArrVal_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Json_getArr_x3f___closed__0_value)}};
static const lean_object* l_Lean_Json_getArrVal_x3f___closed__1 = (const lean_object*)&l_Lean_Json_getArrVal_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Json_getArrVal_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getArrVal_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValD(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValD___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Json_setObjVal_x21_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0_spec__0___redArg(lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.Data.DTreeMap.Internal.Balancing"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DTreeMap.Internal.Impl.balanceL!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "balanceL! input was not balanced"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__2_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__3;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__4;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DTreeMap.Internal.Impl.balanceR!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__5 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__5_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "balanceR! input was not balanced"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__6 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__6_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__7;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__8;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Json_setObjVal_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Json.setObjVal!"};
static const lean_object* l_Lean_Json_setObjVal_x21___closed__0 = (const lean_object*)&l_Lean_Json_setObjVal_x21___closed__0_value;
static const lean_string_object l_Lean_Json_setObjVal_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Json.setObjVal!: not an object: {j}"};
static const lean_object* l_Lean_Json_setObjVal_x21___closed__1 = (const lean_object*)&l_Lean_Json_setObjVal_x21___closed__1_value;
static lean_once_cell_t l_Lean_Json_setObjVal_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Json_setObjVal_x21___closed__2;
LEAN_EXPORT lean_object* l_Lean_Json_setObjVal_x21(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Json_mergeObj_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_mergeObj(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Json_mergeObj_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_Structured_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_Structured_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_Structured_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_Structured_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_Structured_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_Structured_arr_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_Structured_arr_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_Structured_obj_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_Structured_obj_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_instCoeArrayStructured___lam__0(lean_object*);
static const lean_closure_object l_Lean_Json_instCoeArrayStructured___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Json_instCoeArrayStructured___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Json_instCoeArrayStructured___closed__0 = (const lean_object*)&l_Lean_Json_instCoeArrayStructured___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Json_instCoeArrayStructured = (const lean_object*)&l_Lean_Json_instCoeArrayStructured___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Json_instCoeRawStringStructured___lam__0(lean_object*);
static const lean_closure_object l_Lean_Json_instCoeRawStringStructured___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Json_instCoeRawStringStructured___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Json_instCoeRawStringStructured___closed__0 = (const lean_object*)&l_Lean_Json_instCoeRawStringStructured___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Json_instCoeRawStringStructured = (const lean_object*)&l_Lean_Json_instCoeRawStringStructured___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_instDecidableEqJsonNumber_decEq(lean_object* v_x_1_, lean_object* v_x_2_){
_start:
{
lean_object* v_mantissa_3_; lean_object* v_exponent_4_; lean_object* v_mantissa_5_; lean_object* v_exponent_6_; uint8_t v___x_7_; 
v_mantissa_3_ = lean_ctor_get(v_x_1_, 0);
v_exponent_4_ = lean_ctor_get(v_x_1_, 1);
v_mantissa_5_ = lean_ctor_get(v_x_2_, 0);
v_exponent_6_ = lean_ctor_get(v_x_2_, 1);
v___x_7_ = lean_int_dec_eq(v_mantissa_3_, v_mantissa_5_);
if (v___x_7_ == 0)
{
return v___x_7_;
}
else
{
uint8_t v___x_8_; 
v___x_8_ = lean_nat_dec_eq(v_exponent_4_, v_exponent_6_);
return v___x_8_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instDecidableEqJsonNumber_decEq___boxed(lean_object* v_x_9_, lean_object* v_x_10_){
_start:
{
uint8_t v_res_11_; lean_object* v_r_12_; 
v_res_11_ = l_Lean_instDecidableEqJsonNumber_decEq(v_x_9_, v_x_10_);
lean_dec_ref(v_x_10_);
lean_dec_ref(v_x_9_);
v_r_12_ = lean_box(v_res_11_);
return v_r_12_;
}
}
LEAN_EXPORT uint8_t l_Lean_instDecidableEqJsonNumber(lean_object* v_x_13_, lean_object* v_x_14_){
_start:
{
uint8_t v___x_15_; 
v___x_15_ = l_Lean_instDecidableEqJsonNumber_decEq(v_x_13_, v_x_14_);
return v___x_15_;
}
}
LEAN_EXPORT lean_object* l_Lean_instDecidableEqJsonNumber___boxed(lean_object* v_x_16_, lean_object* v_x_17_){
_start:
{
uint8_t v_res_18_; lean_object* v_r_19_; 
v_res_18_ = l_Lean_instDecidableEqJsonNumber(v_x_16_, v_x_17_);
lean_dec_ref(v_x_17_);
lean_dec_ref(v_x_16_);
v_r_19_ = lean_box(v_res_18_);
return v_r_19_;
}
}
static lean_object* _init_l_Lean_instHashableJsonNumber_hash___closed__0(void){
_start:
{
lean_object* v_natZero_20_; lean_object* v_intZero_21_; 
v_natZero_20_ = lean_unsigned_to_nat(0u);
v_intZero_21_ = lean_nat_to_int(v_natZero_20_);
return v_intZero_21_;
}
}
LEAN_EXPORT uint64_t l_Lean_instHashableJsonNumber_hash(lean_object* v_t_22_){
_start:
{
lean_object* v_mantissa_23_; lean_object* v_exponent_24_; uint64_t v___y_26_; lean_object* v_intZero_29_; uint8_t v_isNeg_30_; 
v_mantissa_23_ = lean_ctor_get(v_t_22_, 0);
v_exponent_24_ = lean_ctor_get(v_t_22_, 1);
v_intZero_29_ = lean_obj_once(&l_Lean_instHashableJsonNumber_hash___closed__0, &l_Lean_instHashableJsonNumber_hash___closed__0_once, _init_l_Lean_instHashableJsonNumber_hash___closed__0);
v_isNeg_30_ = lean_int_dec_lt(v_mantissa_23_, v_intZero_29_);
if (v_isNeg_30_ == 0)
{
lean_object* v_a_31_; lean_object* v___x_32_; lean_object* v___x_33_; uint64_t v___x_34_; 
v_a_31_ = lean_nat_abs(v_mantissa_23_);
v___x_32_ = lean_unsigned_to_nat(2u);
v___x_33_ = lean_nat_mul(v___x_32_, v_a_31_);
lean_dec(v_a_31_);
v___x_34_ = lean_uint64_of_nat(v___x_33_);
lean_dec(v___x_33_);
v___y_26_ = v___x_34_;
goto v___jp_25_;
}
else
{
lean_object* v_abs_35_; lean_object* v_one_36_; lean_object* v_a_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; uint64_t v___x_41_; 
v_abs_35_ = lean_nat_abs(v_mantissa_23_);
v_one_36_ = lean_unsigned_to_nat(1u);
v_a_37_ = lean_nat_sub(v_abs_35_, v_one_36_);
lean_dec(v_abs_35_);
v___x_38_ = lean_unsigned_to_nat(2u);
v___x_39_ = lean_nat_mul(v___x_38_, v_a_37_);
lean_dec(v_a_37_);
v___x_40_ = lean_nat_add(v___x_39_, v_one_36_);
lean_dec(v___x_39_);
v___x_41_ = lean_uint64_of_nat(v___x_40_);
lean_dec(v___x_40_);
v___y_26_ = v___x_41_;
goto v___jp_25_;
}
v___jp_25_:
{
uint64_t v___x_27_; uint64_t v___x_28_; 
v___x_27_ = lean_uint64_of_nat(v_exponent_24_);
v___x_28_ = lean_uint64_mix_hash(v___y_26_, v___x_27_);
return v___x_28_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instHashableJsonNumber_hash___boxed(lean_object* v_t_42_){
_start:
{
uint64_t v_res_43_; lean_object* v_r_44_; 
v_res_43_ = l_Lean_instHashableJsonNumber_hash(v_t_42_);
lean_dec_ref(v_t_42_);
v_r_44_ = lean_box_uint64(v_res_43_);
return v_r_44_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_JsonNumber_fromNat_spec__0(lean_object* v_a_47_){
_start:
{
lean_object* v___x_48_; 
v___x_48_ = lean_nat_to_int(v_a_47_);
return v___x_48_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_fromNat(lean_object* v_n_49_){
_start:
{
lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; 
v___x_50_ = lean_nat_to_int(v_n_49_);
v___x_51_ = lean_unsigned_to_nat(0u);
v___x_52_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_52_, 0, v___x_50_);
lean_ctor_set(v___x_52_, 1, v___x_51_);
return v___x_52_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_fromInt(lean_object* v_n_53_){
_start:
{
lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_54_ = lean_unsigned_to_nat(0u);
v___x_55_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_55_, 0, v_n_53_);
lean_ctor_set(v___x_55_, 1, v___x_54_);
return v___x_55_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_instOfNat(lean_object* v_n_60_){
_start:
{
lean_object* v___x_61_; 
v___x_61_ = l_Lean_JsonNumber_fromNat(v_n_60_);
return v___x_61_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_countDigits_loop(lean_object* v_n_62_, lean_object* v_digits_63_){
_start:
{
lean_object* v___x_64_; uint8_t v___x_65_; 
v___x_64_ = lean_unsigned_to_nat(9u);
v___x_65_ = lean_nat_dec_le(v_n_62_, v___x_64_);
if (v___x_65_ == 0)
{
lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; 
v___x_66_ = lean_unsigned_to_nat(10u);
v___x_67_ = lean_nat_div(v_n_62_, v___x_66_);
lean_dec(v_n_62_);
v___x_68_ = lean_unsigned_to_nat(1u);
v___x_69_ = lean_nat_add(v_digits_63_, v___x_68_);
lean_dec(v_digits_63_);
v_n_62_ = v___x_67_;
v_digits_63_ = v___x_69_;
goto _start;
}
else
{
lean_dec(v_n_62_);
return v_digits_63_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_countDigits(lean_object* v_n_71_){
_start:
{
lean_object* v___x_72_; lean_object* v___x_73_; 
v___x_72_ = lean_unsigned_to_nat(1u);
v___x_73_ = l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_countDigits_loop(v_n_71_, v___x_72_);
return v___x_73_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_JsonNumber_normalize_spec__0___redArg(lean_object* v_upperBound_74_, lean_object* v_a_75_, lean_object* v_b_76_){
_start:
{
uint8_t v___x_77_; 
v___x_77_ = lean_nat_dec_lt(v_a_75_, v_upperBound_74_);
if (v___x_77_ == 0)
{
lean_dec(v_a_75_);
return v_b_76_;
}
else
{
lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; uint8_t v___x_81_; 
v___x_78_ = lean_unsigned_to_nat(0u);
v___x_79_ = lean_unsigned_to_nat(10u);
v___x_80_ = lean_nat_mod(v_b_76_, v___x_79_);
v___x_81_ = lean_nat_dec_eq(v___x_80_, v___x_78_);
lean_dec(v___x_80_);
if (v___x_81_ == 0)
{
lean_dec(v_a_75_);
return v_b_76_;
}
else
{
lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; 
v___x_82_ = lean_nat_div(v_b_76_, v___x_79_);
lean_dec(v_b_76_);
v___x_83_ = lean_unsigned_to_nat(1u);
v___x_84_ = lean_nat_add(v_a_75_, v___x_83_);
lean_dec(v_a_75_);
v_a_75_ = v___x_84_;
v_b_76_ = v___x_82_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_JsonNumber_normalize_spec__0___redArg___boxed(lean_object* v_upperBound_86_, lean_object* v_a_87_, lean_object* v_b_88_){
_start:
{
lean_object* v_res_89_; 
v_res_89_ = l_WellFounded_opaqueFix_u2083___at___00Lean_JsonNumber_normalize_spec__0___redArg(v_upperBound_86_, v_a_87_, v_b_88_);
lean_dec(v_upperBound_86_);
return v_res_89_;
}
}
static lean_object* _init_l_Lean_JsonNumber_normalize___closed__0(void){
_start:
{
lean_object* v___x_90_; lean_object* v___x_91_; 
v___x_90_ = lean_unsigned_to_nat(1u);
v___x_91_ = lean_nat_to_int(v___x_90_);
return v___x_91_;
}
}
static lean_object* _init_l_Lean_JsonNumber_normalize___closed__1(void){
_start:
{
lean_object* v___x_92_; lean_object* v___x_93_; 
v___x_92_ = lean_obj_once(&l_Lean_JsonNumber_normalize___closed__0, &l_Lean_JsonNumber_normalize___closed__0_once, _init_l_Lean_JsonNumber_normalize___closed__0);
v___x_93_ = lean_int_neg(v___x_92_);
return v___x_93_;
}
}
static lean_object* _init_l_Lean_JsonNumber_normalize___closed__2(void){
_start:
{
lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; 
v___x_94_ = lean_obj_once(&l_Lean_instHashableJsonNumber_hash___closed__0, &l_Lean_instHashableJsonNumber_hash___closed__0_once, _init_l_Lean_instHashableJsonNumber_hash___closed__0);
v___x_95_ = lean_unsigned_to_nat(0u);
v___x_96_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_96_, 0, v___x_95_);
lean_ctor_set(v___x_96_, 1, v___x_94_);
return v___x_96_;
}
}
static lean_object* _init_l_Lean_JsonNumber_normalize___closed__3(void){
_start:
{
lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_97_ = lean_obj_once(&l_Lean_JsonNumber_normalize___closed__2, &l_Lean_JsonNumber_normalize___closed__2_once, _init_l_Lean_JsonNumber_normalize___closed__2);
v___x_98_ = lean_obj_once(&l_Lean_instHashableJsonNumber_hash___closed__0, &l_Lean_instHashableJsonNumber_hash___closed__0_once, _init_l_Lean_instHashableJsonNumber_hash___closed__0);
v___x_99_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_99_, 0, v___x_98_);
lean_ctor_set(v___x_99_, 1, v___x_97_);
return v___x_99_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_normalize(lean_object* v_x_100_){
_start:
{
lean_object* v_mantissa_101_; lean_object* v_exponent_102_; lean_object* v___x_104_; uint8_t v_isShared_105_; uint8_t v_isSharedCheck_126_; 
v_mantissa_101_ = lean_ctor_get(v_x_100_, 0);
v_exponent_102_ = lean_ctor_get(v_x_100_, 1);
v_isSharedCheck_126_ = !lean_is_exclusive(v_x_100_);
if (v_isSharedCheck_126_ == 0)
{
v___x_104_ = v_x_100_;
v_isShared_105_ = v_isSharedCheck_126_;
goto v_resetjp_103_;
}
else
{
lean_inc(v_exponent_102_);
lean_inc(v_mantissa_101_);
lean_dec(v_x_100_);
v___x_104_ = lean_box(0);
v_isShared_105_ = v_isSharedCheck_126_;
goto v_resetjp_103_;
}
v_resetjp_103_:
{
lean_object* v___x_106_; lean_object* v___y_108_; lean_object* v___x_120_; uint8_t v___x_121_; 
v___x_106_ = lean_unsigned_to_nat(0u);
v___x_120_ = lean_obj_once(&l_Lean_instHashableJsonNumber_hash___closed__0, &l_Lean_instHashableJsonNumber_hash___closed__0_once, _init_l_Lean_instHashableJsonNumber_hash___closed__0);
v___x_121_ = lean_int_dec_eq(v_mantissa_101_, v___x_120_);
if (v___x_121_ == 0)
{
uint8_t v___x_122_; 
v___x_122_ = lean_int_dec_lt(v___x_120_, v_mantissa_101_);
if (v___x_122_ == 0)
{
lean_object* v___x_123_; 
v___x_123_ = lean_obj_once(&l_Lean_JsonNumber_normalize___closed__1, &l_Lean_JsonNumber_normalize___closed__1_once, _init_l_Lean_JsonNumber_normalize___closed__1);
v___y_108_ = v___x_123_;
goto v___jp_107_;
}
else
{
lean_object* v___x_124_; 
v___x_124_ = lean_obj_once(&l_Lean_JsonNumber_normalize___closed__0, &l_Lean_JsonNumber_normalize___closed__0_once, _init_l_Lean_JsonNumber_normalize___closed__0);
v___y_108_ = v___x_124_;
goto v___jp_107_;
}
}
else
{
lean_object* v___x_125_; 
lean_del_object(v___x_104_);
lean_dec(v_exponent_102_);
lean_dec(v_mantissa_101_);
v___x_125_ = lean_obj_once(&l_Lean_JsonNumber_normalize___closed__3, &l_Lean_JsonNumber_normalize___closed__3_once, _init_l_Lean_JsonNumber_normalize___closed__3);
return v___x_125_;
}
v___jp_107_:
{
lean_object* v_mAbs_109_; lean_object* v_nDigits_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_117_; 
v_mAbs_109_ = lean_nat_abs(v_mantissa_101_);
lean_dec(v_mantissa_101_);
lean_inc(v_mAbs_109_);
v_nDigits_110_ = l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_countDigits(v_mAbs_109_);
v___x_111_ = l_WellFounded_opaqueFix_u2083___at___00Lean_JsonNumber_normalize_spec__0___redArg(v_nDigits_110_, v___x_106_, v_mAbs_109_);
v___x_112_ = lean_nat_to_int(v_exponent_102_);
v___x_113_ = lean_int_neg(v___x_112_);
lean_dec(v___x_112_);
v___x_114_ = lean_nat_to_int(v_nDigits_110_);
v___x_115_ = lean_int_add(v___x_113_, v___x_114_);
lean_dec(v___x_114_);
lean_dec(v___x_113_);
if (v_isShared_105_ == 0)
{
lean_ctor_set(v___x_104_, 1, v___x_115_);
lean_ctor_set(v___x_104_, 0, v___x_111_);
v___x_117_ = v___x_104_;
goto v_reusejp_116_;
}
else
{
lean_object* v_reuseFailAlloc_119_; 
v_reuseFailAlloc_119_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_119_, 0, v___x_111_);
lean_ctor_set(v_reuseFailAlloc_119_, 1, v___x_115_);
v___x_117_ = v_reuseFailAlloc_119_;
goto v_reusejp_116_;
}
v_reusejp_116_:
{
lean_object* v___x_118_; 
lean_inc(v___y_108_);
v___x_118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_118_, 0, v___y_108_);
lean_ctor_set(v___x_118_, 1, v___x_117_);
return v___x_118_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_JsonNumber_normalize_spec__0(lean_object* v_upperBound_127_, lean_object* v_inst_128_, lean_object* v_R_129_, lean_object* v_a_130_, lean_object* v_b_131_, lean_object* v_c_132_){
_start:
{
lean_object* v___x_133_; 
v___x_133_ = l_WellFounded_opaqueFix_u2083___at___00Lean_JsonNumber_normalize_spec__0___redArg(v_upperBound_127_, v_a_130_, v_b_131_);
return v___x_133_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_JsonNumber_normalize_spec__0___boxed(lean_object* v_upperBound_134_, lean_object* v_inst_135_, lean_object* v_R_136_, lean_object* v_a_137_, lean_object* v_b_138_, lean_object* v_c_139_){
_start:
{
lean_object* v_res_140_; 
v_res_140_ = l_WellFounded_opaqueFix_u2083___at___00Lean_JsonNumber_normalize_spec__0(v_upperBound_134_, v_inst_135_, v_R_136_, v_a_137_, v_b_138_, v_c_139_);
lean_dec(v_upperBound_134_);
return v_res_140_;
}
}
LEAN_EXPORT uint8_t l_Lean_JsonNumber_lt(lean_object* v_a_141_, lean_object* v_b_142_){
_start:
{
lean_object* v_fst_144_; lean_object* v_snd_145_; lean_object* v___x_165_; lean_object* v_fst_166_; lean_object* v_snd_167_; lean_object* v___x_168_; lean_object* v_fst_169_; lean_object* v_snd_170_; uint8_t v___x_171_; 
v___x_165_ = l_Lean_JsonNumber_normalize(v_a_141_);
v_fst_166_ = lean_ctor_get(v___x_165_, 0);
lean_inc(v_fst_166_);
v_snd_167_ = lean_ctor_get(v___x_165_, 1);
lean_inc(v_snd_167_);
lean_dec_ref(v___x_165_);
v___x_168_ = l_Lean_JsonNumber_normalize(v_b_142_);
v_fst_169_ = lean_ctor_get(v___x_168_, 0);
lean_inc(v_fst_169_);
v_snd_170_ = lean_ctor_get(v___x_168_, 1);
lean_inc(v_snd_170_);
lean_dec_ref(v___x_168_);
v___x_171_ = lean_int_dec_eq(v_fst_166_, v_fst_169_);
if (v___x_171_ == 0)
{
uint8_t v___x_172_; 
lean_dec(v_snd_170_);
lean_dec(v_snd_167_);
v___x_172_ = lean_int_dec_lt(v_fst_166_, v_fst_169_);
lean_dec(v_fst_169_);
lean_dec(v_fst_166_);
return v___x_172_;
}
else
{
lean_object* v___x_173_; uint8_t v___x_174_; 
lean_dec(v_fst_169_);
v___x_173_ = lean_obj_once(&l_Lean_instHashableJsonNumber_hash___closed__0, &l_Lean_instHashableJsonNumber_hash___closed__0_once, _init_l_Lean_instHashableJsonNumber_hash___closed__0);
v___x_174_ = lean_int_dec_eq(v_fst_166_, v___x_173_);
if (v___x_174_ == 0)
{
lean_object* v___x_175_; uint8_t v___x_176_; 
v___x_175_ = lean_obj_once(&l_Lean_JsonNumber_normalize___closed__1, &l_Lean_JsonNumber_normalize___closed__1_once, _init_l_Lean_JsonNumber_normalize___closed__1);
v___x_176_ = lean_int_dec_eq(v_fst_166_, v___x_175_);
lean_dec(v_fst_166_);
if (v___x_176_ == 0)
{
v_fst_144_ = v_snd_167_;
v_snd_145_ = v_snd_170_;
goto v___jp_143_;
}
else
{
v_fst_144_ = v_snd_170_;
v_snd_145_ = v_snd_167_;
goto v___jp_143_;
}
}
else
{
uint8_t v___x_177_; 
lean_dec(v_snd_170_);
lean_dec(v_snd_167_);
lean_dec(v_fst_166_);
v___x_177_ = 0;
return v___x_177_;
}
}
v___jp_143_:
{
lean_object* v_fst_146_; lean_object* v_snd_147_; lean_object* v_fst_148_; lean_object* v_snd_149_; uint8_t v___x_150_; 
v_fst_146_ = lean_ctor_get(v_fst_144_, 0);
lean_inc(v_fst_146_);
v_snd_147_ = lean_ctor_get(v_fst_144_, 1);
lean_inc(v_snd_147_);
lean_dec_ref(v_fst_144_);
v_fst_148_ = lean_ctor_get(v_snd_145_, 0);
lean_inc(v_fst_148_);
v_snd_149_ = lean_ctor_get(v_snd_145_, 1);
lean_inc(v_snd_149_);
lean_dec_ref(v_snd_145_);
v___x_150_ = lean_int_dec_lt(v_snd_147_, v_snd_149_);
if (v___x_150_ == 0)
{
uint8_t v___x_151_; 
v___x_151_ = lean_int_dec_lt(v_snd_149_, v_snd_147_);
lean_dec(v_snd_147_);
lean_dec(v_snd_149_);
if (v___x_151_ == 0)
{
lean_object* v_amDigits_152_; lean_object* v_bmDigits_153_; uint8_t v___x_154_; 
lean_inc(v_fst_146_);
v_amDigits_152_ = l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_countDigits(v_fst_146_);
lean_inc(v_fst_148_);
v_bmDigits_153_ = l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_countDigits(v_fst_148_);
v___x_154_ = lean_nat_dec_lt(v_amDigits_152_, v_bmDigits_153_);
if (v___x_154_ == 0)
{
lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; uint8_t v___x_159_; 
v___x_155_ = lean_unsigned_to_nat(10u);
v___x_156_ = lean_nat_sub(v_amDigits_152_, v_bmDigits_153_);
lean_dec(v_bmDigits_153_);
lean_dec(v_amDigits_152_);
v___x_157_ = lean_nat_pow(v___x_155_, v___x_156_);
lean_dec(v___x_156_);
v___x_158_ = lean_nat_mul(v_fst_148_, v___x_157_);
lean_dec(v___x_157_);
lean_dec(v_fst_148_);
v___x_159_ = lean_nat_dec_lt(v_fst_146_, v___x_158_);
lean_dec(v___x_158_);
lean_dec(v_fst_146_);
return v___x_159_;
}
else
{
lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; uint8_t v___x_164_; 
v___x_160_ = lean_unsigned_to_nat(10u);
v___x_161_ = lean_nat_sub(v_bmDigits_153_, v_amDigits_152_);
lean_dec(v_amDigits_152_);
lean_dec(v_bmDigits_153_);
v___x_162_ = lean_nat_pow(v___x_160_, v___x_161_);
lean_dec(v___x_161_);
v___x_163_ = lean_nat_mul(v_fst_146_, v___x_162_);
lean_dec(v___x_162_);
lean_dec(v_fst_146_);
v___x_164_ = lean_nat_dec_lt(v___x_163_, v_fst_148_);
lean_dec(v_fst_148_);
lean_dec(v___x_163_);
return v___x_164_;
}
}
else
{
lean_dec(v_fst_148_);
lean_dec(v_fst_146_);
return v___x_150_;
}
}
else
{
lean_dec(v_snd_149_);
lean_dec(v_fst_148_);
lean_dec(v_snd_147_);
lean_dec(v_fst_146_);
return v___x_150_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_lt___boxed(lean_object* v_a_178_, lean_object* v_b_179_){
_start:
{
uint8_t v_res_180_; lean_object* v_r_181_; 
v_res_180_ = l_Lean_JsonNumber_lt(v_a_178_, v_b_179_);
v_r_181_ = lean_box(v_res_180_);
return v_r_181_;
}
}
static lean_object* _init_l_Lean_JsonNumber_ltProp(void){
_start:
{
lean_object* v___x_182_; 
v___x_182_ = lean_box(0);
return v___x_182_;
}
}
LEAN_EXPORT uint8_t l_Lean_JsonNumber_instDecidableLt(lean_object* v_a_183_, lean_object* v_b_184_){
_start:
{
uint8_t v___x_185_; 
v___x_185_ = l_Lean_JsonNumber_lt(v_a_183_, v_b_184_);
return v___x_185_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_instDecidableLt___boxed(lean_object* v_a_186_, lean_object* v_b_187_){
_start:
{
uint8_t v_res_188_; lean_object* v_r_189_; 
v_res_188_ = l_Lean_JsonNumber_instDecidableLt(v_a_186_, v_b_187_);
v_r_189_ = lean_box(v_res_188_);
return v_r_189_;
}
}
LEAN_EXPORT uint8_t l_Lean_JsonNumber_instOrd___lam__0(lean_object* v_x_190_, lean_object* v_y_191_){
_start:
{
uint8_t v___x_192_; 
lean_inc_ref(v_y_191_);
lean_inc_ref(v_x_190_);
v___x_192_ = l_Lean_JsonNumber_lt(v_x_190_, v_y_191_);
if (v___x_192_ == 0)
{
uint8_t v___x_193_; 
v___x_193_ = l_Lean_JsonNumber_lt(v_y_191_, v_x_190_);
if (v___x_193_ == 0)
{
uint8_t v___x_194_; 
v___x_194_ = 1;
return v___x_194_;
}
else
{
uint8_t v___x_195_; 
v___x_195_ = 2;
return v___x_195_;
}
}
else
{
uint8_t v___x_196_; 
lean_dec_ref(v_y_191_);
lean_dec_ref(v_x_190_);
v___x_196_ = 0;
return v___x_196_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_instOrd___lam__0___boxed(lean_object* v_x_197_, lean_object* v_y_198_){
_start:
{
uint8_t v_res_199_; lean_object* v_r_200_; 
v_res_199_ = l_Lean_JsonNumber_instOrd___lam__0(v_x_197_, v_y_198_);
v_r_200_ = lean_box(v_res_199_);
return v_r_200_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_takeRightWhileAux___at___00Lean_JsonNumber_toString_spec__0(lean_object* v_s_203_, lean_object* v_begPos_204_, lean_object* v_i_205_){
_start:
{
lean_object* v___x_206_; lean_object* v___x_207_; uint8_t v___x_208_; 
v___x_206_ = lean_unsigned_to_nat(1u);
v___x_207_ = lean_nat_add(v_begPos_204_, v___x_206_);
v___x_208_ = lean_nat_dec_le(v___x_207_, v_i_205_);
lean_dec(v___x_207_);
if (v___x_208_ == 0)
{
return v_i_205_;
}
else
{
lean_object* v_i_x27_209_; uint32_t v_c_210_; uint32_t v___x_211_; uint8_t v___x_212_; 
v_i_x27_209_ = lean_string_utf8_prev(v_s_203_, v_i_205_);
v_c_210_ = lean_string_utf8_get(v_s_203_, v_i_x27_209_);
v___x_211_ = 48;
v___x_212_ = lean_uint32_dec_eq(v_c_210_, v___x_211_);
if (v___x_212_ == 0)
{
lean_dec(v_i_x27_209_);
return v_i_205_;
}
else
{
lean_dec(v_i_205_);
v_i_205_ = v_i_x27_209_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_takeRightWhileAux___at___00Lean_JsonNumber_toString_spec__0___boxed(lean_object* v_s_214_, lean_object* v_begPos_215_, lean_object* v_i_216_){
_start:
{
lean_object* v_res_217_; 
v_res_217_ = l_Substring_Raw_takeRightWhileAux___at___00Lean_JsonNumber_toString_spec__0(v_s_214_, v_begPos_215_, v_i_216_);
lean_dec(v_begPos_215_);
lean_dec_ref(v_s_214_);
return v_res_217_;
}
}
static lean_object* _init_l_Lean_JsonNumber_toString___closed__3(void){
_start:
{
lean_object* v___x_221_; lean_object* v___x_222_; 
v___x_221_ = lean_unsigned_to_nat(9u);
v___x_222_ = lean_nat_to_int(v___x_221_);
return v___x_222_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_toString(lean_object* v_x_225_){
_start:
{
lean_object* v___y_227_; lean_object* v___y_228_; lean_object* v___y_229_; lean_object* v___y_230_; lean_object* v_mantissa_236_; lean_object* v_exponent_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___y_241_; lean_object* v___y_242_; lean_object* v___y_243_; lean_object* v___y_244_; lean_object* v___y_245_; lean_object* v___y_260_; lean_object* v___y_261_; lean_object* v___y_262_; lean_object* v___y_274_; uint8_t v___x_283_; 
v_mantissa_236_ = lean_ctor_get(v_x_225_, 0);
lean_inc(v_mantissa_236_);
v_exponent_237_ = lean_ctor_get(v_x_225_, 1);
lean_inc(v_exponent_237_);
lean_dec_ref(v_x_225_);
v___x_238_ = lean_unsigned_to_nat(0u);
v___x_239_ = lean_obj_once(&l_Lean_instHashableJsonNumber_hash___closed__0, &l_Lean_instHashableJsonNumber_hash___closed__0_once, _init_l_Lean_instHashableJsonNumber_hash___closed__0);
v___x_283_ = lean_int_dec_eq(v_mantissa_236_, v___x_239_);
if (v___x_283_ == 0)
{
uint8_t v___x_284_; 
v___x_284_ = lean_nat_dec_eq(v_exponent_237_, v___x_238_);
if (v___x_284_ == 0)
{
uint8_t v___x_285_; 
v___x_285_ = lean_int_dec_le(v___x_239_, v_mantissa_236_);
if (v___x_285_ == 0)
{
lean_object* v___x_286_; 
v___x_286_ = ((lean_object*)(l_Lean_JsonNumber_toString___closed__4));
v___y_274_ = v___x_286_;
goto v___jp_273_;
}
else
{
lean_object* v___x_287_; 
v___x_287_ = ((lean_object*)(l_Lean_JsonNumber_toString___closed__2));
v___y_274_ = v___x_287_;
goto v___jp_273_;
}
}
else
{
lean_object* v___x_288_; 
lean_dec(v_exponent_237_);
v___x_288_ = l_Int_repr(v_mantissa_236_);
lean_dec(v_mantissa_236_);
return v___x_288_;
}
}
else
{
lean_object* v___x_289_; 
lean_dec(v_exponent_237_);
lean_dec(v_mantissa_236_);
v___x_289_ = ((lean_object*)(l_Lean_JsonNumber_toString___closed__5));
return v___x_289_;
}
v___jp_226_:
{
lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; 
lean_inc_ref(v___y_227_);
v___x_231_ = lean_string_append(v___y_227_, v___y_229_);
lean_dec_ref(v___y_229_);
v___x_232_ = ((lean_object*)(l_Lean_JsonNumber_toString___closed__0));
v___x_233_ = lean_string_append(v___x_231_, v___x_232_);
v___x_234_ = lean_string_append(v___x_233_, v___y_228_);
lean_dec_ref(v___y_228_);
v___x_235_ = lean_string_append(v___x_234_, v___y_230_);
lean_dec_ref(v___y_230_);
return v___x_235_;
}
v___jp_240_:
{
lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v_e_252_; lean_object* v_right_253_; uint8_t v___x_254_; 
v___x_246_ = lean_nat_add(v___y_245_, v___y_244_);
lean_dec(v___y_244_);
lean_dec(v___y_245_);
v___x_247_ = l_Nat_reprFast(v___x_246_);
lean_dec(v___x_246_);
v___x_248_ = lean_string_utf8_byte_size(v___x_247_);
lean_inc_ref(v___x_247_);
v___x_249_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_249_, 0, v___x_247_);
lean_ctor_set(v___x_249_, 1, v___x_238_);
lean_ctor_set(v___x_249_, 2, v___x_248_);
v___x_250_ = lean_unsigned_to_nat(1u);
v___x_251_ = l_Substring_Raw_nextn(v___x_249_, v___x_250_, v___x_238_);
lean_dec_ref_known(v___x_249_, 3);
v_e_252_ = l_Substring_Raw_takeRightWhileAux___at___00Lean_JsonNumber_toString_spec__0(v___x_247_, v___x_251_, v___x_248_);
v_right_253_ = lean_string_utf8_extract(v___x_247_, v___x_251_, v_e_252_);
lean_dec(v_e_252_);
lean_dec(v___x_251_);
lean_dec_ref(v___x_247_);
v___x_254_ = lean_int_dec_eq(v___y_242_, v___x_239_);
if (v___x_254_ == 0)
{
lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; 
v___x_255_ = ((lean_object*)(l_Lean_JsonNumber_toString___closed__1));
v___x_256_ = l_Int_repr(v___y_242_);
lean_dec(v___y_242_);
v___x_257_ = lean_string_append(v___x_255_, v___x_256_);
lean_dec_ref(v___x_256_);
v___y_227_ = v___y_241_;
v___y_228_ = v_right_253_;
v___y_229_ = v___y_243_;
v___y_230_ = v___x_257_;
goto v___jp_226_;
}
else
{
lean_object* v___x_258_; 
lean_dec(v___y_242_);
v___x_258_ = ((lean_object*)(l_Lean_JsonNumber_toString___closed__2));
v___y_227_ = v___y_241_;
v___y_228_ = v_right_253_;
v___y_229_ = v___y_243_;
v___y_230_ = v___x_258_;
goto v___jp_226_;
}
}
v___jp_259_:
{
lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v_e_x27_266_; lean_object* v___x_267_; lean_object* v_left_268_; lean_object* v___x_269_; uint8_t v___x_270_; 
v___x_263_ = lean_unsigned_to_nat(10u);
v___x_264_ = lean_nat_abs(v___y_262_);
v___x_265_ = lean_nat_sub(v_exponent_237_, v___x_264_);
lean_dec(v___x_264_);
lean_dec(v_exponent_237_);
v_e_x27_266_ = lean_nat_pow(v___x_263_, v___x_265_);
lean_dec(v___x_265_);
v___x_267_ = lean_nat_div(v___y_261_, v_e_x27_266_);
v_left_268_ = l_Nat_reprFast(v___x_267_);
lean_dec(v___x_267_);
v___x_269_ = lean_nat_mod(v___y_261_, v_e_x27_266_);
lean_dec(v___y_261_);
v___x_270_ = lean_nat_dec_eq(v___x_269_, v___x_238_);
if (v___x_270_ == 0)
{
v___y_241_ = v___y_260_;
v___y_242_ = v___y_262_;
v___y_243_ = v_left_268_;
v___y_244_ = v___x_269_;
v___y_245_ = v_e_x27_266_;
goto v___jp_240_;
}
else
{
uint8_t v___x_271_; 
v___x_271_ = lean_int_dec_eq(v___y_262_, v___x_239_);
if (v___x_271_ == 0)
{
v___y_241_ = v___y_260_;
v___y_242_ = v___y_262_;
v___y_243_ = v_left_268_;
v___y_244_ = v___x_269_;
v___y_245_ = v_e_x27_266_;
goto v___jp_240_;
}
else
{
lean_object* v___x_272_; 
lean_dec(v___x_269_);
lean_dec(v_e_x27_266_);
lean_dec(v___y_262_);
lean_inc_ref(v___y_260_);
v___x_272_ = lean_string_append(v___y_260_, v_left_268_);
lean_dec_ref(v_left_268_);
return v___x_272_;
}
}
}
v___jp_273_:
{
lean_object* v_m_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v_exp_281_; uint8_t v___x_282_; 
v_m_275_ = lean_nat_abs(v_mantissa_236_);
lean_dec(v_mantissa_236_);
v___x_276_ = lean_obj_once(&l_Lean_JsonNumber_toString___closed__3, &l_Lean_JsonNumber_toString___closed__3_once, _init_l_Lean_JsonNumber_toString___closed__3);
lean_inc(v_m_275_);
v___x_277_ = l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_countDigits(v_m_275_);
v___x_278_ = lean_nat_to_int(v___x_277_);
v___x_279_ = lean_int_add(v___x_276_, v___x_278_);
lean_dec(v___x_278_);
lean_inc(v_exponent_237_);
v___x_280_ = lean_nat_to_int(v_exponent_237_);
v_exp_281_ = lean_int_sub(v___x_279_, v___x_280_);
lean_dec(v___x_280_);
lean_dec(v___x_279_);
v___x_282_ = lean_int_dec_lt(v_exp_281_, v___x_239_);
if (v___x_282_ == 0)
{
lean_dec(v_exp_281_);
v___y_260_ = v___y_274_;
v___y_261_ = v_m_275_;
v___y_262_ = v___x_239_;
goto v___jp_259_;
}
else
{
v___y_260_ = v___y_274_;
v___y_261_ = v_m_275_;
v___y_262_ = v_exp_281_;
goto v___jp_259_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_shiftl(lean_object* v_x_290_, lean_object* v_x_291_){
_start:
{
lean_object* v_mantissa_292_; lean_object* v_exponent_293_; lean_object* v___x_295_; uint8_t v_isShared_296_; uint8_t v_isSharedCheck_306_; 
v_mantissa_292_ = lean_ctor_get(v_x_290_, 0);
v_exponent_293_ = lean_ctor_get(v_x_290_, 1);
v_isSharedCheck_306_ = !lean_is_exclusive(v_x_290_);
if (v_isSharedCheck_306_ == 0)
{
v___x_295_ = v_x_290_;
v_isShared_296_ = v_isSharedCheck_306_;
goto v_resetjp_294_;
}
else
{
lean_inc(v_exponent_293_);
lean_inc(v_mantissa_292_);
lean_dec(v_x_290_);
v___x_295_ = lean_box(0);
v_isShared_296_ = v_isSharedCheck_306_;
goto v_resetjp_294_;
}
v_resetjp_294_:
{
lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_304_; 
v___x_297_ = lean_unsigned_to_nat(10u);
v___x_298_ = lean_nat_sub(v_x_291_, v_exponent_293_);
v___x_299_ = lean_nat_pow(v___x_297_, v___x_298_);
lean_dec(v___x_298_);
v___x_300_ = lean_nat_to_int(v___x_299_);
v___x_301_ = lean_int_mul(v_mantissa_292_, v___x_300_);
lean_dec(v___x_300_);
lean_dec(v_mantissa_292_);
v___x_302_ = lean_nat_sub(v_exponent_293_, v_x_291_);
lean_dec(v_exponent_293_);
if (v_isShared_296_ == 0)
{
lean_ctor_set(v___x_295_, 1, v___x_302_);
lean_ctor_set(v___x_295_, 0, v___x_301_);
v___x_304_ = v___x_295_;
goto v_reusejp_303_;
}
else
{
lean_object* v_reuseFailAlloc_305_; 
v_reuseFailAlloc_305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_305_, 0, v___x_301_);
lean_ctor_set(v_reuseFailAlloc_305_, 1, v___x_302_);
v___x_304_ = v_reuseFailAlloc_305_;
goto v_reusejp_303_;
}
v_reusejp_303_:
{
return v___x_304_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_shiftl___boxed(lean_object* v_x_307_, lean_object* v_x_308_){
_start:
{
lean_object* v_res_309_; 
v_res_309_ = l_Lean_JsonNumber_shiftl(v_x_307_, v_x_308_);
lean_dec(v_x_308_);
return v_res_309_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_shiftr(lean_object* v_x_310_, lean_object* v_x_311_){
_start:
{
lean_object* v_mantissa_312_; lean_object* v_exponent_313_; lean_object* v___x_315_; uint8_t v_isShared_316_; uint8_t v_isSharedCheck_321_; 
v_mantissa_312_ = lean_ctor_get(v_x_310_, 0);
v_exponent_313_ = lean_ctor_get(v_x_310_, 1);
v_isSharedCheck_321_ = !lean_is_exclusive(v_x_310_);
if (v_isSharedCheck_321_ == 0)
{
v___x_315_ = v_x_310_;
v_isShared_316_ = v_isSharedCheck_321_;
goto v_resetjp_314_;
}
else
{
lean_inc(v_exponent_313_);
lean_inc(v_mantissa_312_);
lean_dec(v_x_310_);
v___x_315_ = lean_box(0);
v_isShared_316_ = v_isSharedCheck_321_;
goto v_resetjp_314_;
}
v_resetjp_314_:
{
lean_object* v___x_317_; lean_object* v___x_319_; 
v___x_317_ = lean_nat_add(v_exponent_313_, v_x_311_);
lean_dec(v_exponent_313_);
if (v_isShared_316_ == 0)
{
lean_ctor_set(v___x_315_, 1, v___x_317_);
v___x_319_ = v___x_315_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_320_; 
v_reuseFailAlloc_320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_320_, 0, v_mantissa_312_);
lean_ctor_set(v_reuseFailAlloc_320_, 1, v___x_317_);
v___x_319_ = v_reuseFailAlloc_320_;
goto v_reusejp_318_;
}
v_reusejp_318_:
{
return v___x_319_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_shiftr___boxed(lean_object* v_x_322_, lean_object* v_x_323_){
_start:
{
lean_object* v_res_324_; 
v_res_324_ = l_Lean_JsonNumber_shiftr(v_x_322_, v_x_323_);
lean_dec(v_x_323_);
return v_res_324_;
}
}
static lean_object* _init_l_Lean_JsonNumber_instRepr___lam__0___closed__4(void){
_start:
{
lean_object* v___x_332_; lean_object* v___x_333_; 
v___x_332_ = ((lean_object*)(l_Lean_JsonNumber_instRepr___lam__0___closed__0));
v___x_333_ = lean_string_length(v___x_332_);
return v___x_333_;
}
}
static lean_object* _init_l_Lean_JsonNumber_instRepr___lam__0___closed__5(void){
_start:
{
lean_object* v___x_334_; lean_object* v___x_335_; 
v___x_334_ = lean_obj_once(&l_Lean_JsonNumber_instRepr___lam__0___closed__4, &l_Lean_JsonNumber_instRepr___lam__0___closed__4_once, _init_l_Lean_JsonNumber_instRepr___lam__0___closed__4);
v___x_335_ = lean_nat_to_int(v___x_334_);
return v___x_335_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_instRepr___lam__0(lean_object* v_x_340_, lean_object* v_x_341_){
_start:
{
lean_object* v_mantissa_342_; lean_object* v_exponent_343_; lean_object* v___x_345_; uint8_t v_isShared_346_; uint8_t v_isSharedCheck_372_; 
v_mantissa_342_ = lean_ctor_get(v_x_340_, 0);
v_exponent_343_ = lean_ctor_get(v_x_340_, 1);
v_isSharedCheck_372_ = !lean_is_exclusive(v_x_340_);
if (v_isSharedCheck_372_ == 0)
{
v___x_345_ = v_x_340_;
v_isShared_346_ = v_isSharedCheck_372_;
goto v_resetjp_344_;
}
else
{
lean_inc(v_exponent_343_);
lean_inc(v_mantissa_342_);
lean_dec(v_x_340_);
v___x_345_ = lean_box(0);
v_isShared_346_ = v_isSharedCheck_372_;
goto v_resetjp_344_;
}
v_resetjp_344_:
{
lean_object* v___y_348_; lean_object* v___x_364_; lean_object* v___x_365_; uint8_t v___x_366_; 
v___x_364_ = lean_unsigned_to_nat(0u);
v___x_365_ = lean_obj_once(&l_Lean_instHashableJsonNumber_hash___closed__0, &l_Lean_instHashableJsonNumber_hash___closed__0_once, _init_l_Lean_instHashableJsonNumber_hash___closed__0);
v___x_366_ = lean_int_dec_lt(v_mantissa_342_, v___x_365_);
if (v___x_366_ == 0)
{
lean_object* v___x_367_; lean_object* v___x_368_; 
v___x_367_ = l_Int_repr(v_mantissa_342_);
lean_dec(v_mantissa_342_);
v___x_368_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_368_, 0, v___x_367_);
v___y_348_ = v___x_368_;
goto v___jp_347_;
}
else
{
lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; 
v___x_369_ = l_Int_repr(v_mantissa_342_);
lean_dec(v_mantissa_342_);
v___x_370_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_370_, 0, v___x_369_);
v___x_371_ = l_Repr_addAppParen(v___x_370_, v___x_364_);
v___y_348_ = v___x_371_;
goto v___jp_347_;
}
v___jp_347_:
{
lean_object* v___x_349_; lean_object* v___x_351_; 
v___x_349_ = ((lean_object*)(l_Lean_JsonNumber_instRepr___lam__0___closed__2));
if (v_isShared_346_ == 0)
{
lean_ctor_set_tag(v___x_345_, 5);
lean_ctor_set(v___x_345_, 1, v___x_349_);
lean_ctor_set(v___x_345_, 0, v___y_348_);
v___x_351_ = v___x_345_;
goto v_reusejp_350_;
}
else
{
lean_object* v_reuseFailAlloc_363_; 
v_reuseFailAlloc_363_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_363_, 0, v___y_348_);
lean_ctor_set(v_reuseFailAlloc_363_, 1, v___x_349_);
v___x_351_ = v_reuseFailAlloc_363_;
goto v_reusejp_350_;
}
v_reusejp_350_:
{
lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; uint8_t v___x_361_; lean_object* v___x_362_; 
v___x_352_ = l_Nat_reprFast(v_exponent_343_);
lean_dec(v_exponent_343_);
v___x_353_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_353_, 0, v___x_352_);
v___x_354_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_354_, 0, v___x_351_);
lean_ctor_set(v___x_354_, 1, v___x_353_);
v___x_355_ = lean_obj_once(&l_Lean_JsonNumber_instRepr___lam__0___closed__5, &l_Lean_JsonNumber_instRepr___lam__0___closed__5_once, _init_l_Lean_JsonNumber_instRepr___lam__0___closed__5);
v___x_356_ = ((lean_object*)(l_Lean_JsonNumber_instRepr___lam__0___closed__6));
v___x_357_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_357_, 0, v___x_356_);
lean_ctor_set(v___x_357_, 1, v___x_354_);
v___x_358_ = ((lean_object*)(l_Lean_JsonNumber_instRepr___lam__0___closed__7));
v___x_359_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_359_, 0, v___x_357_);
lean_ctor_set(v___x_359_, 1, v___x_358_);
v___x_360_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_360_, 0, v___x_355_);
lean_ctor_set(v___x_360_, 1, v___x_359_);
v___x_361_ = 0;
v___x_362_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_362_, 0, v___x_360_);
lean_ctor_set_uint8(v___x_362_, sizeof(void*)*1, v___x_361_);
return v___x_362_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_instRepr___lam__0___boxed(lean_object* v_x_373_, lean_object* v_x_374_){
_start:
{
lean_object* v_res_375_; 
v_res_375_ = l_Lean_JsonNumber_instRepr___lam__0(v_x_373_, v_x_374_);
lean_dec(v_x_374_);
return v_res_375_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_instOfScientific___lam__0(lean_object* v_mantissa_378_, uint8_t v_exponentSign_379_, lean_object* v_decimalExponent_380_){
_start:
{
if (v_exponentSign_379_ == 0)
{
lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; 
v___x_381_ = lean_unsigned_to_nat(10u);
v___x_382_ = lean_nat_pow(v___x_381_, v_decimalExponent_380_);
lean_dec(v_decimalExponent_380_);
v___x_383_ = lean_nat_mul(v_mantissa_378_, v___x_382_);
lean_dec(v___x_382_);
lean_dec(v_mantissa_378_);
v___x_384_ = lean_nat_to_int(v___x_383_);
v___x_385_ = lean_unsigned_to_nat(0u);
v___x_386_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_386_, 0, v___x_384_);
lean_ctor_set(v___x_386_, 1, v___x_385_);
return v___x_386_;
}
else
{
lean_object* v___x_387_; lean_object* v___x_388_; 
v___x_387_ = lean_nat_to_int(v_mantissa_378_);
v___x_388_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_388_, 0, v___x_387_);
lean_ctor_set(v___x_388_, 1, v_decimalExponent_380_);
return v___x_388_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_instOfScientific___lam__0___boxed(lean_object* v_mantissa_389_, lean_object* v_exponentSign_390_, lean_object* v_decimalExponent_391_){
_start:
{
uint8_t v_exponentSign_boxed_392_; lean_object* v_res_393_; 
v_exponentSign_boxed_392_ = lean_unbox(v_exponentSign_390_);
v_res_393_ = l_Lean_JsonNumber_instOfScientific___lam__0(v_mantissa_389_, v_exponentSign_boxed_392_, v_decimalExponent_391_);
return v_res_393_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_instNeg___lam__0(lean_object* v_jn_396_){
_start:
{
lean_object* v_mantissa_397_; lean_object* v_exponent_398_; lean_object* v___x_400_; uint8_t v_isShared_401_; uint8_t v_isSharedCheck_406_; 
v_mantissa_397_ = lean_ctor_get(v_jn_396_, 0);
v_exponent_398_ = lean_ctor_get(v_jn_396_, 1);
v_isSharedCheck_406_ = !lean_is_exclusive(v_jn_396_);
if (v_isSharedCheck_406_ == 0)
{
v___x_400_ = v_jn_396_;
v_isShared_401_ = v_isSharedCheck_406_;
goto v_resetjp_399_;
}
else
{
lean_inc(v_exponent_398_);
lean_inc(v_mantissa_397_);
lean_dec(v_jn_396_);
v___x_400_ = lean_box(0);
v_isShared_401_ = v_isSharedCheck_406_;
goto v_resetjp_399_;
}
v_resetjp_399_:
{
lean_object* v___x_402_; lean_object* v___x_404_; 
v___x_402_ = lean_int_neg(v_mantissa_397_);
lean_dec(v_mantissa_397_);
if (v_isShared_401_ == 0)
{
lean_ctor_set(v___x_400_, 0, v___x_402_);
v___x_404_ = v___x_400_;
goto v_reusejp_403_;
}
else
{
lean_object* v_reuseFailAlloc_405_; 
v_reuseFailAlloc_405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_405_, 0, v___x_402_);
lean_ctor_set(v_reuseFailAlloc_405_, 1, v_exponent_398_);
v___x_404_ = v_reuseFailAlloc_405_;
goto v_reusejp_403_;
}
v_reusejp_403_:
{
return v___x_404_;
}
}
}
}
static lean_object* _init_l_Lean_JsonNumber_instInhabited___closed__0(void){
_start:
{
lean_object* v___x_409_; lean_object* v___x_410_; 
v___x_409_ = lean_unsigned_to_nat(0u);
v___x_410_ = l_Lean_JsonNumber_fromNat(v___x_409_);
return v___x_410_;
}
}
static lean_object* _init_l_Lean_JsonNumber_instInhabited(void){
_start:
{
lean_object* v___x_411_; 
v___x_411_ = lean_obj_once(&l_Lean_JsonNumber_instInhabited___closed__0, &l_Lean_JsonNumber_instInhabited___closed__0_once, _init_l_Lean_JsonNumber_instInhabited___closed__0);
return v___x_411_;
}
}
static double _init_l_Lean_JsonNumber_toFloat___closed__0(void){
_start:
{
lean_object* v___x_412_; uint8_t v___x_413_; lean_object* v___x_414_; double v___x_415_; 
v___x_412_ = lean_unsigned_to_nat(1u);
v___x_413_ = 1;
v___x_414_ = lean_unsigned_to_nat(10u);
v___x_415_ = l_Float_ofScientific(v___x_414_, v___x_413_, v___x_412_);
return v___x_415_;
}
}
static double _init_l_Lean_JsonNumber_toFloat___closed__1(void){
_start:
{
double v___x_416_; double v___x_417_; 
v___x_416_ = lean_float_once(&l_Lean_JsonNumber_toFloat___closed__0, &l_Lean_JsonNumber_toFloat___closed__0_once, _init_l_Lean_JsonNumber_toFloat___closed__0);
v___x_417_ = lean_float_negate(v___x_416_);
return v___x_417_;
}
}
LEAN_EXPORT double l_Lean_JsonNumber_toFloat(lean_object* v_x_418_){
_start:
{
lean_object* v_mantissa_419_; lean_object* v_exponent_420_; double v___y_422_; lean_object* v___x_427_; uint8_t v___x_428_; 
v_mantissa_419_ = lean_ctor_get(v_x_418_, 0);
lean_inc(v_mantissa_419_);
v_exponent_420_ = lean_ctor_get(v_x_418_, 1);
lean_inc(v_exponent_420_);
lean_dec_ref(v_x_418_);
v___x_427_ = lean_obj_once(&l_Lean_instHashableJsonNumber_hash___closed__0, &l_Lean_instHashableJsonNumber_hash___closed__0_once, _init_l_Lean_instHashableJsonNumber_hash___closed__0);
v___x_428_ = lean_int_dec_le(v___x_427_, v_mantissa_419_);
if (v___x_428_ == 0)
{
double v___x_429_; 
v___x_429_ = lean_float_once(&l_Lean_JsonNumber_toFloat___closed__1, &l_Lean_JsonNumber_toFloat___closed__1_once, _init_l_Lean_JsonNumber_toFloat___closed__1);
v___y_422_ = v___x_429_;
goto v___jp_421_;
}
else
{
lean_object* v___x_430_; lean_object* v___x_431_; double v___x_432_; 
v___x_430_ = lean_unsigned_to_nat(10u);
v___x_431_ = lean_unsigned_to_nat(1u);
v___x_432_ = l_Float_ofScientific(v___x_430_, v___x_428_, v___x_431_);
v___y_422_ = v___x_432_;
goto v___jp_421_;
}
v___jp_421_:
{
lean_object* v___x_423_; uint8_t v___x_424_; double v___x_425_; double v___x_426_; 
v___x_423_ = lean_nat_abs(v_mantissa_419_);
lean_dec(v_mantissa_419_);
v___x_424_ = 1;
v___x_425_ = l_Float_ofScientific(v___x_423_, v___x_424_, v_exponent_420_);
v___x_426_ = lean_float_mul(v___y_422_, v___x_425_);
return v___x_426_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_toFloat___boxed(lean_object* v_x_433_){
_start:
{
double v_res_434_; lean_object* v_r_435_; 
v_res_434_ = l_Lean_JsonNumber_toFloat(v_x_433_);
v_r_435_ = lean_box_float(v_res_434_);
return v_r_435_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21_spec__0(lean_object* v_msg_436_){
_start:
{
lean_object* v___x_437_; lean_object* v___x_438_; 
v___x_437_ = l_Lean_JsonNumber_instInhabited;
v___x_438_ = lean_panic_fn_borrowed(v___x_437_, v_msg_436_);
return v___x_438_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21(double v_x_442_){
_start:
{
lean_object* v___x_443_; lean_object* v___x_444_; 
v___x_443_ = lean_float_to_string(v_x_442_);
v___x_444_ = l_Lean_Syntax_decodeScientificLitVal_x3f(v___x_443_);
if (lean_obj_tag(v___x_444_) == 0)
{
lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; 
v___x_445_ = ((lean_object*)(l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21___closed__0));
v___x_446_ = ((lean_object*)(l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21___closed__1));
v___x_447_ = lean_unsigned_to_nat(166u);
v___x_448_ = lean_unsigned_to_nat(12u);
v___x_449_ = ((lean_object*)(l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21___closed__2));
v___x_450_ = lean_string_append(v___x_449_, v___x_443_);
lean_dec_ref(v___x_443_);
v___x_451_ = l_mkPanicMessageWithDecl(v___x_445_, v___x_446_, v___x_447_, v___x_448_, v___x_450_);
lean_dec_ref(v___x_450_);
v___x_452_ = l_panic___at___00__private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21_spec__0(v___x_451_);
return v___x_452_;
}
else
{
lean_object* v_val_453_; lean_object* v_snd_454_; lean_object* v_fst_455_; uint8_t v___x_456_; 
lean_dec_ref(v___x_443_);
v_val_453_ = lean_ctor_get(v___x_444_, 0);
lean_inc(v_val_453_);
lean_dec_ref_known(v___x_444_, 1);
v_snd_454_ = lean_ctor_get(v_val_453_, 1);
lean_inc(v_snd_454_);
v_fst_455_ = lean_ctor_get(v_snd_454_, 0);
v___x_456_ = lean_unbox(v_fst_455_);
if (v___x_456_ == 0)
{
lean_object* v_fst_457_; lean_object* v_snd_458_; lean_object* v___x_460_; uint8_t v_isShared_461_; uint8_t v_isSharedCheck_470_; 
v_fst_457_ = lean_ctor_get(v_val_453_, 0);
lean_inc(v_fst_457_);
lean_dec(v_val_453_);
v_snd_458_ = lean_ctor_get(v_snd_454_, 1);
v_isSharedCheck_470_ = !lean_is_exclusive(v_snd_454_);
if (v_isSharedCheck_470_ == 0)
{
lean_object* v_unused_471_; 
v_unused_471_ = lean_ctor_get(v_snd_454_, 0);
lean_dec(v_unused_471_);
v___x_460_ = v_snd_454_;
v_isShared_461_ = v_isSharedCheck_470_;
goto v_resetjp_459_;
}
else
{
lean_inc(v_snd_458_);
lean_dec(v_snd_454_);
v___x_460_ = lean_box(0);
v_isShared_461_ = v_isSharedCheck_470_;
goto v_resetjp_459_;
}
v_resetjp_459_:
{
lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_468_; 
v___x_462_ = lean_unsigned_to_nat(10u);
v___x_463_ = lean_nat_pow(v___x_462_, v_snd_458_);
lean_dec(v_snd_458_);
v___x_464_ = lean_nat_mul(v_fst_457_, v___x_463_);
lean_dec(v___x_463_);
lean_dec(v_fst_457_);
v___x_465_ = lean_nat_to_int(v___x_464_);
v___x_466_ = lean_unsigned_to_nat(0u);
if (v_isShared_461_ == 0)
{
lean_ctor_set(v___x_460_, 1, v___x_466_);
lean_ctor_set(v___x_460_, 0, v___x_465_);
v___x_468_ = v___x_460_;
goto v_reusejp_467_;
}
else
{
lean_object* v_reuseFailAlloc_469_; 
v_reuseFailAlloc_469_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_469_, 0, v___x_465_);
lean_ctor_set(v_reuseFailAlloc_469_, 1, v___x_466_);
v___x_468_ = v_reuseFailAlloc_469_;
goto v_reusejp_467_;
}
v_reusejp_467_:
{
return v___x_468_;
}
}
}
else
{
lean_object* v_fst_472_; lean_object* v_snd_473_; lean_object* v___x_475_; uint8_t v_isShared_476_; uint8_t v_isSharedCheck_481_; 
v_fst_472_ = lean_ctor_get(v_val_453_, 0);
lean_inc(v_fst_472_);
lean_dec(v_val_453_);
v_snd_473_ = lean_ctor_get(v_snd_454_, 1);
v_isSharedCheck_481_ = !lean_is_exclusive(v_snd_454_);
if (v_isSharedCheck_481_ == 0)
{
lean_object* v_unused_482_; 
v_unused_482_ = lean_ctor_get(v_snd_454_, 0);
lean_dec(v_unused_482_);
v___x_475_ = v_snd_454_;
v_isShared_476_ = v_isSharedCheck_481_;
goto v_resetjp_474_;
}
else
{
lean_inc(v_snd_473_);
lean_dec(v_snd_454_);
v___x_475_ = lean_box(0);
v_isShared_476_ = v_isSharedCheck_481_;
goto v_resetjp_474_;
}
v_resetjp_474_:
{
lean_object* v___x_477_; lean_object* v___x_479_; 
v___x_477_ = lean_nat_to_int(v_fst_472_);
if (v_isShared_476_ == 0)
{
lean_ctor_set(v___x_475_, 0, v___x_477_);
v___x_479_ = v___x_475_;
goto v_reusejp_478_;
}
else
{
lean_object* v_reuseFailAlloc_480_; 
v_reuseFailAlloc_480_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_480_, 0, v___x_477_);
lean_ctor_set(v_reuseFailAlloc_480_, 1, v_snd_473_);
v___x_479_ = v_reuseFailAlloc_480_;
goto v_reusejp_478_;
}
v_reusejp_478_:
{
return v___x_479_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21___boxed(lean_object* v_x_483_){
_start:
{
double v_x_boxed_484_; lean_object* v_res_485_; 
v_x_boxed_484_ = lean_unbox_float(v_x_483_);
lean_dec_ref(v_x_483_);
v_res_485_ = l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21(v_x_boxed_484_);
return v_res_485_;
}
}
static double _init_l_Lean_JsonNumber_fromFloat_x3f___closed__0(void){
_start:
{
lean_object* v___x_486_; uint8_t v___x_487_; lean_object* v___x_488_; double v___x_489_; 
v___x_486_ = lean_unsigned_to_nat(1u);
v___x_487_ = 1;
v___x_488_ = lean_unsigned_to_nat(0u);
v___x_489_ = l_Float_ofScientific(v___x_488_, v___x_487_, v___x_486_);
return v___x_489_;
}
}
static lean_object* _init_l_Lean_JsonNumber_fromFloat_x3f___closed__1(void){
_start:
{
lean_object* v___x_490_; lean_object* v___x_491_; 
v___x_490_ = lean_obj_once(&l_Lean_JsonNumber_instInhabited___closed__0, &l_Lean_JsonNumber_instInhabited___closed__0_once, _init_l_Lean_JsonNumber_instInhabited___closed__0);
v___x_491_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_491_, 0, v___x_490_);
return v___x_491_;
}
}
static double _init_l_Lean_JsonNumber_fromFloat_x3f___closed__2(void){
_start:
{
lean_object* v___x_492_; double v___x_493_; 
v___x_492_ = lean_unsigned_to_nat(0u);
v___x_493_ = lean_float_of_nat(v___x_492_);
return v___x_493_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_fromFloat_x3f(double v_x_503_){
_start:
{
uint8_t v___x_504_; 
v___x_504_ = lean_float_isnan(v_x_503_);
if (v___x_504_ == 0)
{
uint8_t v___x_505_; 
v___x_505_ = lean_float_isinf(v_x_503_);
if (v___x_505_ == 0)
{
double v___x_506_; uint8_t v___x_507_; 
v___x_506_ = lean_float_once(&l_Lean_JsonNumber_fromFloat_x3f___closed__0, &l_Lean_JsonNumber_fromFloat_x3f___closed__0_once, _init_l_Lean_JsonNumber_fromFloat_x3f___closed__0);
v___x_507_ = lean_float_beq(v_x_503_, v___x_506_);
if (v___x_507_ == 0)
{
uint8_t v___x_508_; 
v___x_508_ = lean_float_decLt(v_x_503_, v___x_506_);
if (v___x_508_ == 0)
{
lean_object* v___x_509_; lean_object* v___x_510_; 
v___x_509_ = l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21(v_x_503_);
v___x_510_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_510_, 0, v___x_509_);
return v___x_510_;
}
else
{
double v___x_511_; lean_object* v___x_512_; lean_object* v_mantissa_513_; lean_object* v_exponent_514_; lean_object* v___x_516_; uint8_t v_isShared_517_; uint8_t v_isSharedCheck_523_; 
v___x_511_ = lean_float_negate(v_x_503_);
v___x_512_ = l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21(v___x_511_);
v_mantissa_513_ = lean_ctor_get(v___x_512_, 0);
v_exponent_514_ = lean_ctor_get(v___x_512_, 1);
v_isSharedCheck_523_ = !lean_is_exclusive(v___x_512_);
if (v_isSharedCheck_523_ == 0)
{
v___x_516_ = v___x_512_;
v_isShared_517_ = v_isSharedCheck_523_;
goto v_resetjp_515_;
}
else
{
lean_inc(v_exponent_514_);
lean_inc(v_mantissa_513_);
lean_dec(v___x_512_);
v___x_516_ = lean_box(0);
v_isShared_517_ = v_isSharedCheck_523_;
goto v_resetjp_515_;
}
v_resetjp_515_:
{
lean_object* v___x_518_; lean_object* v___x_520_; 
v___x_518_ = lean_int_neg(v_mantissa_513_);
lean_dec(v_mantissa_513_);
if (v_isShared_517_ == 0)
{
lean_ctor_set(v___x_516_, 0, v___x_518_);
v___x_520_ = v___x_516_;
goto v_reusejp_519_;
}
else
{
lean_object* v_reuseFailAlloc_522_; 
v_reuseFailAlloc_522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_522_, 0, v___x_518_);
lean_ctor_set(v_reuseFailAlloc_522_, 1, v_exponent_514_);
v___x_520_ = v_reuseFailAlloc_522_;
goto v_reusejp_519_;
}
v_reusejp_519_:
{
lean_object* v___x_521_; 
v___x_521_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_521_, 0, v___x_520_);
return v___x_521_;
}
}
}
}
else
{
lean_object* v___x_524_; 
v___x_524_ = lean_obj_once(&l_Lean_JsonNumber_fromFloat_x3f___closed__1, &l_Lean_JsonNumber_fromFloat_x3f___closed__1_once, _init_l_Lean_JsonNumber_fromFloat_x3f___closed__1);
return v___x_524_;
}
}
else
{
double v___x_525_; uint8_t v___x_526_; 
v___x_525_ = lean_float_once(&l_Lean_JsonNumber_fromFloat_x3f___closed__2, &l_Lean_JsonNumber_fromFloat_x3f___closed__2_once, _init_l_Lean_JsonNumber_fromFloat_x3f___closed__2);
v___x_526_ = lean_float_decLt(v___x_525_, v_x_503_);
if (v___x_526_ == 0)
{
lean_object* v___x_527_; 
v___x_527_ = ((lean_object*)(l_Lean_JsonNumber_fromFloat_x3f___closed__4));
return v___x_527_;
}
else
{
lean_object* v___x_528_; 
v___x_528_ = ((lean_object*)(l_Lean_JsonNumber_fromFloat_x3f___closed__6));
return v___x_528_;
}
}
}
else
{
lean_object* v___x_529_; 
v___x_529_ = ((lean_object*)(l_Lean_JsonNumber_fromFloat_x3f___closed__8));
return v___x_529_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_fromFloat_x3f___boxed(lean_object* v_x_530_){
_start:
{
double v_x_boxed_531_; lean_object* v_res_532_; 
v_x_boxed_531_ = lean_unbox_float(v_x_530_);
lean_dec_ref(v_x_530_);
v_res_532_ = l_Lean_JsonNumber_fromFloat_x3f(v_x_boxed_531_);
return v_res_532_;
}
}
LEAN_EXPORT uint8_t l_Lean_strLt(lean_object* v_a_533_, lean_object* v_b_534_){
_start:
{
uint8_t v___x_535_; 
v___x_535_ = lean_string_dec_lt(v_a_533_, v_b_534_);
return v___x_535_;
}
}
LEAN_EXPORT lean_object* l_Lean_strLt___boxed(lean_object* v_a_536_, lean_object* v_b_537_){
_start:
{
uint8_t v_res_538_; lean_object* v_r_539_; 
v_res_538_ = l_Lean_strLt(v_a_536_, v_b_537_);
lean_dec_ref(v_b_537_);
lean_dec_ref(v_a_536_);
v_r_539_ = lean_box(v_res_538_);
return v_r_539_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_ctorIdx___impl(lean_object* v_x_540_){
_start:
{
lean_object* v___x_541_; 
v___x_541_ = lean_obj_tag_nat(v_x_540_);
return v___x_541_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_ctorIdx___impl___boxed(lean_object* v_x_542_){
_start:
{
lean_object* v_res_543_; 
v_res_543_ = l_Lean_Json_ctorIdx___impl(v_x_542_);
lean_dec(v_x_542_);
return v_res_543_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_ctorElim___redArg(lean_object* v_t_544_, lean_object* v_k_545_){
_start:
{
switch(lean_obj_tag(v_t_544_))
{
case 0:
{
return v_k_545_;
}
case 1:
{
uint8_t v_b_546_; lean_object* v___x_547_; lean_object* v___x_548_; 
v_b_546_ = lean_ctor_get_uint8(v_t_544_, 0);
lean_dec_ref_known(v_t_544_, 0);
v___x_547_ = lean_box(v_b_546_);
v___x_548_ = lean_apply_1(v_k_545_, v___x_547_);
return v___x_548_;
}
case 5:
{
lean_object* v_kvPairs_549_; lean_object* v___x_550_; 
v_kvPairs_549_ = lean_ctor_get(v_t_544_, 0);
lean_inc(v_kvPairs_549_);
lean_dec_ref_known(v_t_544_, 1);
v___x_550_ = lean_apply_1(v_k_545_, v_kvPairs_549_);
return v___x_550_;
}
default: 
{
lean_object* v_n_551_; lean_object* v___x_552_; 
v_n_551_ = lean_ctor_get(v_t_544_, 0);
lean_inc_ref(v_n_551_);
lean_dec(v_t_544_);
v___x_552_ = lean_apply_1(v_k_545_, v_n_551_);
return v___x_552_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_ctorElim(lean_object* v_motive__1_553_, lean_object* v_ctorIdx_554_, lean_object* v_t_555_, lean_object* v_h_556_, lean_object* v_k_557_){
_start:
{
lean_object* v___x_558_; 
v___x_558_ = l_Lean_Json_ctorElim___redArg(v_t_555_, v_k_557_);
return v___x_558_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_ctorElim___boxed(lean_object* v_motive__1_559_, lean_object* v_ctorIdx_560_, lean_object* v_t_561_, lean_object* v_h_562_, lean_object* v_k_563_){
_start:
{
lean_object* v_res_564_; 
v_res_564_ = l_Lean_Json_ctorElim(v_motive__1_559_, v_ctorIdx_560_, v_t_561_, v_h_562_, v_k_563_);
lean_dec(v_ctorIdx_560_);
return v_res_564_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_null_elim___redArg(lean_object* v_t_565_, lean_object* v_null_566_){
_start:
{
lean_object* v___x_567_; 
v___x_567_ = l_Lean_Json_ctorElim___redArg(v_t_565_, v_null_566_);
return v___x_567_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_null_elim(lean_object* v_motive__1_568_, lean_object* v_t_569_, lean_object* v_h_570_, lean_object* v_null_571_){
_start:
{
lean_object* v___x_572_; 
v___x_572_ = l_Lean_Json_ctorElim___redArg(v_t_569_, v_null_571_);
return v___x_572_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_bool_elim___redArg(lean_object* v_t_573_, lean_object* v_bool_574_){
_start:
{
lean_object* v___x_575_; 
v___x_575_ = l_Lean_Json_ctorElim___redArg(v_t_573_, v_bool_574_);
return v___x_575_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_bool_elim(lean_object* v_motive__1_576_, lean_object* v_t_577_, lean_object* v_h_578_, lean_object* v_bool_579_){
_start:
{
lean_object* v___x_580_; 
v___x_580_ = l_Lean_Json_ctorElim___redArg(v_t_577_, v_bool_579_);
return v___x_580_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_num_elim___redArg(lean_object* v_t_581_, lean_object* v_num_582_){
_start:
{
lean_object* v___x_583_; 
v___x_583_ = l_Lean_Json_ctorElim___redArg(v_t_581_, v_num_582_);
return v___x_583_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_num_elim(lean_object* v_motive__1_584_, lean_object* v_t_585_, lean_object* v_h_586_, lean_object* v_num_587_){
_start:
{
lean_object* v___x_588_; 
v___x_588_ = l_Lean_Json_ctorElim___redArg(v_t_585_, v_num_587_);
return v___x_588_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_str_elim___redArg(lean_object* v_t_589_, lean_object* v_str_590_){
_start:
{
lean_object* v___x_591_; 
v___x_591_ = l_Lean_Json_ctorElim___redArg(v_t_589_, v_str_590_);
return v___x_591_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_str_elim(lean_object* v_motive__1_592_, lean_object* v_t_593_, lean_object* v_h_594_, lean_object* v_str_595_){
_start:
{
lean_object* v___x_596_; 
v___x_596_ = l_Lean_Json_ctorElim___redArg(v_t_593_, v_str_595_);
return v___x_596_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_arr_elim___redArg(lean_object* v_t_597_, lean_object* v_arr_598_){
_start:
{
lean_object* v___x_599_; 
v___x_599_ = l_Lean_Json_ctorElim___redArg(v_t_597_, v_arr_598_);
return v___x_599_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_arr_elim(lean_object* v_motive__1_600_, lean_object* v_t_601_, lean_object* v_h_602_, lean_object* v_arr_603_){
_start:
{
lean_object* v___x_604_; 
v___x_604_ = l_Lean_Json_ctorElim___redArg(v_t_601_, v_arr_603_);
return v___x_604_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_obj_elim___redArg(lean_object* v_t_605_, lean_object* v_obj_606_){
_start:
{
lean_object* v___x_607_; 
v___x_607_ = l_Lean_Json_ctorElim___redArg(v_t_605_, v_obj_606_);
return v___x_607_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_obj_elim(lean_object* v_motive__1_608_, lean_object* v_t_609_, lean_object* v_h_610_, lean_object* v_obj_611_){
_start:
{
lean_object* v___x_612_; 
v___x_612_ = l_Lean_Json_ctorElim___redArg(v_t_609_, v_obj_611_);
return v___x_612_;
}
}
static lean_object* _init_l_Lean_instInhabitedJson_default(void){
_start:
{
lean_object* v___x_613_; 
v___x_613_ = lean_box(0);
return v___x_613_;
}
}
static lean_object* _init_l_Lean_instInhabitedJson(void){
_start:
{
lean_object* v___x_614_; 
v___x_614_ = lean_box(0);
return v___x_614_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__1_spec__1(lean_object* v_init_615_, lean_object* v_x_616_){
_start:
{
if (lean_obj_tag(v_x_616_) == 0)
{
lean_object* v_l_617_; lean_object* v_r_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; 
v_l_617_ = lean_ctor_get(v_x_616_, 3);
v_r_618_ = lean_ctor_get(v_x_616_, 4);
v___x_619_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__1_spec__1(v_init_615_, v_l_617_);
v___x_620_ = lean_unsigned_to_nat(1u);
v___x_621_ = lean_nat_add(v___x_619_, v___x_620_);
lean_dec(v___x_619_);
v_init_615_ = v___x_621_;
v_x_616_ = v_r_618_;
goto _start;
}
else
{
return v_init_615_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__1_spec__1___boxed(lean_object* v_init_623_, lean_object* v_x_624_){
_start:
{
lean_object* v_res_625_; 
v_res_625_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__1_spec__1(v_init_623_, v_x_624_);
lean_dec(v_x_624_);
return v_res_625_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__2___redArg(lean_object* v_t_626_, lean_object* v_k_627_){
_start:
{
if (lean_obj_tag(v_t_626_) == 0)
{
lean_object* v_k_628_; lean_object* v_v_629_; lean_object* v_l_630_; lean_object* v_r_631_; uint8_t v___x_632_; 
v_k_628_ = lean_ctor_get(v_t_626_, 1);
v_v_629_ = lean_ctor_get(v_t_626_, 2);
v_l_630_ = lean_ctor_get(v_t_626_, 3);
v_r_631_ = lean_ctor_get(v_t_626_, 4);
v___x_632_ = lean_string_compare(v_k_627_, v_k_628_);
switch(v___x_632_)
{
case 0:
{
v_t_626_ = v_l_630_;
goto _start;
}
case 1:
{
lean_object* v___x_634_; 
lean_inc(v_v_629_);
v___x_634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_634_, 0, v_v_629_);
return v___x_634_;
}
default: 
{
v_t_626_ = v_r_631_;
goto _start;
}
}
}
else
{
lean_object* v___x_636_; 
v___x_636_ = lean_box(0);
return v___x_636_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__2___redArg___boxed(lean_object* v_t_637_, lean_object* v_k_638_){
_start:
{
lean_object* v_res_639_; 
v_res_639_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__2___redArg(v_t_637_, v_k_638_);
lean_dec_ref(v_k_638_);
lean_dec(v_t_637_);
return v_res_639_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3(lean_object* v_szA_651_, lean_object* v_szB_652_, lean_object* v_kvPairs_653_, lean_object* v_init_654_, lean_object* v_x_655_){
_start:
{
if (lean_obj_tag(v_x_655_) == 0)
{
lean_object* v_k_656_; lean_object* v_v_657_; lean_object* v_l_658_; lean_object* v_r_659_; uint8_t v___x_660_; lean_object* v___x_661_; 
v_k_656_ = lean_ctor_get(v_x_655_, 1);
v_v_657_ = lean_ctor_get(v_x_655_, 2);
v_l_658_ = lean_ctor_get(v_x_655_, 3);
v_r_659_ = lean_ctor_get(v_x_655_, 4);
v___x_660_ = lean_nat_dec_eq(v_szA_651_, v_szB_652_);
v___x_661_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3(v_szA_651_, v_szB_652_, v_kvPairs_653_, v_init_654_, v_l_658_);
if (lean_obj_tag(v___x_661_) == 0)
{
return v___x_661_;
}
else
{
lean_object* v___x_662_; lean_object* v___x_666_; 
lean_dec_ref_known(v___x_661_, 1);
v___x_662_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3___closed__0));
v___x_666_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__2___redArg(v_kvPairs_653_, v_k_656_);
if (lean_obj_tag(v___x_666_) == 0)
{
goto v___jp_663_;
}
else
{
lean_object* v_val_667_; uint8_t v___x_668_; 
v_val_667_ = lean_ctor_get(v___x_666_, 0);
lean_inc(v_val_667_);
lean_dec_ref_known(v___x_666_, 1);
v___x_668_ = l___private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27(v_v_657_, v_val_667_);
lean_dec(v_val_667_);
if (v___x_668_ == 0)
{
goto v___jp_663_;
}
else
{
v_init_654_ = v___x_662_;
v_x_655_ = v_r_659_;
goto _start;
}
}
v___jp_663_:
{
if (v___x_660_ == 0)
{
v_init_654_ = v___x_662_;
v_x_655_ = v_r_659_;
goto _start;
}
else
{
lean_object* v___x_665_; 
v___x_665_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3___closed__3));
return v___x_665_;
}
}
}
}
else
{
lean_object* v___x_670_; 
v___x_670_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_670_, 0, v_init_654_);
return v___x_670_;
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27(lean_object* v_x_671_, lean_object* v_x_672_){
_start:
{
switch(lean_obj_tag(v_x_671_))
{
case 0:
{
if (lean_obj_tag(v_x_672_) == 0)
{
uint8_t v___x_673_; 
v___x_673_ = 1;
return v___x_673_;
}
else
{
uint8_t v___x_674_; 
v___x_674_ = 0;
return v___x_674_;
}
}
case 1:
{
if (lean_obj_tag(v_x_672_) == 1)
{
uint8_t v_b_675_; 
v_b_675_ = lean_ctor_get_uint8(v_x_672_, 0);
if (v_b_675_ == 0)
{
uint8_t v_b_676_; 
v_b_676_ = lean_ctor_get_uint8(v_x_671_, 0);
if (v_b_676_ == 0)
{
uint8_t v___x_677_; 
v___x_677_ = 1;
return v___x_677_;
}
else
{
return v_b_675_;
}
}
else
{
uint8_t v_b_678_; 
v_b_678_ = lean_ctor_get_uint8(v_x_671_, 0);
return v_b_678_;
}
}
else
{
uint8_t v___x_679_; 
v___x_679_ = 0;
return v___x_679_;
}
}
case 2:
{
if (lean_obj_tag(v_x_672_) == 2)
{
lean_object* v_n_680_; lean_object* v_n_681_; uint8_t v___x_682_; 
v_n_680_ = lean_ctor_get(v_x_671_, 0);
v_n_681_ = lean_ctor_get(v_x_672_, 0);
v___x_682_ = l_Lean_instDecidableEqJsonNumber_decEq(v_n_680_, v_n_681_);
return v___x_682_;
}
else
{
uint8_t v___x_683_; 
v___x_683_ = 0;
return v___x_683_;
}
}
case 3:
{
if (lean_obj_tag(v_x_672_) == 3)
{
lean_object* v_s_684_; lean_object* v_s_685_; uint8_t v___x_686_; 
v_s_684_ = lean_ctor_get(v_x_671_, 0);
v_s_685_ = lean_ctor_get(v_x_672_, 0);
v___x_686_ = lean_string_dec_eq(v_s_684_, v_s_685_);
return v___x_686_;
}
else
{
uint8_t v___x_687_; 
v___x_687_ = 0;
return v___x_687_;
}
}
case 4:
{
if (lean_obj_tag(v_x_672_) == 4)
{
lean_object* v_elems_688_; lean_object* v_elems_689_; lean_object* v___x_690_; lean_object* v___x_691_; uint8_t v___x_692_; 
v_elems_688_ = lean_ctor_get(v_x_671_, 0);
v_elems_689_ = lean_ctor_get(v_x_672_, 0);
v___x_690_ = lean_array_get_size(v_elems_688_);
v___x_691_ = lean_array_get_size(v_elems_689_);
v___x_692_ = lean_nat_dec_eq(v___x_690_, v___x_691_);
if (v___x_692_ == 0)
{
return v___x_692_;
}
else
{
uint8_t v___x_693_; 
v___x_693_ = l_Array_isEqvAux___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__0___redArg(v_elems_688_, v_elems_689_, v___x_690_);
return v___x_693_;
}
}
else
{
uint8_t v___x_694_; 
v___x_694_ = 0;
return v___x_694_;
}
}
default: 
{
if (lean_obj_tag(v_x_672_) == 5)
{
lean_object* v_kvPairs_695_; lean_object* v_kvPairs_696_; lean_object* v___x_697_; lean_object* v_szA_698_; lean_object* v_szB_699_; uint8_t v___x_700_; lean_object* v___y_702_; 
v_kvPairs_695_ = lean_ctor_get(v_x_671_, 0);
v_kvPairs_696_ = lean_ctor_get(v_x_672_, 0);
v___x_697_ = lean_unsigned_to_nat(0u);
v_szA_698_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__1_spec__1(v___x_697_, v_kvPairs_695_);
v_szB_699_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__1_spec__1(v___x_697_, v_kvPairs_696_);
v___x_700_ = lean_nat_dec_eq(v_szA_698_, v_szB_699_);
if (v___x_700_ == 0)
{
lean_dec(v_szB_699_);
lean_dec(v_szA_698_);
return v___x_700_;
}
else
{
lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v_a_708_; 
v___x_706_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3___closed__0));
v___x_707_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3(v_szA_698_, v_szB_699_, v_kvPairs_696_, v___x_706_, v_kvPairs_695_);
lean_dec(v_szB_699_);
lean_dec(v_szA_698_);
v_a_708_ = lean_ctor_get(v___x_707_, 0);
lean_inc(v_a_708_);
lean_dec_ref(v___x_707_);
v___y_702_ = v_a_708_;
goto v___jp_701_;
}
v___jp_701_:
{
lean_object* v_fst_703_; 
v_fst_703_ = lean_ctor_get(v___y_702_, 0);
lean_inc(v_fst_703_);
lean_dec_ref(v___y_702_);
if (lean_obj_tag(v_fst_703_) == 0)
{
return v___x_700_;
}
else
{
lean_object* v_val_704_; uint8_t v___x_705_; 
v_val_704_ = lean_ctor_get(v_fst_703_, 0);
lean_inc(v_val_704_);
lean_dec_ref_known(v_fst_703_, 1);
v___x_705_ = lean_unbox(v_val_704_);
lean_dec(v_val_704_);
return v___x_705_;
}
}
}
else
{
uint8_t v___x_709_; 
v___x_709_ = 0;
return v___x_709_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__0___redArg(lean_object* v_xs_710_, lean_object* v_ys_711_, lean_object* v_x_712_){
_start:
{
lean_object* v_zero_713_; uint8_t v_isZero_714_; 
v_zero_713_ = lean_unsigned_to_nat(0u);
v_isZero_714_ = lean_nat_dec_eq(v_x_712_, v_zero_713_);
if (v_isZero_714_ == 1)
{
lean_dec(v_x_712_);
return v_isZero_714_;
}
else
{
lean_object* v_one_715_; lean_object* v_n_716_; lean_object* v___x_717_; lean_object* v___x_718_; uint8_t v___x_719_; 
v_one_715_ = lean_unsigned_to_nat(1u);
v_n_716_ = lean_nat_sub(v_x_712_, v_one_715_);
lean_dec(v_x_712_);
v___x_717_ = lean_array_fget_borrowed(v_xs_710_, v_n_716_);
v___x_718_ = lean_array_fget_borrowed(v_ys_711_, v_n_716_);
v___x_719_ = l___private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27(v___x_717_, v___x_718_);
if (v___x_719_ == 0)
{
lean_dec(v_n_716_);
return v___x_719_;
}
else
{
v_x_712_ = v_n_716_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__0___redArg___boxed(lean_object* v_xs_721_, lean_object* v_ys_722_, lean_object* v_x_723_){
_start:
{
uint8_t v_res_724_; lean_object* v_r_725_; 
v_res_724_ = l_Array_isEqvAux___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__0___redArg(v_xs_721_, v_ys_722_, v_x_723_);
lean_dec_ref(v_ys_722_);
lean_dec_ref(v_xs_721_);
v_r_725_ = lean_box(v_res_724_);
return v_r_725_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3___boxed(lean_object* v_szA_726_, lean_object* v_szB_727_, lean_object* v_kvPairs_728_, lean_object* v_init_729_, lean_object* v_x_730_){
_start:
{
lean_object* v_res_731_; 
v_res_731_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3(v_szA_726_, v_szB_727_, v_kvPairs_728_, v_init_729_, v_x_730_);
lean_dec(v_x_730_);
lean_dec(v_kvPairs_728_);
lean_dec(v_szB_727_);
lean_dec(v_szA_726_);
return v_res_731_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27___boxed(lean_object* v_x_732_, lean_object* v_x_733_){
_start:
{
uint8_t v_res_734_; lean_object* v_r_735_; 
v_res_734_ = l___private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27(v_x_732_, v_x_733_);
lean_dec(v_x_733_);
lean_dec(v_x_732_);
v_r_735_ = lean_box(v_res_734_);
return v_r_735_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__0(lean_object* v_xs_736_, lean_object* v_ys_737_, lean_object* v_hsz_738_, lean_object* v_x_739_, lean_object* v_x_740_){
_start:
{
uint8_t v___x_741_; 
v___x_741_ = l_Array_isEqvAux___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__0___redArg(v_xs_736_, v_ys_737_, v_x_739_);
return v___x_741_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__0___boxed(lean_object* v_xs_742_, lean_object* v_ys_743_, lean_object* v_hsz_744_, lean_object* v_x_745_, lean_object* v_x_746_){
_start:
{
uint8_t v_res_747_; lean_object* v_r_748_; 
v_res_747_ = l_Array_isEqvAux___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__0(v_xs_742_, v_ys_743_, v_hsz_744_, v_x_745_, v_x_746_);
lean_dec_ref(v_ys_743_);
lean_dec_ref(v_xs_742_);
v_r_748_ = lean_box(v_res_747_);
return v_r_748_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__1(lean_object* v_init_749_, lean_object* v_t_750_){
_start:
{
lean_object* v___x_751_; 
v___x_751_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__1_spec__1(v_init_749_, v_t_750_);
return v___x_751_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__1___boxed(lean_object* v_init_752_, lean_object* v_t_753_){
_start:
{
lean_object* v_res_754_; 
v_res_754_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__1(v_init_752_, v_t_753_);
lean_dec(v_t_753_);
return v_res_754_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__2(lean_object* v_00_u03b4_755_, lean_object* v_t_756_, lean_object* v_k_757_){
_start:
{
lean_object* v___x_758_; 
v___x_758_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__2___redArg(v_t_756_, v_k_757_);
return v___x_758_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__2___boxed(lean_object* v_00_u03b4_759_, lean_object* v_t_760_, lean_object* v_k_761_){
_start:
{
lean_object* v_res_762_; 
v_res_762_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__2(v_00_u03b4_759_, v_t_760_, v_k_761_);
lean_dec_ref(v_k_761_);
lean_dec(v_t_760_);
return v_res_762_;
}
}
LEAN_EXPORT uint8_t l_Lean_Json_instBEq___private__1(lean_object* v_a_763_, lean_object* v_a_764_){
_start:
{
uint8_t v___x_765_; 
v___x_765_ = l___private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27(v_a_763_, v_a_764_);
return v___x_765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instBEq___private__1___boxed(lean_object* v_a_766_, lean_object* v_a_767_){
_start:
{
uint8_t v_res_768_; lean_object* v_r_769_; 
v_res_768_ = l_Lean_Json_instBEq___private__1(v_a_766_, v_a_767_);
lean_dec(v_a_767_);
lean_dec(v_a_766_);
v_r_769_ = lean_box(v_res_768_);
return v_r_769_;
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__0(lean_object* v_as_772_, size_t v_i_773_, size_t v_stop_774_, uint64_t v_b_775_){
_start:
{
uint8_t v___x_776_; 
v___x_776_ = lean_usize_dec_eq(v_i_773_, v_stop_774_);
if (v___x_776_ == 0)
{
lean_object* v___x_777_; uint64_t v___x_778_; uint64_t v___x_779_; size_t v___x_780_; size_t v___x_781_; 
v___x_777_ = lean_array_uget_borrowed(v_as_772_, v_i_773_);
v___x_778_ = l___private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27(v___x_777_);
v___x_779_ = lean_uint64_mix_hash(v_b_775_, v___x_778_);
v___x_780_ = ((size_t)1ULL);
v___x_781_ = lean_usize_add(v_i_773_, v___x_780_);
v_i_773_ = v___x_781_;
v_b_775_ = v___x_779_;
goto _start;
}
else
{
return v_b_775_;
}
}
}
LEAN_EXPORT uint64_t l___private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27(lean_object* v_x_783_){
_start:
{
switch(lean_obj_tag(v_x_783_))
{
case 0:
{
uint64_t v___x_784_; 
v___x_784_ = 11ULL;
return v___x_784_;
}
case 1:
{
uint8_t v_b_785_; 
v_b_785_ = lean_ctor_get_uint8(v_x_783_, 0);
if (v_b_785_ == 0)
{
uint64_t v___x_786_; 
v___x_786_ = 889925284873970544ULL;
return v___x_786_;
}
else
{
uint64_t v___x_787_; 
v___x_787_ = 7849220421742680397ULL;
return v___x_787_;
}
}
case 2:
{
lean_object* v_n_788_; uint64_t v___x_789_; uint64_t v___x_790_; uint64_t v___x_791_; 
v_n_788_ = lean_ctor_get(v_x_783_, 0);
v___x_789_ = 17ULL;
v___x_790_ = l_Lean_instHashableJsonNumber_hash(v_n_788_);
v___x_791_ = lean_uint64_mix_hash(v___x_789_, v___x_790_);
return v___x_791_;
}
case 3:
{
lean_object* v_s_792_; uint64_t v___x_793_; uint64_t v___x_794_; uint64_t v___x_795_; 
v_s_792_ = lean_ctor_get(v_x_783_, 0);
v___x_793_ = 19ULL;
v___x_794_ = lean_string_hash(v_s_792_);
v___x_795_ = lean_uint64_mix_hash(v___x_793_, v___x_794_);
return v___x_795_;
}
case 4:
{
lean_object* v_elems_796_; lean_object* v___x_797_; lean_object* v___x_798_; uint8_t v___x_799_; 
v_elems_796_ = lean_ctor_get(v_x_783_, 0);
v___x_797_ = lean_unsigned_to_nat(0u);
v___x_798_ = lean_array_get_size(v_elems_796_);
v___x_799_ = lean_nat_dec_lt(v___x_797_, v___x_798_);
if (v___x_799_ == 0)
{
uint64_t v___x_800_; 
v___x_800_ = 179905158410471120ULL;
return v___x_800_;
}
else
{
uint64_t v___x_801_; uint64_t v___x_802_; size_t v___x_803_; size_t v___x_804_; uint64_t v___x_805_; uint64_t v___x_806_; 
v___x_801_ = 23ULL;
v___x_802_ = 7ULL;
v___x_803_ = ((size_t)0ULL);
v___x_804_ = lean_usize_of_nat(v___x_798_);
v___x_805_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__0(v_elems_796_, v___x_803_, v___x_804_, v___x_802_);
v___x_806_ = lean_uint64_mix_hash(v___x_801_, v___x_805_);
return v___x_806_;
}
}
default: 
{
lean_object* v_kvPairs_807_; uint64_t v___x_808_; uint64_t v___x_809_; uint64_t v___x_810_; uint64_t v___x_811_; 
v_kvPairs_807_ = lean_ctor_get(v_x_783_, 0);
v___x_808_ = 29ULL;
v___x_809_ = 7ULL;
v___x_810_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__1_spec__1(v___x_809_, v_kvPairs_807_);
v___x_811_ = lean_uint64_mix_hash(v___x_808_, v___x_810_);
return v___x_811_;
}
}
}
}
LEAN_EXPORT uint64_t l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__1_spec__1(uint64_t v_init_812_, lean_object* v_x_813_){
_start:
{
if (lean_obj_tag(v_x_813_) == 0)
{
lean_object* v_k_814_; lean_object* v_v_815_; lean_object* v_l_816_; lean_object* v_r_817_; uint64_t v___x_818_; uint64_t v___x_819_; uint64_t v___x_820_; uint64_t v___x_821_; uint64_t v___x_822_; 
v_k_814_ = lean_ctor_get(v_x_813_, 1);
v_v_815_ = lean_ctor_get(v_x_813_, 2);
v_l_816_ = lean_ctor_get(v_x_813_, 3);
v_r_817_ = lean_ctor_get(v_x_813_, 4);
v___x_818_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__1_spec__1(v_init_812_, v_l_816_);
v___x_819_ = lean_string_hash(v_k_814_);
v___x_820_ = l___private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27(v_v_815_);
v___x_821_ = lean_uint64_mix_hash(v___x_819_, v___x_820_);
v___x_822_ = lean_uint64_mix_hash(v___x_818_, v___x_821_);
v_init_812_ = v___x_822_;
v_x_813_ = v_r_817_;
goto _start;
}
else
{
return v_init_812_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__1_spec__1___boxed(lean_object* v_init_824_, lean_object* v_x_825_){
_start:
{
uint64_t v_init_boxed_826_; uint64_t v_res_827_; lean_object* v_r_828_; 
v_init_boxed_826_ = lean_unbox_uint64(v_init_824_);
lean_dec_ref(v_init_824_);
v_res_827_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__1_spec__1(v_init_boxed_826_, v_x_825_);
lean_dec(v_x_825_);
v_r_828_ = lean_box_uint64(v_res_827_);
return v_r_828_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__0___boxed(lean_object* v_as_829_, lean_object* v_i_830_, lean_object* v_stop_831_, lean_object* v_b_832_){
_start:
{
size_t v_i_boxed_833_; size_t v_stop_boxed_834_; uint64_t v_b_boxed_835_; uint64_t v_res_836_; lean_object* v_r_837_; 
v_i_boxed_833_ = lean_unbox_usize(v_i_830_);
lean_dec(v_i_830_);
v_stop_boxed_834_ = lean_unbox_usize(v_stop_831_);
lean_dec(v_stop_831_);
v_b_boxed_835_ = lean_unbox_uint64(v_b_832_);
lean_dec_ref(v_b_832_);
v_res_836_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__0(v_as_829_, v_i_boxed_833_, v_stop_boxed_834_, v_b_boxed_835_);
lean_dec_ref(v_as_829_);
v_r_837_ = lean_box_uint64(v_res_836_);
return v_r_837_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27___boxed(lean_object* v_x_838_){
_start:
{
uint64_t v_res_839_; lean_object* v_r_840_; 
v_res_839_ = l___private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27(v_x_838_);
lean_dec(v_x_838_);
v_r_840_ = lean_box_uint64(v_res_839_);
return v_r_840_;
}
}
LEAN_EXPORT uint64_t l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__1(uint64_t v_init_841_, lean_object* v_t_842_){
_start:
{
uint64_t v___x_843_; 
v___x_843_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__1_spec__1(v_init_841_, v_t_842_);
return v___x_843_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__1___boxed(lean_object* v_init_844_, lean_object* v_t_845_){
_start:
{
uint64_t v_init_boxed_846_; uint64_t v_res_847_; lean_object* v_r_848_; 
v_init_boxed_846_ = lean_unbox_uint64(v_init_844_);
lean_dec_ref(v_init_844_);
v_res_847_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__1(v_init_boxed_846_, v_t_845_);
lean_dec(v_t_845_);
v_r_848_ = lean_box_uint64(v_res_847_);
return v_r_848_;
}
}
LEAN_EXPORT uint64_t l_Lean_Json_instHashable___private__1(lean_object* v_a_849_){
_start:
{
uint64_t v___x_850_; 
v___x_850_ = l___private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27(v_a_849_);
return v___x_850_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instHashable___private__1___boxed(lean_object* v_a_851_){
_start:
{
uint64_t v_res_852_; lean_object* v_r_853_; 
v_res_852_ = l_Lean_Json_instHashable___private__1(v_a_851_);
lean_dec(v_a_851_);
v_r_853_ = lean_box_uint64(v_res_852_);
return v_r_853_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_mkObj_spec__0___redArg(lean_object* v_k_856_, lean_object* v_v_857_, lean_object* v_t_858_){
_start:
{
if (lean_obj_tag(v_t_858_) == 0)
{
lean_object* v_size_859_; lean_object* v_k_860_; lean_object* v_v_861_; lean_object* v_l_862_; lean_object* v_r_863_; lean_object* v___x_865_; uint8_t v_isShared_866_; uint8_t v_isSharedCheck_1143_; 
v_size_859_ = lean_ctor_get(v_t_858_, 0);
v_k_860_ = lean_ctor_get(v_t_858_, 1);
v_v_861_ = lean_ctor_get(v_t_858_, 2);
v_l_862_ = lean_ctor_get(v_t_858_, 3);
v_r_863_ = lean_ctor_get(v_t_858_, 4);
v_isSharedCheck_1143_ = !lean_is_exclusive(v_t_858_);
if (v_isSharedCheck_1143_ == 0)
{
v___x_865_ = v_t_858_;
v_isShared_866_ = v_isSharedCheck_1143_;
goto v_resetjp_864_;
}
else
{
lean_inc(v_r_863_);
lean_inc(v_l_862_);
lean_inc(v_v_861_);
lean_inc(v_k_860_);
lean_inc(v_size_859_);
lean_dec(v_t_858_);
v___x_865_ = lean_box(0);
v_isShared_866_ = v_isSharedCheck_1143_;
goto v_resetjp_864_;
}
v_resetjp_864_:
{
uint8_t v___x_867_; 
v___x_867_ = lean_string_compare(v_k_856_, v_k_860_);
switch(v___x_867_)
{
case 0:
{
lean_object* v_impl_868_; lean_object* v___x_869_; 
lean_dec(v_size_859_);
v_impl_868_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_mkObj_spec__0___redArg(v_k_856_, v_v_857_, v_l_862_);
v___x_869_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_863_) == 0)
{
lean_object* v_size_870_; lean_object* v_size_871_; lean_object* v_k_872_; lean_object* v_v_873_; lean_object* v_l_874_; lean_object* v_r_875_; lean_object* v___x_876_; lean_object* v___x_877_; uint8_t v___x_878_; 
v_size_870_ = lean_ctor_get(v_r_863_, 0);
v_size_871_ = lean_ctor_get(v_impl_868_, 0);
v_k_872_ = lean_ctor_get(v_impl_868_, 1);
v_v_873_ = lean_ctor_get(v_impl_868_, 2);
v_l_874_ = lean_ctor_get(v_impl_868_, 3);
v_r_875_ = lean_ctor_get(v_impl_868_, 4);
lean_inc(v_r_875_);
v___x_876_ = lean_unsigned_to_nat(3u);
v___x_877_ = lean_nat_mul(v___x_876_, v_size_870_);
v___x_878_ = lean_nat_dec_lt(v___x_877_, v_size_871_);
lean_dec(v___x_877_);
if (v___x_878_ == 0)
{
lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_882_; 
lean_dec(v_r_875_);
v___x_879_ = lean_nat_add(v___x_869_, v_size_871_);
v___x_880_ = lean_nat_add(v___x_879_, v_size_870_);
lean_dec(v___x_879_);
if (v_isShared_866_ == 0)
{
lean_ctor_set(v___x_865_, 3, v_impl_868_);
lean_ctor_set(v___x_865_, 0, v___x_880_);
v___x_882_ = v___x_865_;
goto v_reusejp_881_;
}
else
{
lean_object* v_reuseFailAlloc_883_; 
v_reuseFailAlloc_883_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_883_, 0, v___x_880_);
lean_ctor_set(v_reuseFailAlloc_883_, 1, v_k_860_);
lean_ctor_set(v_reuseFailAlloc_883_, 2, v_v_861_);
lean_ctor_set(v_reuseFailAlloc_883_, 3, v_impl_868_);
lean_ctor_set(v_reuseFailAlloc_883_, 4, v_r_863_);
v___x_882_ = v_reuseFailAlloc_883_;
goto v_reusejp_881_;
}
v_reusejp_881_:
{
return v___x_882_;
}
}
else
{
lean_object* v___x_885_; uint8_t v_isShared_886_; uint8_t v_isSharedCheck_949_; 
lean_inc(v_l_874_);
lean_inc(v_v_873_);
lean_inc(v_k_872_);
lean_inc(v_size_871_);
v_isSharedCheck_949_ = !lean_is_exclusive(v_impl_868_);
if (v_isSharedCheck_949_ == 0)
{
lean_object* v_unused_950_; lean_object* v_unused_951_; lean_object* v_unused_952_; lean_object* v_unused_953_; lean_object* v_unused_954_; 
v_unused_950_ = lean_ctor_get(v_impl_868_, 4);
lean_dec(v_unused_950_);
v_unused_951_ = lean_ctor_get(v_impl_868_, 3);
lean_dec(v_unused_951_);
v_unused_952_ = lean_ctor_get(v_impl_868_, 2);
lean_dec(v_unused_952_);
v_unused_953_ = lean_ctor_get(v_impl_868_, 1);
lean_dec(v_unused_953_);
v_unused_954_ = lean_ctor_get(v_impl_868_, 0);
lean_dec(v_unused_954_);
v___x_885_ = v_impl_868_;
v_isShared_886_ = v_isSharedCheck_949_;
goto v_resetjp_884_;
}
else
{
lean_dec(v_impl_868_);
v___x_885_ = lean_box(0);
v_isShared_886_ = v_isSharedCheck_949_;
goto v_resetjp_884_;
}
v_resetjp_884_:
{
lean_object* v_size_887_; lean_object* v_size_888_; lean_object* v_k_889_; lean_object* v_v_890_; lean_object* v_l_891_; lean_object* v_r_892_; lean_object* v___x_893_; lean_object* v___x_894_; uint8_t v___x_895_; 
v_size_887_ = lean_ctor_get(v_l_874_, 0);
v_size_888_ = lean_ctor_get(v_r_875_, 0);
v_k_889_ = lean_ctor_get(v_r_875_, 1);
v_v_890_ = lean_ctor_get(v_r_875_, 2);
v_l_891_ = lean_ctor_get(v_r_875_, 3);
v_r_892_ = lean_ctor_get(v_r_875_, 4);
v___x_893_ = lean_unsigned_to_nat(2u);
v___x_894_ = lean_nat_mul(v___x_893_, v_size_887_);
v___x_895_ = lean_nat_dec_lt(v_size_888_, v___x_894_);
lean_dec(v___x_894_);
if (v___x_895_ == 0)
{
lean_object* v___x_897_; uint8_t v_isShared_898_; uint8_t v_isSharedCheck_924_; 
lean_inc(v_r_892_);
lean_inc(v_l_891_);
lean_inc(v_v_890_);
lean_inc(v_k_889_);
v_isSharedCheck_924_ = !lean_is_exclusive(v_r_875_);
if (v_isSharedCheck_924_ == 0)
{
lean_object* v_unused_925_; lean_object* v_unused_926_; lean_object* v_unused_927_; lean_object* v_unused_928_; lean_object* v_unused_929_; 
v_unused_925_ = lean_ctor_get(v_r_875_, 4);
lean_dec(v_unused_925_);
v_unused_926_ = lean_ctor_get(v_r_875_, 3);
lean_dec(v_unused_926_);
v_unused_927_ = lean_ctor_get(v_r_875_, 2);
lean_dec(v_unused_927_);
v_unused_928_ = lean_ctor_get(v_r_875_, 1);
lean_dec(v_unused_928_);
v_unused_929_ = lean_ctor_get(v_r_875_, 0);
lean_dec(v_unused_929_);
v___x_897_ = v_r_875_;
v_isShared_898_ = v_isSharedCheck_924_;
goto v_resetjp_896_;
}
else
{
lean_dec(v_r_875_);
v___x_897_ = lean_box(0);
v_isShared_898_ = v_isSharedCheck_924_;
goto v_resetjp_896_;
}
v_resetjp_896_:
{
lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___y_902_; lean_object* v___y_903_; lean_object* v___y_904_; lean_object* v___x_912_; lean_object* v___y_914_; 
v___x_899_ = lean_nat_add(v___x_869_, v_size_871_);
lean_dec(v_size_871_);
v___x_900_ = lean_nat_add(v___x_899_, v_size_870_);
lean_dec(v___x_899_);
v___x_912_ = lean_nat_add(v___x_869_, v_size_887_);
if (lean_obj_tag(v_l_891_) == 0)
{
lean_object* v_size_922_; 
v_size_922_ = lean_ctor_get(v_l_891_, 0);
lean_inc(v_size_922_);
v___y_914_ = v_size_922_;
goto v___jp_913_;
}
else
{
lean_object* v___x_923_; 
v___x_923_ = lean_unsigned_to_nat(0u);
v___y_914_ = v___x_923_;
goto v___jp_913_;
}
v___jp_901_:
{
lean_object* v___x_905_; lean_object* v___x_907_; 
v___x_905_ = lean_nat_add(v___y_903_, v___y_904_);
lean_dec(v___y_904_);
lean_dec(v___y_903_);
if (v_isShared_898_ == 0)
{
lean_ctor_set(v___x_897_, 4, v_r_863_);
lean_ctor_set(v___x_897_, 3, v_r_892_);
lean_ctor_set(v___x_897_, 2, v_v_861_);
lean_ctor_set(v___x_897_, 1, v_k_860_);
lean_ctor_set(v___x_897_, 0, v___x_905_);
v___x_907_ = v___x_897_;
goto v_reusejp_906_;
}
else
{
lean_object* v_reuseFailAlloc_911_; 
v_reuseFailAlloc_911_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_911_, 0, v___x_905_);
lean_ctor_set(v_reuseFailAlloc_911_, 1, v_k_860_);
lean_ctor_set(v_reuseFailAlloc_911_, 2, v_v_861_);
lean_ctor_set(v_reuseFailAlloc_911_, 3, v_r_892_);
lean_ctor_set(v_reuseFailAlloc_911_, 4, v_r_863_);
v___x_907_ = v_reuseFailAlloc_911_;
goto v_reusejp_906_;
}
v_reusejp_906_:
{
lean_object* v___x_909_; 
if (v_isShared_886_ == 0)
{
lean_ctor_set(v___x_885_, 4, v___x_907_);
lean_ctor_set(v___x_885_, 3, v___y_902_);
lean_ctor_set(v___x_885_, 2, v_v_890_);
lean_ctor_set(v___x_885_, 1, v_k_889_);
lean_ctor_set(v___x_885_, 0, v___x_900_);
v___x_909_ = v___x_885_;
goto v_reusejp_908_;
}
else
{
lean_object* v_reuseFailAlloc_910_; 
v_reuseFailAlloc_910_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_910_, 0, v___x_900_);
lean_ctor_set(v_reuseFailAlloc_910_, 1, v_k_889_);
lean_ctor_set(v_reuseFailAlloc_910_, 2, v_v_890_);
lean_ctor_set(v_reuseFailAlloc_910_, 3, v___y_902_);
lean_ctor_set(v_reuseFailAlloc_910_, 4, v___x_907_);
v___x_909_ = v_reuseFailAlloc_910_;
goto v_reusejp_908_;
}
v_reusejp_908_:
{
return v___x_909_;
}
}
}
v___jp_913_:
{
lean_object* v___x_915_; lean_object* v___x_917_; 
v___x_915_ = lean_nat_add(v___x_912_, v___y_914_);
lean_dec(v___y_914_);
lean_dec(v___x_912_);
if (v_isShared_866_ == 0)
{
lean_ctor_set(v___x_865_, 4, v_l_891_);
lean_ctor_set(v___x_865_, 3, v_l_874_);
lean_ctor_set(v___x_865_, 2, v_v_873_);
lean_ctor_set(v___x_865_, 1, v_k_872_);
lean_ctor_set(v___x_865_, 0, v___x_915_);
v___x_917_ = v___x_865_;
goto v_reusejp_916_;
}
else
{
lean_object* v_reuseFailAlloc_921_; 
v_reuseFailAlloc_921_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_921_, 0, v___x_915_);
lean_ctor_set(v_reuseFailAlloc_921_, 1, v_k_872_);
lean_ctor_set(v_reuseFailAlloc_921_, 2, v_v_873_);
lean_ctor_set(v_reuseFailAlloc_921_, 3, v_l_874_);
lean_ctor_set(v_reuseFailAlloc_921_, 4, v_l_891_);
v___x_917_ = v_reuseFailAlloc_921_;
goto v_reusejp_916_;
}
v_reusejp_916_:
{
lean_object* v___x_918_; 
v___x_918_ = lean_nat_add(v___x_869_, v_size_870_);
if (lean_obj_tag(v_r_892_) == 0)
{
lean_object* v_size_919_; 
v_size_919_ = lean_ctor_get(v_r_892_, 0);
lean_inc(v_size_919_);
v___y_902_ = v___x_917_;
v___y_903_ = v___x_918_;
v___y_904_ = v_size_919_;
goto v___jp_901_;
}
else
{
lean_object* v___x_920_; 
v___x_920_ = lean_unsigned_to_nat(0u);
v___y_902_ = v___x_917_;
v___y_903_ = v___x_918_;
v___y_904_ = v___x_920_;
goto v___jp_901_;
}
}
}
}
}
else
{
lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_935_; 
lean_del_object(v___x_865_);
v___x_930_ = lean_nat_add(v___x_869_, v_size_871_);
lean_dec(v_size_871_);
v___x_931_ = lean_nat_add(v___x_930_, v_size_870_);
lean_dec(v___x_930_);
v___x_932_ = lean_nat_add(v___x_869_, v_size_870_);
v___x_933_ = lean_nat_add(v___x_932_, v_size_888_);
lean_dec(v___x_932_);
lean_inc_ref(v_r_863_);
if (v_isShared_886_ == 0)
{
lean_ctor_set(v___x_885_, 4, v_r_863_);
lean_ctor_set(v___x_885_, 3, v_r_875_);
lean_ctor_set(v___x_885_, 2, v_v_861_);
lean_ctor_set(v___x_885_, 1, v_k_860_);
lean_ctor_set(v___x_885_, 0, v___x_933_);
v___x_935_ = v___x_885_;
goto v_reusejp_934_;
}
else
{
lean_object* v_reuseFailAlloc_948_; 
v_reuseFailAlloc_948_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_948_, 0, v___x_933_);
lean_ctor_set(v_reuseFailAlloc_948_, 1, v_k_860_);
lean_ctor_set(v_reuseFailAlloc_948_, 2, v_v_861_);
lean_ctor_set(v_reuseFailAlloc_948_, 3, v_r_875_);
lean_ctor_set(v_reuseFailAlloc_948_, 4, v_r_863_);
v___x_935_ = v_reuseFailAlloc_948_;
goto v_reusejp_934_;
}
v_reusejp_934_:
{
lean_object* v___x_937_; uint8_t v_isShared_938_; uint8_t v_isSharedCheck_942_; 
v_isSharedCheck_942_ = !lean_is_exclusive(v_r_863_);
if (v_isSharedCheck_942_ == 0)
{
lean_object* v_unused_943_; lean_object* v_unused_944_; lean_object* v_unused_945_; lean_object* v_unused_946_; lean_object* v_unused_947_; 
v_unused_943_ = lean_ctor_get(v_r_863_, 4);
lean_dec(v_unused_943_);
v_unused_944_ = lean_ctor_get(v_r_863_, 3);
lean_dec(v_unused_944_);
v_unused_945_ = lean_ctor_get(v_r_863_, 2);
lean_dec(v_unused_945_);
v_unused_946_ = lean_ctor_get(v_r_863_, 1);
lean_dec(v_unused_946_);
v_unused_947_ = lean_ctor_get(v_r_863_, 0);
lean_dec(v_unused_947_);
v___x_937_ = v_r_863_;
v_isShared_938_ = v_isSharedCheck_942_;
goto v_resetjp_936_;
}
else
{
lean_dec(v_r_863_);
v___x_937_ = lean_box(0);
v_isShared_938_ = v_isSharedCheck_942_;
goto v_resetjp_936_;
}
v_resetjp_936_:
{
lean_object* v___x_940_; 
if (v_isShared_938_ == 0)
{
lean_ctor_set(v___x_937_, 4, v___x_935_);
lean_ctor_set(v___x_937_, 3, v_l_874_);
lean_ctor_set(v___x_937_, 2, v_v_873_);
lean_ctor_set(v___x_937_, 1, v_k_872_);
lean_ctor_set(v___x_937_, 0, v___x_931_);
v___x_940_ = v___x_937_;
goto v_reusejp_939_;
}
else
{
lean_object* v_reuseFailAlloc_941_; 
v_reuseFailAlloc_941_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_941_, 0, v___x_931_);
lean_ctor_set(v_reuseFailAlloc_941_, 1, v_k_872_);
lean_ctor_set(v_reuseFailAlloc_941_, 2, v_v_873_);
lean_ctor_set(v_reuseFailAlloc_941_, 3, v_l_874_);
lean_ctor_set(v_reuseFailAlloc_941_, 4, v___x_935_);
v___x_940_ = v_reuseFailAlloc_941_;
goto v_reusejp_939_;
}
v_reusejp_939_:
{
return v___x_940_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_955_; 
v_l_955_ = lean_ctor_get(v_impl_868_, 3);
if (lean_obj_tag(v_l_955_) == 0)
{
lean_object* v_r_956_; lean_object* v_k_957_; lean_object* v_v_958_; lean_object* v___x_960_; uint8_t v_isShared_961_; uint8_t v_isSharedCheck_969_; 
lean_inc_ref(v_l_955_);
v_r_956_ = lean_ctor_get(v_impl_868_, 4);
v_k_957_ = lean_ctor_get(v_impl_868_, 1);
v_v_958_ = lean_ctor_get(v_impl_868_, 2);
v_isSharedCheck_969_ = !lean_is_exclusive(v_impl_868_);
if (v_isSharedCheck_969_ == 0)
{
lean_object* v_unused_970_; lean_object* v_unused_971_; 
v_unused_970_ = lean_ctor_get(v_impl_868_, 3);
lean_dec(v_unused_970_);
v_unused_971_ = lean_ctor_get(v_impl_868_, 0);
lean_dec(v_unused_971_);
v___x_960_ = v_impl_868_;
v_isShared_961_ = v_isSharedCheck_969_;
goto v_resetjp_959_;
}
else
{
lean_inc(v_r_956_);
lean_inc(v_v_958_);
lean_inc(v_k_957_);
lean_dec(v_impl_868_);
v___x_960_ = lean_box(0);
v_isShared_961_ = v_isSharedCheck_969_;
goto v_resetjp_959_;
}
v_resetjp_959_:
{
lean_object* v___x_962_; lean_object* v___x_964_; 
v___x_962_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_956_);
if (v_isShared_961_ == 0)
{
lean_ctor_set(v___x_960_, 3, v_r_956_);
lean_ctor_set(v___x_960_, 2, v_v_861_);
lean_ctor_set(v___x_960_, 1, v_k_860_);
lean_ctor_set(v___x_960_, 0, v___x_869_);
v___x_964_ = v___x_960_;
goto v_reusejp_963_;
}
else
{
lean_object* v_reuseFailAlloc_968_; 
v_reuseFailAlloc_968_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_968_, 0, v___x_869_);
lean_ctor_set(v_reuseFailAlloc_968_, 1, v_k_860_);
lean_ctor_set(v_reuseFailAlloc_968_, 2, v_v_861_);
lean_ctor_set(v_reuseFailAlloc_968_, 3, v_r_956_);
lean_ctor_set(v_reuseFailAlloc_968_, 4, v_r_956_);
v___x_964_ = v_reuseFailAlloc_968_;
goto v_reusejp_963_;
}
v_reusejp_963_:
{
lean_object* v___x_966_; 
if (v_isShared_866_ == 0)
{
lean_ctor_set(v___x_865_, 4, v___x_964_);
lean_ctor_set(v___x_865_, 3, v_l_955_);
lean_ctor_set(v___x_865_, 2, v_v_958_);
lean_ctor_set(v___x_865_, 1, v_k_957_);
lean_ctor_set(v___x_865_, 0, v___x_962_);
v___x_966_ = v___x_865_;
goto v_reusejp_965_;
}
else
{
lean_object* v_reuseFailAlloc_967_; 
v_reuseFailAlloc_967_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_967_, 0, v___x_962_);
lean_ctor_set(v_reuseFailAlloc_967_, 1, v_k_957_);
lean_ctor_set(v_reuseFailAlloc_967_, 2, v_v_958_);
lean_ctor_set(v_reuseFailAlloc_967_, 3, v_l_955_);
lean_ctor_set(v_reuseFailAlloc_967_, 4, v___x_964_);
v___x_966_ = v_reuseFailAlloc_967_;
goto v_reusejp_965_;
}
v_reusejp_965_:
{
return v___x_966_;
}
}
}
}
else
{
lean_object* v_r_972_; 
v_r_972_ = lean_ctor_get(v_impl_868_, 4);
lean_inc(v_r_972_);
if (lean_obj_tag(v_r_972_) == 0)
{
lean_object* v_k_973_; lean_object* v_v_974_; lean_object* v___x_976_; uint8_t v_isShared_977_; uint8_t v_isSharedCheck_997_; 
lean_inc(v_l_955_);
v_k_973_ = lean_ctor_get(v_impl_868_, 1);
v_v_974_ = lean_ctor_get(v_impl_868_, 2);
v_isSharedCheck_997_ = !lean_is_exclusive(v_impl_868_);
if (v_isSharedCheck_997_ == 0)
{
lean_object* v_unused_998_; lean_object* v_unused_999_; lean_object* v_unused_1000_; 
v_unused_998_ = lean_ctor_get(v_impl_868_, 4);
lean_dec(v_unused_998_);
v_unused_999_ = lean_ctor_get(v_impl_868_, 3);
lean_dec(v_unused_999_);
v_unused_1000_ = lean_ctor_get(v_impl_868_, 0);
lean_dec(v_unused_1000_);
v___x_976_ = v_impl_868_;
v_isShared_977_ = v_isSharedCheck_997_;
goto v_resetjp_975_;
}
else
{
lean_inc(v_v_974_);
lean_inc(v_k_973_);
lean_dec(v_impl_868_);
v___x_976_ = lean_box(0);
v_isShared_977_ = v_isSharedCheck_997_;
goto v_resetjp_975_;
}
v_resetjp_975_:
{
lean_object* v_k_978_; lean_object* v_v_979_; lean_object* v___x_981_; uint8_t v_isShared_982_; uint8_t v_isSharedCheck_993_; 
v_k_978_ = lean_ctor_get(v_r_972_, 1);
v_v_979_ = lean_ctor_get(v_r_972_, 2);
v_isSharedCheck_993_ = !lean_is_exclusive(v_r_972_);
if (v_isSharedCheck_993_ == 0)
{
lean_object* v_unused_994_; lean_object* v_unused_995_; lean_object* v_unused_996_; 
v_unused_994_ = lean_ctor_get(v_r_972_, 4);
lean_dec(v_unused_994_);
v_unused_995_ = lean_ctor_get(v_r_972_, 3);
lean_dec(v_unused_995_);
v_unused_996_ = lean_ctor_get(v_r_972_, 0);
lean_dec(v_unused_996_);
v___x_981_ = v_r_972_;
v_isShared_982_ = v_isSharedCheck_993_;
goto v_resetjp_980_;
}
else
{
lean_inc(v_v_979_);
lean_inc(v_k_978_);
lean_dec(v_r_972_);
v___x_981_ = lean_box(0);
v_isShared_982_ = v_isSharedCheck_993_;
goto v_resetjp_980_;
}
v_resetjp_980_:
{
lean_object* v___x_983_; lean_object* v___x_985_; 
v___x_983_ = lean_unsigned_to_nat(3u);
if (v_isShared_982_ == 0)
{
lean_ctor_set(v___x_981_, 4, v_l_955_);
lean_ctor_set(v___x_981_, 3, v_l_955_);
lean_ctor_set(v___x_981_, 2, v_v_974_);
lean_ctor_set(v___x_981_, 1, v_k_973_);
lean_ctor_set(v___x_981_, 0, v___x_869_);
v___x_985_ = v___x_981_;
goto v_reusejp_984_;
}
else
{
lean_object* v_reuseFailAlloc_992_; 
v_reuseFailAlloc_992_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_992_, 0, v___x_869_);
lean_ctor_set(v_reuseFailAlloc_992_, 1, v_k_973_);
lean_ctor_set(v_reuseFailAlloc_992_, 2, v_v_974_);
lean_ctor_set(v_reuseFailAlloc_992_, 3, v_l_955_);
lean_ctor_set(v_reuseFailAlloc_992_, 4, v_l_955_);
v___x_985_ = v_reuseFailAlloc_992_;
goto v_reusejp_984_;
}
v_reusejp_984_:
{
lean_object* v___x_987_; 
if (v_isShared_977_ == 0)
{
lean_ctor_set(v___x_976_, 4, v_l_955_);
lean_ctor_set(v___x_976_, 2, v_v_861_);
lean_ctor_set(v___x_976_, 1, v_k_860_);
lean_ctor_set(v___x_976_, 0, v___x_869_);
v___x_987_ = v___x_976_;
goto v_reusejp_986_;
}
else
{
lean_object* v_reuseFailAlloc_991_; 
v_reuseFailAlloc_991_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_991_, 0, v___x_869_);
lean_ctor_set(v_reuseFailAlloc_991_, 1, v_k_860_);
lean_ctor_set(v_reuseFailAlloc_991_, 2, v_v_861_);
lean_ctor_set(v_reuseFailAlloc_991_, 3, v_l_955_);
lean_ctor_set(v_reuseFailAlloc_991_, 4, v_l_955_);
v___x_987_ = v_reuseFailAlloc_991_;
goto v_reusejp_986_;
}
v_reusejp_986_:
{
lean_object* v___x_989_; 
if (v_isShared_866_ == 0)
{
lean_ctor_set(v___x_865_, 4, v___x_987_);
lean_ctor_set(v___x_865_, 3, v___x_985_);
lean_ctor_set(v___x_865_, 2, v_v_979_);
lean_ctor_set(v___x_865_, 1, v_k_978_);
lean_ctor_set(v___x_865_, 0, v___x_983_);
v___x_989_ = v___x_865_;
goto v_reusejp_988_;
}
else
{
lean_object* v_reuseFailAlloc_990_; 
v_reuseFailAlloc_990_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_990_, 0, v___x_983_);
lean_ctor_set(v_reuseFailAlloc_990_, 1, v_k_978_);
lean_ctor_set(v_reuseFailAlloc_990_, 2, v_v_979_);
lean_ctor_set(v_reuseFailAlloc_990_, 3, v___x_985_);
lean_ctor_set(v_reuseFailAlloc_990_, 4, v___x_987_);
v___x_989_ = v_reuseFailAlloc_990_;
goto v_reusejp_988_;
}
v_reusejp_988_:
{
return v___x_989_;
}
}
}
}
}
}
else
{
lean_object* v___x_1001_; lean_object* v___x_1003_; 
v___x_1001_ = lean_unsigned_to_nat(2u);
if (v_isShared_866_ == 0)
{
lean_ctor_set(v___x_865_, 4, v_r_972_);
lean_ctor_set(v___x_865_, 3, v_impl_868_);
lean_ctor_set(v___x_865_, 0, v___x_1001_);
v___x_1003_ = v___x_865_;
goto v_reusejp_1002_;
}
else
{
lean_object* v_reuseFailAlloc_1004_; 
v_reuseFailAlloc_1004_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1004_, 0, v___x_1001_);
lean_ctor_set(v_reuseFailAlloc_1004_, 1, v_k_860_);
lean_ctor_set(v_reuseFailAlloc_1004_, 2, v_v_861_);
lean_ctor_set(v_reuseFailAlloc_1004_, 3, v_impl_868_);
lean_ctor_set(v_reuseFailAlloc_1004_, 4, v_r_972_);
v___x_1003_ = v_reuseFailAlloc_1004_;
goto v_reusejp_1002_;
}
v_reusejp_1002_:
{
return v___x_1003_;
}
}
}
}
}
case 1:
{
lean_object* v___x_1006_; 
lean_dec(v_v_861_);
lean_dec(v_k_860_);
if (v_isShared_866_ == 0)
{
lean_ctor_set(v___x_865_, 2, v_v_857_);
lean_ctor_set(v___x_865_, 1, v_k_856_);
v___x_1006_ = v___x_865_;
goto v_reusejp_1005_;
}
else
{
lean_object* v_reuseFailAlloc_1007_; 
v_reuseFailAlloc_1007_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1007_, 0, v_size_859_);
lean_ctor_set(v_reuseFailAlloc_1007_, 1, v_k_856_);
lean_ctor_set(v_reuseFailAlloc_1007_, 2, v_v_857_);
lean_ctor_set(v_reuseFailAlloc_1007_, 3, v_l_862_);
lean_ctor_set(v_reuseFailAlloc_1007_, 4, v_r_863_);
v___x_1006_ = v_reuseFailAlloc_1007_;
goto v_reusejp_1005_;
}
v_reusejp_1005_:
{
return v___x_1006_;
}
}
default: 
{
lean_object* v_impl_1008_; lean_object* v___x_1009_; 
lean_dec(v_size_859_);
v_impl_1008_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_mkObj_spec__0___redArg(v_k_856_, v_v_857_, v_r_863_);
v___x_1009_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_862_) == 0)
{
lean_object* v_size_1010_; lean_object* v_size_1011_; lean_object* v_k_1012_; lean_object* v_v_1013_; lean_object* v_l_1014_; lean_object* v_r_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; uint8_t v___x_1018_; 
v_size_1010_ = lean_ctor_get(v_l_862_, 0);
v_size_1011_ = lean_ctor_get(v_impl_1008_, 0);
v_k_1012_ = lean_ctor_get(v_impl_1008_, 1);
v_v_1013_ = lean_ctor_get(v_impl_1008_, 2);
v_l_1014_ = lean_ctor_get(v_impl_1008_, 3);
lean_inc(v_l_1014_);
v_r_1015_ = lean_ctor_get(v_impl_1008_, 4);
v___x_1016_ = lean_unsigned_to_nat(3u);
v___x_1017_ = lean_nat_mul(v___x_1016_, v_size_1010_);
v___x_1018_ = lean_nat_dec_lt(v___x_1017_, v_size_1011_);
lean_dec(v___x_1017_);
if (v___x_1018_ == 0)
{
lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1022_; 
lean_dec(v_l_1014_);
v___x_1019_ = lean_nat_add(v___x_1009_, v_size_1010_);
v___x_1020_ = lean_nat_add(v___x_1019_, v_size_1011_);
lean_dec(v___x_1019_);
if (v_isShared_866_ == 0)
{
lean_ctor_set(v___x_865_, 4, v_impl_1008_);
lean_ctor_set(v___x_865_, 0, v___x_1020_);
v___x_1022_ = v___x_865_;
goto v_reusejp_1021_;
}
else
{
lean_object* v_reuseFailAlloc_1023_; 
v_reuseFailAlloc_1023_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1023_, 0, v___x_1020_);
lean_ctor_set(v_reuseFailAlloc_1023_, 1, v_k_860_);
lean_ctor_set(v_reuseFailAlloc_1023_, 2, v_v_861_);
lean_ctor_set(v_reuseFailAlloc_1023_, 3, v_l_862_);
lean_ctor_set(v_reuseFailAlloc_1023_, 4, v_impl_1008_);
v___x_1022_ = v_reuseFailAlloc_1023_;
goto v_reusejp_1021_;
}
v_reusejp_1021_:
{
return v___x_1022_;
}
}
else
{
lean_object* v___x_1025_; uint8_t v_isShared_1026_; uint8_t v_isSharedCheck_1087_; 
lean_inc(v_r_1015_);
lean_inc(v_v_1013_);
lean_inc(v_k_1012_);
lean_inc(v_size_1011_);
v_isSharedCheck_1087_ = !lean_is_exclusive(v_impl_1008_);
if (v_isSharedCheck_1087_ == 0)
{
lean_object* v_unused_1088_; lean_object* v_unused_1089_; lean_object* v_unused_1090_; lean_object* v_unused_1091_; lean_object* v_unused_1092_; 
v_unused_1088_ = lean_ctor_get(v_impl_1008_, 4);
lean_dec(v_unused_1088_);
v_unused_1089_ = lean_ctor_get(v_impl_1008_, 3);
lean_dec(v_unused_1089_);
v_unused_1090_ = lean_ctor_get(v_impl_1008_, 2);
lean_dec(v_unused_1090_);
v_unused_1091_ = lean_ctor_get(v_impl_1008_, 1);
lean_dec(v_unused_1091_);
v_unused_1092_ = lean_ctor_get(v_impl_1008_, 0);
lean_dec(v_unused_1092_);
v___x_1025_ = v_impl_1008_;
v_isShared_1026_ = v_isSharedCheck_1087_;
goto v_resetjp_1024_;
}
else
{
lean_dec(v_impl_1008_);
v___x_1025_ = lean_box(0);
v_isShared_1026_ = v_isSharedCheck_1087_;
goto v_resetjp_1024_;
}
v_resetjp_1024_:
{
lean_object* v_size_1027_; lean_object* v_k_1028_; lean_object* v_v_1029_; lean_object* v_l_1030_; lean_object* v_r_1031_; lean_object* v_size_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; uint8_t v___x_1035_; 
v_size_1027_ = lean_ctor_get(v_l_1014_, 0);
v_k_1028_ = lean_ctor_get(v_l_1014_, 1);
v_v_1029_ = lean_ctor_get(v_l_1014_, 2);
v_l_1030_ = lean_ctor_get(v_l_1014_, 3);
v_r_1031_ = lean_ctor_get(v_l_1014_, 4);
v_size_1032_ = lean_ctor_get(v_r_1015_, 0);
v___x_1033_ = lean_unsigned_to_nat(2u);
v___x_1034_ = lean_nat_mul(v___x_1033_, v_size_1032_);
v___x_1035_ = lean_nat_dec_lt(v_size_1027_, v___x_1034_);
lean_dec(v___x_1034_);
if (v___x_1035_ == 0)
{
lean_object* v___x_1037_; uint8_t v_isShared_1038_; uint8_t v_isSharedCheck_1063_; 
lean_inc(v_r_1031_);
lean_inc(v_l_1030_);
lean_inc(v_v_1029_);
lean_inc(v_k_1028_);
v_isSharedCheck_1063_ = !lean_is_exclusive(v_l_1014_);
if (v_isSharedCheck_1063_ == 0)
{
lean_object* v_unused_1064_; lean_object* v_unused_1065_; lean_object* v_unused_1066_; lean_object* v_unused_1067_; lean_object* v_unused_1068_; 
v_unused_1064_ = lean_ctor_get(v_l_1014_, 4);
lean_dec(v_unused_1064_);
v_unused_1065_ = lean_ctor_get(v_l_1014_, 3);
lean_dec(v_unused_1065_);
v_unused_1066_ = lean_ctor_get(v_l_1014_, 2);
lean_dec(v_unused_1066_);
v_unused_1067_ = lean_ctor_get(v_l_1014_, 1);
lean_dec(v_unused_1067_);
v_unused_1068_ = lean_ctor_get(v_l_1014_, 0);
lean_dec(v_unused_1068_);
v___x_1037_ = v_l_1014_;
v_isShared_1038_ = v_isSharedCheck_1063_;
goto v_resetjp_1036_;
}
else
{
lean_dec(v_l_1014_);
v___x_1037_ = lean_box(0);
v_isShared_1038_ = v_isSharedCheck_1063_;
goto v_resetjp_1036_;
}
v_resetjp_1036_:
{
lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___y_1042_; lean_object* v___y_1043_; lean_object* v___y_1044_; lean_object* v___y_1053_; 
v___x_1039_ = lean_nat_add(v___x_1009_, v_size_1010_);
v___x_1040_ = lean_nat_add(v___x_1039_, v_size_1011_);
lean_dec(v_size_1011_);
if (lean_obj_tag(v_l_1030_) == 0)
{
lean_object* v_size_1061_; 
v_size_1061_ = lean_ctor_get(v_l_1030_, 0);
lean_inc(v_size_1061_);
v___y_1053_ = v_size_1061_;
goto v___jp_1052_;
}
else
{
lean_object* v___x_1062_; 
v___x_1062_ = lean_unsigned_to_nat(0u);
v___y_1053_ = v___x_1062_;
goto v___jp_1052_;
}
v___jp_1041_:
{
lean_object* v___x_1045_; lean_object* v___x_1047_; 
v___x_1045_ = lean_nat_add(v___y_1042_, v___y_1044_);
lean_dec(v___y_1044_);
lean_dec(v___y_1042_);
if (v_isShared_1038_ == 0)
{
lean_ctor_set(v___x_1037_, 4, v_r_1015_);
lean_ctor_set(v___x_1037_, 3, v_r_1031_);
lean_ctor_set(v___x_1037_, 2, v_v_1013_);
lean_ctor_set(v___x_1037_, 1, v_k_1012_);
lean_ctor_set(v___x_1037_, 0, v___x_1045_);
v___x_1047_ = v___x_1037_;
goto v_reusejp_1046_;
}
else
{
lean_object* v_reuseFailAlloc_1051_; 
v_reuseFailAlloc_1051_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1051_, 0, v___x_1045_);
lean_ctor_set(v_reuseFailAlloc_1051_, 1, v_k_1012_);
lean_ctor_set(v_reuseFailAlloc_1051_, 2, v_v_1013_);
lean_ctor_set(v_reuseFailAlloc_1051_, 3, v_r_1031_);
lean_ctor_set(v_reuseFailAlloc_1051_, 4, v_r_1015_);
v___x_1047_ = v_reuseFailAlloc_1051_;
goto v_reusejp_1046_;
}
v_reusejp_1046_:
{
lean_object* v___x_1049_; 
if (v_isShared_1026_ == 0)
{
lean_ctor_set(v___x_1025_, 4, v___x_1047_);
lean_ctor_set(v___x_1025_, 3, v___y_1043_);
lean_ctor_set(v___x_1025_, 2, v_v_1029_);
lean_ctor_set(v___x_1025_, 1, v_k_1028_);
lean_ctor_set(v___x_1025_, 0, v___x_1040_);
v___x_1049_ = v___x_1025_;
goto v_reusejp_1048_;
}
else
{
lean_object* v_reuseFailAlloc_1050_; 
v_reuseFailAlloc_1050_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1050_, 0, v___x_1040_);
lean_ctor_set(v_reuseFailAlloc_1050_, 1, v_k_1028_);
lean_ctor_set(v_reuseFailAlloc_1050_, 2, v_v_1029_);
lean_ctor_set(v_reuseFailAlloc_1050_, 3, v___y_1043_);
lean_ctor_set(v_reuseFailAlloc_1050_, 4, v___x_1047_);
v___x_1049_ = v_reuseFailAlloc_1050_;
goto v_reusejp_1048_;
}
v_reusejp_1048_:
{
return v___x_1049_;
}
}
}
v___jp_1052_:
{
lean_object* v___x_1054_; lean_object* v___x_1056_; 
v___x_1054_ = lean_nat_add(v___x_1039_, v___y_1053_);
lean_dec(v___y_1053_);
lean_dec(v___x_1039_);
if (v_isShared_866_ == 0)
{
lean_ctor_set(v___x_865_, 4, v_l_1030_);
lean_ctor_set(v___x_865_, 0, v___x_1054_);
v___x_1056_ = v___x_865_;
goto v_reusejp_1055_;
}
else
{
lean_object* v_reuseFailAlloc_1060_; 
v_reuseFailAlloc_1060_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1060_, 0, v___x_1054_);
lean_ctor_set(v_reuseFailAlloc_1060_, 1, v_k_860_);
lean_ctor_set(v_reuseFailAlloc_1060_, 2, v_v_861_);
lean_ctor_set(v_reuseFailAlloc_1060_, 3, v_l_862_);
lean_ctor_set(v_reuseFailAlloc_1060_, 4, v_l_1030_);
v___x_1056_ = v_reuseFailAlloc_1060_;
goto v_reusejp_1055_;
}
v_reusejp_1055_:
{
lean_object* v___x_1057_; 
v___x_1057_ = lean_nat_add(v___x_1009_, v_size_1032_);
if (lean_obj_tag(v_r_1031_) == 0)
{
lean_object* v_size_1058_; 
v_size_1058_ = lean_ctor_get(v_r_1031_, 0);
lean_inc(v_size_1058_);
v___y_1042_ = v___x_1057_;
v___y_1043_ = v___x_1056_;
v___y_1044_ = v_size_1058_;
goto v___jp_1041_;
}
else
{
lean_object* v___x_1059_; 
v___x_1059_ = lean_unsigned_to_nat(0u);
v___y_1042_ = v___x_1057_;
v___y_1043_ = v___x_1056_;
v___y_1044_ = v___x_1059_;
goto v___jp_1041_;
}
}
}
}
}
else
{
lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1073_; 
lean_del_object(v___x_865_);
v___x_1069_ = lean_nat_add(v___x_1009_, v_size_1010_);
v___x_1070_ = lean_nat_add(v___x_1069_, v_size_1011_);
lean_dec(v_size_1011_);
v___x_1071_ = lean_nat_add(v___x_1069_, v_size_1027_);
lean_dec(v___x_1069_);
lean_inc_ref(v_l_862_);
if (v_isShared_1026_ == 0)
{
lean_ctor_set(v___x_1025_, 4, v_l_1014_);
lean_ctor_set(v___x_1025_, 3, v_l_862_);
lean_ctor_set(v___x_1025_, 2, v_v_861_);
lean_ctor_set(v___x_1025_, 1, v_k_860_);
lean_ctor_set(v___x_1025_, 0, v___x_1071_);
v___x_1073_ = v___x_1025_;
goto v_reusejp_1072_;
}
else
{
lean_object* v_reuseFailAlloc_1086_; 
v_reuseFailAlloc_1086_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1086_, 0, v___x_1071_);
lean_ctor_set(v_reuseFailAlloc_1086_, 1, v_k_860_);
lean_ctor_set(v_reuseFailAlloc_1086_, 2, v_v_861_);
lean_ctor_set(v_reuseFailAlloc_1086_, 3, v_l_862_);
lean_ctor_set(v_reuseFailAlloc_1086_, 4, v_l_1014_);
v___x_1073_ = v_reuseFailAlloc_1086_;
goto v_reusejp_1072_;
}
v_reusejp_1072_:
{
lean_object* v___x_1075_; uint8_t v_isShared_1076_; uint8_t v_isSharedCheck_1080_; 
v_isSharedCheck_1080_ = !lean_is_exclusive(v_l_862_);
if (v_isSharedCheck_1080_ == 0)
{
lean_object* v_unused_1081_; lean_object* v_unused_1082_; lean_object* v_unused_1083_; lean_object* v_unused_1084_; lean_object* v_unused_1085_; 
v_unused_1081_ = lean_ctor_get(v_l_862_, 4);
lean_dec(v_unused_1081_);
v_unused_1082_ = lean_ctor_get(v_l_862_, 3);
lean_dec(v_unused_1082_);
v_unused_1083_ = lean_ctor_get(v_l_862_, 2);
lean_dec(v_unused_1083_);
v_unused_1084_ = lean_ctor_get(v_l_862_, 1);
lean_dec(v_unused_1084_);
v_unused_1085_ = lean_ctor_get(v_l_862_, 0);
lean_dec(v_unused_1085_);
v___x_1075_ = v_l_862_;
v_isShared_1076_ = v_isSharedCheck_1080_;
goto v_resetjp_1074_;
}
else
{
lean_dec(v_l_862_);
v___x_1075_ = lean_box(0);
v_isShared_1076_ = v_isSharedCheck_1080_;
goto v_resetjp_1074_;
}
v_resetjp_1074_:
{
lean_object* v___x_1078_; 
if (v_isShared_1076_ == 0)
{
lean_ctor_set(v___x_1075_, 4, v_r_1015_);
lean_ctor_set(v___x_1075_, 3, v___x_1073_);
lean_ctor_set(v___x_1075_, 2, v_v_1013_);
lean_ctor_set(v___x_1075_, 1, v_k_1012_);
lean_ctor_set(v___x_1075_, 0, v___x_1070_);
v___x_1078_ = v___x_1075_;
goto v_reusejp_1077_;
}
else
{
lean_object* v_reuseFailAlloc_1079_; 
v_reuseFailAlloc_1079_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1079_, 0, v___x_1070_);
lean_ctor_set(v_reuseFailAlloc_1079_, 1, v_k_1012_);
lean_ctor_set(v_reuseFailAlloc_1079_, 2, v_v_1013_);
lean_ctor_set(v_reuseFailAlloc_1079_, 3, v___x_1073_);
lean_ctor_set(v_reuseFailAlloc_1079_, 4, v_r_1015_);
v___x_1078_ = v_reuseFailAlloc_1079_;
goto v_reusejp_1077_;
}
v_reusejp_1077_:
{
return v___x_1078_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_1093_; 
v_l_1093_ = lean_ctor_get(v_impl_1008_, 3);
lean_inc(v_l_1093_);
if (lean_obj_tag(v_l_1093_) == 0)
{
lean_object* v_r_1094_; lean_object* v_k_1095_; lean_object* v_v_1096_; lean_object* v___x_1098_; uint8_t v_isShared_1099_; uint8_t v_isSharedCheck_1119_; 
v_r_1094_ = lean_ctor_get(v_impl_1008_, 4);
v_k_1095_ = lean_ctor_get(v_impl_1008_, 1);
v_v_1096_ = lean_ctor_get(v_impl_1008_, 2);
v_isSharedCheck_1119_ = !lean_is_exclusive(v_impl_1008_);
if (v_isSharedCheck_1119_ == 0)
{
lean_object* v_unused_1120_; lean_object* v_unused_1121_; 
v_unused_1120_ = lean_ctor_get(v_impl_1008_, 3);
lean_dec(v_unused_1120_);
v_unused_1121_ = lean_ctor_get(v_impl_1008_, 0);
lean_dec(v_unused_1121_);
v___x_1098_ = v_impl_1008_;
v_isShared_1099_ = v_isSharedCheck_1119_;
goto v_resetjp_1097_;
}
else
{
lean_inc(v_r_1094_);
lean_inc(v_v_1096_);
lean_inc(v_k_1095_);
lean_dec(v_impl_1008_);
v___x_1098_ = lean_box(0);
v_isShared_1099_ = v_isSharedCheck_1119_;
goto v_resetjp_1097_;
}
v_resetjp_1097_:
{
lean_object* v_k_1100_; lean_object* v_v_1101_; lean_object* v___x_1103_; uint8_t v_isShared_1104_; uint8_t v_isSharedCheck_1115_; 
v_k_1100_ = lean_ctor_get(v_l_1093_, 1);
v_v_1101_ = lean_ctor_get(v_l_1093_, 2);
v_isSharedCheck_1115_ = !lean_is_exclusive(v_l_1093_);
if (v_isSharedCheck_1115_ == 0)
{
lean_object* v_unused_1116_; lean_object* v_unused_1117_; lean_object* v_unused_1118_; 
v_unused_1116_ = lean_ctor_get(v_l_1093_, 4);
lean_dec(v_unused_1116_);
v_unused_1117_ = lean_ctor_get(v_l_1093_, 3);
lean_dec(v_unused_1117_);
v_unused_1118_ = lean_ctor_get(v_l_1093_, 0);
lean_dec(v_unused_1118_);
v___x_1103_ = v_l_1093_;
v_isShared_1104_ = v_isSharedCheck_1115_;
goto v_resetjp_1102_;
}
else
{
lean_inc(v_v_1101_);
lean_inc(v_k_1100_);
lean_dec(v_l_1093_);
v___x_1103_ = lean_box(0);
v_isShared_1104_ = v_isSharedCheck_1115_;
goto v_resetjp_1102_;
}
v_resetjp_1102_:
{
lean_object* v___x_1105_; lean_object* v___x_1107_; 
v___x_1105_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_1094_, 2);
if (v_isShared_1104_ == 0)
{
lean_ctor_set(v___x_1103_, 4, v_r_1094_);
lean_ctor_set(v___x_1103_, 3, v_r_1094_);
lean_ctor_set(v___x_1103_, 2, v_v_861_);
lean_ctor_set(v___x_1103_, 1, v_k_860_);
lean_ctor_set(v___x_1103_, 0, v___x_1009_);
v___x_1107_ = v___x_1103_;
goto v_reusejp_1106_;
}
else
{
lean_object* v_reuseFailAlloc_1114_; 
v_reuseFailAlloc_1114_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1114_, 0, v___x_1009_);
lean_ctor_set(v_reuseFailAlloc_1114_, 1, v_k_860_);
lean_ctor_set(v_reuseFailAlloc_1114_, 2, v_v_861_);
lean_ctor_set(v_reuseFailAlloc_1114_, 3, v_r_1094_);
lean_ctor_set(v_reuseFailAlloc_1114_, 4, v_r_1094_);
v___x_1107_ = v_reuseFailAlloc_1114_;
goto v_reusejp_1106_;
}
v_reusejp_1106_:
{
lean_object* v___x_1109_; 
lean_inc(v_r_1094_);
if (v_isShared_1099_ == 0)
{
lean_ctor_set(v___x_1098_, 3, v_r_1094_);
lean_ctor_set(v___x_1098_, 0, v___x_1009_);
v___x_1109_ = v___x_1098_;
goto v_reusejp_1108_;
}
else
{
lean_object* v_reuseFailAlloc_1113_; 
v_reuseFailAlloc_1113_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1113_, 0, v___x_1009_);
lean_ctor_set(v_reuseFailAlloc_1113_, 1, v_k_1095_);
lean_ctor_set(v_reuseFailAlloc_1113_, 2, v_v_1096_);
lean_ctor_set(v_reuseFailAlloc_1113_, 3, v_r_1094_);
lean_ctor_set(v_reuseFailAlloc_1113_, 4, v_r_1094_);
v___x_1109_ = v_reuseFailAlloc_1113_;
goto v_reusejp_1108_;
}
v_reusejp_1108_:
{
lean_object* v___x_1111_; 
if (v_isShared_866_ == 0)
{
lean_ctor_set(v___x_865_, 4, v___x_1109_);
lean_ctor_set(v___x_865_, 3, v___x_1107_);
lean_ctor_set(v___x_865_, 2, v_v_1101_);
lean_ctor_set(v___x_865_, 1, v_k_1100_);
lean_ctor_set(v___x_865_, 0, v___x_1105_);
v___x_1111_ = v___x_865_;
goto v_reusejp_1110_;
}
else
{
lean_object* v_reuseFailAlloc_1112_; 
v_reuseFailAlloc_1112_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1112_, 0, v___x_1105_);
lean_ctor_set(v_reuseFailAlloc_1112_, 1, v_k_1100_);
lean_ctor_set(v_reuseFailAlloc_1112_, 2, v_v_1101_);
lean_ctor_set(v_reuseFailAlloc_1112_, 3, v___x_1107_);
lean_ctor_set(v_reuseFailAlloc_1112_, 4, v___x_1109_);
v___x_1111_ = v_reuseFailAlloc_1112_;
goto v_reusejp_1110_;
}
v_reusejp_1110_:
{
return v___x_1111_;
}
}
}
}
}
}
else
{
lean_object* v_r_1122_; 
v_r_1122_ = lean_ctor_get(v_impl_1008_, 4);
lean_inc(v_r_1122_);
if (lean_obj_tag(v_r_1122_) == 0)
{
lean_object* v_k_1123_; lean_object* v_v_1124_; lean_object* v___x_1126_; uint8_t v_isShared_1127_; uint8_t v_isSharedCheck_1135_; 
v_k_1123_ = lean_ctor_get(v_impl_1008_, 1);
v_v_1124_ = lean_ctor_get(v_impl_1008_, 2);
v_isSharedCheck_1135_ = !lean_is_exclusive(v_impl_1008_);
if (v_isSharedCheck_1135_ == 0)
{
lean_object* v_unused_1136_; lean_object* v_unused_1137_; lean_object* v_unused_1138_; 
v_unused_1136_ = lean_ctor_get(v_impl_1008_, 4);
lean_dec(v_unused_1136_);
v_unused_1137_ = lean_ctor_get(v_impl_1008_, 3);
lean_dec(v_unused_1137_);
v_unused_1138_ = lean_ctor_get(v_impl_1008_, 0);
lean_dec(v_unused_1138_);
v___x_1126_ = v_impl_1008_;
v_isShared_1127_ = v_isSharedCheck_1135_;
goto v_resetjp_1125_;
}
else
{
lean_inc(v_v_1124_);
lean_inc(v_k_1123_);
lean_dec(v_impl_1008_);
v___x_1126_ = lean_box(0);
v_isShared_1127_ = v_isSharedCheck_1135_;
goto v_resetjp_1125_;
}
v_resetjp_1125_:
{
lean_object* v___x_1128_; lean_object* v___x_1130_; 
v___x_1128_ = lean_unsigned_to_nat(3u);
if (v_isShared_1127_ == 0)
{
lean_ctor_set(v___x_1126_, 4, v_l_1093_);
lean_ctor_set(v___x_1126_, 2, v_v_861_);
lean_ctor_set(v___x_1126_, 1, v_k_860_);
lean_ctor_set(v___x_1126_, 0, v___x_1009_);
v___x_1130_ = v___x_1126_;
goto v_reusejp_1129_;
}
else
{
lean_object* v_reuseFailAlloc_1134_; 
v_reuseFailAlloc_1134_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1134_, 0, v___x_1009_);
lean_ctor_set(v_reuseFailAlloc_1134_, 1, v_k_860_);
lean_ctor_set(v_reuseFailAlloc_1134_, 2, v_v_861_);
lean_ctor_set(v_reuseFailAlloc_1134_, 3, v_l_1093_);
lean_ctor_set(v_reuseFailAlloc_1134_, 4, v_l_1093_);
v___x_1130_ = v_reuseFailAlloc_1134_;
goto v_reusejp_1129_;
}
v_reusejp_1129_:
{
lean_object* v___x_1132_; 
if (v_isShared_866_ == 0)
{
lean_ctor_set(v___x_865_, 4, v_r_1122_);
lean_ctor_set(v___x_865_, 3, v___x_1130_);
lean_ctor_set(v___x_865_, 2, v_v_1124_);
lean_ctor_set(v___x_865_, 1, v_k_1123_);
lean_ctor_set(v___x_865_, 0, v___x_1128_);
v___x_1132_ = v___x_865_;
goto v_reusejp_1131_;
}
else
{
lean_object* v_reuseFailAlloc_1133_; 
v_reuseFailAlloc_1133_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1133_, 0, v___x_1128_);
lean_ctor_set(v_reuseFailAlloc_1133_, 1, v_k_1123_);
lean_ctor_set(v_reuseFailAlloc_1133_, 2, v_v_1124_);
lean_ctor_set(v_reuseFailAlloc_1133_, 3, v___x_1130_);
lean_ctor_set(v_reuseFailAlloc_1133_, 4, v_r_1122_);
v___x_1132_ = v_reuseFailAlloc_1133_;
goto v_reusejp_1131_;
}
v_reusejp_1131_:
{
return v___x_1132_;
}
}
}
}
else
{
lean_object* v___x_1139_; lean_object* v___x_1141_; 
v___x_1139_ = lean_unsigned_to_nat(2u);
if (v_isShared_866_ == 0)
{
lean_ctor_set(v___x_865_, 4, v_impl_1008_);
lean_ctor_set(v___x_865_, 3, v_r_1122_);
lean_ctor_set(v___x_865_, 0, v___x_1139_);
v___x_1141_ = v___x_865_;
goto v_reusejp_1140_;
}
else
{
lean_object* v_reuseFailAlloc_1142_; 
v_reuseFailAlloc_1142_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1142_, 0, v___x_1139_);
lean_ctor_set(v_reuseFailAlloc_1142_, 1, v_k_860_);
lean_ctor_set(v_reuseFailAlloc_1142_, 2, v_v_861_);
lean_ctor_set(v_reuseFailAlloc_1142_, 3, v_r_1122_);
lean_ctor_set(v_reuseFailAlloc_1142_, 4, v_impl_1008_);
v___x_1141_ = v_reuseFailAlloc_1142_;
goto v_reusejp_1140_;
}
v_reusejp_1140_:
{
return v___x_1141_;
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
lean_object* v___x_1144_; lean_object* v___x_1145_; 
v___x_1144_ = lean_unsigned_to_nat(1u);
v___x_1145_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1145_, 0, v___x_1144_);
lean_ctor_set(v___x_1145_, 1, v_k_856_);
lean_ctor_set(v___x_1145_, 2, v_v_857_);
lean_ctor_set(v___x_1145_, 3, v_t_858_);
lean_ctor_set(v___x_1145_, 4, v_t_858_);
return v___x_1145_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1___redArg(lean_object* v_as_x27_1146_, lean_object* v_b_1147_){
_start:
{
if (lean_obj_tag(v_as_x27_1146_) == 0)
{
return v_b_1147_;
}
else
{
lean_object* v_head_1148_; lean_object* v_tail_1149_; lean_object* v_fst_1150_; lean_object* v_snd_1151_; lean_object* v_r_1152_; 
v_head_1148_ = lean_ctor_get(v_as_x27_1146_, 0);
v_tail_1149_ = lean_ctor_get(v_as_x27_1146_, 1);
v_fst_1150_ = lean_ctor_get(v_head_1148_, 0);
v_snd_1151_ = lean_ctor_get(v_head_1148_, 1);
lean_inc(v_snd_1151_);
lean_inc(v_fst_1150_);
v_r_1152_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_mkObj_spec__0___redArg(v_fst_1150_, v_snd_1151_, v_b_1147_);
v_as_x27_1146_ = v_tail_1149_;
v_b_1147_ = v_r_1152_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1___redArg___boxed(lean_object* v_as_x27_1154_, lean_object* v_b_1155_){
_start:
{
lean_object* v_res_1156_; 
v_res_1156_ = l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1___redArg(v_as_x27_1154_, v_b_1155_);
lean_dec(v_as_x27_1154_);
return v_res_1156_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_mkObj(lean_object* v_o_1157_){
_start:
{
lean_object* v_r_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; 
v_r_1158_ = lean_box(1);
v___x_1159_ = l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1___redArg(v_o_1157_, v_r_1158_);
v___x_1160_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_1160_, 0, v___x_1159_);
return v___x_1160_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_mkObj___boxed(lean_object* v_o_1161_){
_start:
{
lean_object* v_res_1162_; 
v_res_1162_ = l_Lean_Json_mkObj(v_o_1161_);
lean_dec(v_o_1161_);
return v_res_1162_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_mkObj_spec__0(lean_object* v_00_u03b2_1163_, lean_object* v_k_1164_, lean_object* v_v_1165_, lean_object* v_t_1166_, lean_object* v_hl_1167_){
_start:
{
lean_object* v___x_1168_; 
v___x_1168_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_mkObj_spec__0___redArg(v_k_1164_, v_v_1165_, v_t_1166_);
return v___x_1168_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1(lean_object* v_as_1169_, lean_object* v_as_x27_1170_, lean_object* v_b_1171_, lean_object* v_a_1172_){
_start:
{
lean_object* v___x_1173_; 
v___x_1173_ = l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1___redArg(v_as_x27_1170_, v_b_1171_);
return v___x_1173_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1___boxed(lean_object* v_as_1174_, lean_object* v_as_x27_1175_, lean_object* v_b_1176_, lean_object* v_a_1177_){
_start:
{
lean_object* v_res_1178_; 
v_res_1178_ = l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1(v_as_1174_, v_as_x27_1175_, v_b_1176_, v_a_1177_);
lean_dec(v_as_x27_1175_);
lean_dec(v_as_1174_);
return v_res_1178_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instCoeNat___lam__0(lean_object* v_n_1179_){
_start:
{
lean_object* v___x_1180_; lean_object* v___x_1181_; 
v___x_1180_ = l_Lean_JsonNumber_fromNat(v_n_1179_);
v___x_1181_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1181_, 0, v___x_1180_);
return v___x_1181_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instCoeInt___lam__0(lean_object* v_n_1184_){
_start:
{
lean_object* v___x_1185_; lean_object* v___x_1186_; 
v___x_1185_ = l_Lean_JsonNumber_fromInt(v_n_1184_);
v___x_1186_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1186_, 0, v___x_1185_);
return v___x_1186_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instCoeString___lam__0(lean_object* v_s_1189_){
_start:
{
lean_object* v___x_1190_; 
v___x_1190_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1190_, 0, v_s_1189_);
return v___x_1190_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instCoeBool___lam__0(uint8_t v_b_1193_){
_start:
{
lean_object* v___x_1194_; 
v___x_1194_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1194_, 0, v_b_1193_);
return v___x_1194_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instCoeBool___lam__0___boxed(lean_object* v_b_1195_){
_start:
{
uint8_t v_b_boxed_1196_; lean_object* v_res_1197_; 
v_b_boxed_1196_ = lean_unbox(v_b_1195_);
v_res_1197_ = l_Lean_Json_instCoeBool___lam__0(v_b_boxed_1196_);
return v_res_1197_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instOfNat(lean_object* v_n_1200_){
_start:
{
lean_object* v___x_1201_; lean_object* v___x_1202_; 
v___x_1201_ = l_Lean_JsonNumber_fromNat(v_n_1200_);
v___x_1202_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1202_, 0, v___x_1201_);
return v___x_1202_;
}
}
LEAN_EXPORT uint8_t l_Lean_Json_isNull(lean_object* v_x_1203_){
_start:
{
if (lean_obj_tag(v_x_1203_) == 0)
{
uint8_t v___x_1204_; 
v___x_1204_ = 1;
return v___x_1204_;
}
else
{
uint8_t v___x_1205_; 
v___x_1205_ = 0;
return v___x_1205_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_isNull___boxed(lean_object* v_x_1206_){
_start:
{
uint8_t v_res_1207_; lean_object* v_r_1208_; 
v_res_1207_ = l_Lean_Json_isNull(v_x_1206_);
lean_dec(v_x_1206_);
v_r_1208_ = lean_box(v_res_1207_);
return v_r_1208_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObj_x3f(lean_object* v_x_1212_){
_start:
{
if (lean_obj_tag(v_x_1212_) == 5)
{
lean_object* v_kvPairs_1213_; lean_object* v___x_1215_; uint8_t v_isShared_1216_; uint8_t v_isSharedCheck_1220_; 
v_kvPairs_1213_ = lean_ctor_get(v_x_1212_, 0);
v_isSharedCheck_1220_ = !lean_is_exclusive(v_x_1212_);
if (v_isSharedCheck_1220_ == 0)
{
v___x_1215_ = v_x_1212_;
v_isShared_1216_ = v_isSharedCheck_1220_;
goto v_resetjp_1214_;
}
else
{
lean_inc(v_kvPairs_1213_);
lean_dec(v_x_1212_);
v___x_1215_ = lean_box(0);
v_isShared_1216_ = v_isSharedCheck_1220_;
goto v_resetjp_1214_;
}
v_resetjp_1214_:
{
lean_object* v___x_1218_; 
if (v_isShared_1216_ == 0)
{
lean_ctor_set_tag(v___x_1215_, 1);
v___x_1218_ = v___x_1215_;
goto v_reusejp_1217_;
}
else
{
lean_object* v_reuseFailAlloc_1219_; 
v_reuseFailAlloc_1219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1219_, 0, v_kvPairs_1213_);
v___x_1218_ = v_reuseFailAlloc_1219_;
goto v_reusejp_1217_;
}
v_reusejp_1217_:
{
return v___x_1218_;
}
}
}
else
{
lean_object* v___x_1221_; 
lean_dec(v_x_1212_);
v___x_1221_ = ((lean_object*)(l_Lean_Json_getObj_x3f___closed__1));
return v___x_1221_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getArr_x3f(lean_object* v_x_1225_){
_start:
{
if (lean_obj_tag(v_x_1225_) == 4)
{
lean_object* v_elems_1226_; lean_object* v___x_1228_; uint8_t v_isShared_1229_; uint8_t v_isSharedCheck_1233_; 
v_elems_1226_ = lean_ctor_get(v_x_1225_, 0);
v_isSharedCheck_1233_ = !lean_is_exclusive(v_x_1225_);
if (v_isSharedCheck_1233_ == 0)
{
v___x_1228_ = v_x_1225_;
v_isShared_1229_ = v_isSharedCheck_1233_;
goto v_resetjp_1227_;
}
else
{
lean_inc(v_elems_1226_);
lean_dec(v_x_1225_);
v___x_1228_ = lean_box(0);
v_isShared_1229_ = v_isSharedCheck_1233_;
goto v_resetjp_1227_;
}
v_resetjp_1227_:
{
lean_object* v___x_1231_; 
if (v_isShared_1229_ == 0)
{
lean_ctor_set_tag(v___x_1228_, 1);
v___x_1231_ = v___x_1228_;
goto v_reusejp_1230_;
}
else
{
lean_object* v_reuseFailAlloc_1232_; 
v_reuseFailAlloc_1232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1232_, 0, v_elems_1226_);
v___x_1231_ = v_reuseFailAlloc_1232_;
goto v_reusejp_1230_;
}
v_reusejp_1230_:
{
return v___x_1231_;
}
}
}
else
{
lean_object* v___x_1234_; 
lean_dec(v_x_1225_);
v___x_1234_ = ((lean_object*)(l_Lean_Json_getArr_x3f___closed__1));
return v___x_1234_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getStr_x3f(lean_object* v_x_1238_){
_start:
{
if (lean_obj_tag(v_x_1238_) == 3)
{
lean_object* v_s_1239_; lean_object* v___x_1241_; uint8_t v_isShared_1242_; uint8_t v_isSharedCheck_1246_; 
v_s_1239_ = lean_ctor_get(v_x_1238_, 0);
v_isSharedCheck_1246_ = !lean_is_exclusive(v_x_1238_);
if (v_isSharedCheck_1246_ == 0)
{
v___x_1241_ = v_x_1238_;
v_isShared_1242_ = v_isSharedCheck_1246_;
goto v_resetjp_1240_;
}
else
{
lean_inc(v_s_1239_);
lean_dec(v_x_1238_);
v___x_1241_ = lean_box(0);
v_isShared_1242_ = v_isSharedCheck_1246_;
goto v_resetjp_1240_;
}
v_resetjp_1240_:
{
lean_object* v___x_1244_; 
if (v_isShared_1242_ == 0)
{
lean_ctor_set_tag(v___x_1241_, 1);
v___x_1244_ = v___x_1241_;
goto v_reusejp_1243_;
}
else
{
lean_object* v_reuseFailAlloc_1245_; 
v_reuseFailAlloc_1245_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1245_, 0, v_s_1239_);
v___x_1244_ = v_reuseFailAlloc_1245_;
goto v_reusejp_1243_;
}
v_reusejp_1243_:
{
return v___x_1244_;
}
}
}
else
{
lean_object* v___x_1247_; 
lean_dec(v_x_1238_);
v___x_1247_ = ((lean_object*)(l_Lean_Json_getStr_x3f___closed__1));
return v___x_1247_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getNat_x3f(lean_object* v_x_1251_){
_start:
{
if (lean_obj_tag(v_x_1251_) == 2)
{
lean_object* v_n_1254_; lean_object* v___x_1256_; uint8_t v_isShared_1257_; uint8_t v_isSharedCheck_1268_; 
v_n_1254_ = lean_ctor_get(v_x_1251_, 0);
v_isSharedCheck_1268_ = !lean_is_exclusive(v_x_1251_);
if (v_isSharedCheck_1268_ == 0)
{
v___x_1256_ = v_x_1251_;
v_isShared_1257_ = v_isSharedCheck_1268_;
goto v_resetjp_1255_;
}
else
{
lean_inc(v_n_1254_);
lean_dec(v_x_1251_);
v___x_1256_ = lean_box(0);
v_isShared_1257_ = v_isSharedCheck_1268_;
goto v_resetjp_1255_;
}
v_resetjp_1255_:
{
lean_object* v_mantissa_1258_; lean_object* v_exponent_1259_; lean_object* v_natZero_1260_; lean_object* v_intZero_1261_; uint8_t v_isNeg_1262_; 
v_mantissa_1258_ = lean_ctor_get(v_n_1254_, 0);
lean_inc(v_mantissa_1258_);
v_exponent_1259_ = lean_ctor_get(v_n_1254_, 1);
lean_inc(v_exponent_1259_);
lean_dec_ref(v_n_1254_);
v_natZero_1260_ = lean_unsigned_to_nat(0u);
v_intZero_1261_ = lean_obj_once(&l_Lean_instHashableJsonNumber_hash___closed__0, &l_Lean_instHashableJsonNumber_hash___closed__0_once, _init_l_Lean_instHashableJsonNumber_hash___closed__0);
v_isNeg_1262_ = lean_int_dec_lt(v_mantissa_1258_, v_intZero_1261_);
if (v_isNeg_1262_ == 0)
{
uint8_t v___x_1263_; 
v___x_1263_ = lean_nat_dec_eq(v_exponent_1259_, v_natZero_1260_);
lean_dec(v_exponent_1259_);
if (v___x_1263_ == 0)
{
lean_dec(v_mantissa_1258_);
lean_del_object(v___x_1256_);
goto v___jp_1252_;
}
else
{
lean_object* v_a_1264_; lean_object* v___x_1266_; 
v_a_1264_ = lean_nat_abs(v_mantissa_1258_);
lean_dec(v_mantissa_1258_);
if (v_isShared_1257_ == 0)
{
lean_ctor_set_tag(v___x_1256_, 1);
lean_ctor_set(v___x_1256_, 0, v_a_1264_);
v___x_1266_ = v___x_1256_;
goto v_reusejp_1265_;
}
else
{
lean_object* v_reuseFailAlloc_1267_; 
v_reuseFailAlloc_1267_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1267_, 0, v_a_1264_);
v___x_1266_ = v_reuseFailAlloc_1267_;
goto v_reusejp_1265_;
}
v_reusejp_1265_:
{
return v___x_1266_;
}
}
}
else
{
lean_dec(v_exponent_1259_);
lean_dec(v_mantissa_1258_);
lean_del_object(v___x_1256_);
goto v___jp_1252_;
}
}
}
else
{
lean_dec(v_x_1251_);
goto v___jp_1252_;
}
v___jp_1252_:
{
lean_object* v___x_1253_; 
v___x_1253_ = ((lean_object*)(l_Lean_Json_getNat_x3f___closed__1));
return v___x_1253_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getInt_x3f(lean_object* v_x_1272_){
_start:
{
if (lean_obj_tag(v_x_1272_) == 2)
{
lean_object* v_n_1275_; lean_object* v___x_1277_; uint8_t v_isShared_1278_; uint8_t v_isSharedCheck_1286_; 
v_n_1275_ = lean_ctor_get(v_x_1272_, 0);
v_isSharedCheck_1286_ = !lean_is_exclusive(v_x_1272_);
if (v_isSharedCheck_1286_ == 0)
{
v___x_1277_ = v_x_1272_;
v_isShared_1278_ = v_isSharedCheck_1286_;
goto v_resetjp_1276_;
}
else
{
lean_inc(v_n_1275_);
lean_dec(v_x_1272_);
v___x_1277_ = lean_box(0);
v_isShared_1278_ = v_isSharedCheck_1286_;
goto v_resetjp_1276_;
}
v_resetjp_1276_:
{
lean_object* v_mantissa_1279_; lean_object* v_exponent_1280_; lean_object* v___x_1281_; uint8_t v___x_1282_; 
v_mantissa_1279_ = lean_ctor_get(v_n_1275_, 0);
lean_inc(v_mantissa_1279_);
v_exponent_1280_ = lean_ctor_get(v_n_1275_, 1);
lean_inc(v_exponent_1280_);
lean_dec_ref(v_n_1275_);
v___x_1281_ = lean_unsigned_to_nat(0u);
v___x_1282_ = lean_nat_dec_eq(v_exponent_1280_, v___x_1281_);
lean_dec(v_exponent_1280_);
if (v___x_1282_ == 0)
{
lean_dec(v_mantissa_1279_);
lean_del_object(v___x_1277_);
goto v___jp_1273_;
}
else
{
lean_object* v___x_1284_; 
if (v_isShared_1278_ == 0)
{
lean_ctor_set_tag(v___x_1277_, 1);
lean_ctor_set(v___x_1277_, 0, v_mantissa_1279_);
v___x_1284_ = v___x_1277_;
goto v_reusejp_1283_;
}
else
{
lean_object* v_reuseFailAlloc_1285_; 
v_reuseFailAlloc_1285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1285_, 0, v_mantissa_1279_);
v___x_1284_ = v_reuseFailAlloc_1285_;
goto v_reusejp_1283_;
}
v_reusejp_1283_:
{
return v___x_1284_;
}
}
}
}
else
{
lean_dec(v_x_1272_);
goto v___jp_1273_;
}
v___jp_1273_:
{
lean_object* v___x_1274_; 
v___x_1274_ = ((lean_object*)(l_Lean_Json_getInt_x3f___closed__1));
return v___x_1274_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getBool_x3f(lean_object* v_x_1290_){
_start:
{
if (lean_obj_tag(v_x_1290_) == 1)
{
uint8_t v_b_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; 
v_b_1291_ = lean_ctor_get_uint8(v_x_1290_, 0);
v___x_1292_ = lean_box(v_b_1291_);
v___x_1293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1293_, 0, v___x_1292_);
return v___x_1293_;
}
else
{
lean_object* v___x_1294_; 
v___x_1294_ = ((lean_object*)(l_Lean_Json_getBool_x3f___closed__1));
return v___x_1294_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getBool_x3f___boxed(lean_object* v_x_1295_){
_start:
{
lean_object* v_res_1296_; 
v_res_1296_ = l_Lean_Json_getBool_x3f(v_x_1295_);
lean_dec(v_x_1295_);
return v_res_1296_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getNum_x3f(lean_object* v_x_1300_){
_start:
{
if (lean_obj_tag(v_x_1300_) == 2)
{
lean_object* v_n_1301_; lean_object* v___x_1303_; uint8_t v_isShared_1304_; uint8_t v_isSharedCheck_1308_; 
v_n_1301_ = lean_ctor_get(v_x_1300_, 0);
v_isSharedCheck_1308_ = !lean_is_exclusive(v_x_1300_);
if (v_isSharedCheck_1308_ == 0)
{
v___x_1303_ = v_x_1300_;
v_isShared_1304_ = v_isSharedCheck_1308_;
goto v_resetjp_1302_;
}
else
{
lean_inc(v_n_1301_);
lean_dec(v_x_1300_);
v___x_1303_ = lean_box(0);
v_isShared_1304_ = v_isSharedCheck_1308_;
goto v_resetjp_1302_;
}
v_resetjp_1302_:
{
lean_object* v___x_1306_; 
if (v_isShared_1304_ == 0)
{
lean_ctor_set_tag(v___x_1303_, 1);
v___x_1306_ = v___x_1303_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1307_; 
v_reuseFailAlloc_1307_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1307_, 0, v_n_1301_);
v___x_1306_ = v_reuseFailAlloc_1307_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
return v___x_1306_;
}
}
}
else
{
lean_object* v___x_1309_; 
lean_dec(v_x_1300_);
v___x_1309_ = ((lean_object*)(l_Lean_Json_getNum_x3f___closed__1));
return v___x_1309_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjVal_x3f(lean_object* v_x_1313_, lean_object* v_x_1314_){
_start:
{
if (lean_obj_tag(v_x_1313_) == 5)
{
lean_object* v_kvPairs_1315_; lean_object* v___x_1317_; uint8_t v_isShared_1318_; uint8_t v_isSharedCheck_1333_; 
v_kvPairs_1315_ = lean_ctor_get(v_x_1313_, 0);
v_isSharedCheck_1333_ = !lean_is_exclusive(v_x_1313_);
if (v_isSharedCheck_1333_ == 0)
{
v___x_1317_ = v_x_1313_;
v_isShared_1318_ = v_isSharedCheck_1333_;
goto v_resetjp_1316_;
}
else
{
lean_inc(v_kvPairs_1315_);
lean_dec(v_x_1313_);
v___x_1317_ = lean_box(0);
v_isShared_1318_ = v_isSharedCheck_1333_;
goto v_resetjp_1316_;
}
v_resetjp_1316_:
{
lean_object* v___x_1319_; 
v___x_1319_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__2___redArg(v_kvPairs_1315_, v_x_1314_);
lean_dec(v_kvPairs_1315_);
if (lean_obj_tag(v___x_1319_) == 0)
{
lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1323_; 
v___x_1320_ = ((lean_object*)(l_Lean_Json_getObjVal_x3f___closed__0));
v___x_1321_ = lean_string_append(v___x_1320_, v_x_1314_);
if (v_isShared_1318_ == 0)
{
lean_ctor_set_tag(v___x_1317_, 0);
lean_ctor_set(v___x_1317_, 0, v___x_1321_);
v___x_1323_ = v___x_1317_;
goto v_reusejp_1322_;
}
else
{
lean_object* v_reuseFailAlloc_1324_; 
v_reuseFailAlloc_1324_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1324_, 0, v___x_1321_);
v___x_1323_ = v_reuseFailAlloc_1324_;
goto v_reusejp_1322_;
}
v_reusejp_1322_:
{
return v___x_1323_;
}
}
else
{
lean_object* v_val_1325_; lean_object* v___x_1327_; uint8_t v_isShared_1328_; uint8_t v_isSharedCheck_1332_; 
lean_del_object(v___x_1317_);
v_val_1325_ = lean_ctor_get(v___x_1319_, 0);
v_isSharedCheck_1332_ = !lean_is_exclusive(v___x_1319_);
if (v_isSharedCheck_1332_ == 0)
{
v___x_1327_ = v___x_1319_;
v_isShared_1328_ = v_isSharedCheck_1332_;
goto v_resetjp_1326_;
}
else
{
lean_inc(v_val_1325_);
lean_dec(v___x_1319_);
v___x_1327_ = lean_box(0);
v_isShared_1328_ = v_isSharedCheck_1332_;
goto v_resetjp_1326_;
}
v_resetjp_1326_:
{
lean_object* v___x_1330_; 
if (v_isShared_1328_ == 0)
{
v___x_1330_ = v___x_1327_;
goto v_reusejp_1329_;
}
else
{
lean_object* v_reuseFailAlloc_1331_; 
v_reuseFailAlloc_1331_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1331_, 0, v_val_1325_);
v___x_1330_ = v_reuseFailAlloc_1331_;
goto v_reusejp_1329_;
}
v_reusejp_1329_:
{
return v___x_1330_;
}
}
}
}
}
else
{
lean_object* v___x_1334_; 
lean_dec(v_x_1313_);
v___x_1334_ = ((lean_object*)(l_Lean_Json_getObjVal_x3f___closed__1));
return v___x_1334_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjVal_x3f___boxed(lean_object* v_x_1335_, lean_object* v_x_1336_){
_start:
{
lean_object* v_res_1337_; 
v_res_1337_ = l_Lean_Json_getObjVal_x3f(v_x_1335_, v_x_1336_);
lean_dec_ref(v_x_1336_);
return v_res_1337_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getArrVal_x3f(lean_object* v_x_1341_, lean_object* v_x_1342_){
_start:
{
if (lean_obj_tag(v_x_1341_) == 4)
{
lean_object* v_elems_1343_; lean_object* v___x_1345_; uint8_t v_isShared_1346_; uint8_t v_isSharedCheck_1359_; 
v_elems_1343_ = lean_ctor_get(v_x_1341_, 0);
v_isSharedCheck_1359_ = !lean_is_exclusive(v_x_1341_);
if (v_isSharedCheck_1359_ == 0)
{
v___x_1345_ = v_x_1341_;
v_isShared_1346_ = v_isSharedCheck_1359_;
goto v_resetjp_1344_;
}
else
{
lean_inc(v_elems_1343_);
lean_dec(v_x_1341_);
v___x_1345_ = lean_box(0);
v_isShared_1346_ = v_isSharedCheck_1359_;
goto v_resetjp_1344_;
}
v_resetjp_1344_:
{
lean_object* v___x_1347_; uint8_t v___x_1348_; 
v___x_1347_ = lean_array_get_size(v_elems_1343_);
v___x_1348_ = lean_nat_dec_lt(v_x_1342_, v___x_1347_);
if (v___x_1348_ == 0)
{
lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1353_; 
lean_dec_ref(v_elems_1343_);
v___x_1349_ = ((lean_object*)(l_Lean_Json_getArrVal_x3f___closed__0));
v___x_1350_ = l_Nat_reprFast(v_x_1342_);
v___x_1351_ = lean_string_append(v___x_1349_, v___x_1350_);
lean_dec_ref(v___x_1350_);
if (v_isShared_1346_ == 0)
{
lean_ctor_set_tag(v___x_1345_, 0);
lean_ctor_set(v___x_1345_, 0, v___x_1351_);
v___x_1353_ = v___x_1345_;
goto v_reusejp_1352_;
}
else
{
lean_object* v_reuseFailAlloc_1354_; 
v_reuseFailAlloc_1354_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1354_, 0, v___x_1351_);
v___x_1353_ = v_reuseFailAlloc_1354_;
goto v_reusejp_1352_;
}
v_reusejp_1352_:
{
return v___x_1353_;
}
}
else
{
lean_object* v___x_1355_; lean_object* v___x_1357_; 
v___x_1355_ = lean_array_fget(v_elems_1343_, v_x_1342_);
lean_dec_ref(v_elems_1343_);
if (v_isShared_1346_ == 0)
{
lean_ctor_set_tag(v___x_1345_, 1);
lean_ctor_set(v___x_1345_, 0, v___x_1355_);
v___x_1357_ = v___x_1345_;
goto v_reusejp_1356_;
}
else
{
lean_object* v_reuseFailAlloc_1358_; 
v_reuseFailAlloc_1358_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1358_, 0, v___x_1355_);
v___x_1357_ = v_reuseFailAlloc_1358_;
goto v_reusejp_1356_;
}
v_reusejp_1356_:
{
return v___x_1357_;
}
}
}
}
else
{
lean_object* v___x_1360_; 
lean_dec(v_x_1341_);
v___x_1360_ = ((lean_object*)(l_Lean_Json_getArrVal_x3f___closed__1));
return v___x_1360_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getArrVal_x3f___boxed(lean_object* v_x_1361_, lean_object* v_x_1362_){
_start:
{
lean_object* v_res_1363_; 
v_res_1363_ = l_Lean_Json_getArrVal_x3f(v_x_1361_, v_x_1362_);
lean_dec(v_x_1362_);
return v_res_1363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValD(lean_object* v_j_1364_, lean_object* v_k_1365_){
_start:
{
lean_object* v___x_1366_; 
v___x_1366_ = l_Lean_Json_getObjVal_x3f(v_j_1364_, v_k_1365_);
if (lean_obj_tag(v___x_1366_) == 0)
{
lean_object* v___x_1367_; 
lean_dec_ref_known(v___x_1366_, 1);
v___x_1367_ = lean_box(0);
return v___x_1367_;
}
else
{
lean_object* v_a_1368_; 
v_a_1368_ = lean_ctor_get(v___x_1366_, 0);
lean_inc(v_a_1368_);
lean_dec_ref_known(v___x_1366_, 1);
return v_a_1368_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValD___boxed(lean_object* v_j_1369_, lean_object* v_k_1370_){
_start:
{
lean_object* v_res_1371_; 
v_res_1371_ = l_Lean_Json_getObjValD(v_j_1369_, v_k_1370_);
lean_dec_ref(v_k_1370_);
return v_res_1371_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Json_setObjVal_x21_spec__1(lean_object* v_msg_1372_){
_start:
{
lean_object* v___x_1373_; lean_object* v___x_1374_; 
v___x_1373_ = lean_box(0);
v___x_1374_ = lean_panic_fn_borrowed(v___x_1373_, v_msg_1372_);
return v___x_1374_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0_spec__0___redArg(lean_object* v_msg_1375_){
_start:
{
lean_object* v___x_1376_; lean_object* v___x_1377_; 
v___x_1376_ = lean_box(1);
v___x_1377_ = lean_panic_fn_borrowed(v___x_1376_, v_msg_1375_);
return v___x_1377_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; 
v___x_1381_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__2));
v___x_1382_ = lean_unsigned_to_nat(35u);
v___x_1383_ = lean_unsigned_to_nat(182u);
v___x_1384_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__1));
v___x_1385_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__0));
v___x_1386_ = l_mkPanicMessageWithDecl(v___x_1385_, v___x_1384_, v___x_1383_, v___x_1382_, v___x_1381_);
return v___x_1386_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; 
v___x_1387_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__2));
v___x_1388_ = lean_unsigned_to_nat(21u);
v___x_1389_ = lean_unsigned_to_nat(183u);
v___x_1390_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__1));
v___x_1391_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__0));
v___x_1392_ = l_mkPanicMessageWithDecl(v___x_1391_, v___x_1390_, v___x_1389_, v___x_1388_, v___x_1387_);
return v___x_1392_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__7(void){
_start:
{
lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; 
v___x_1395_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__6));
v___x_1396_ = lean_unsigned_to_nat(35u);
v___x_1397_ = lean_unsigned_to_nat(276u);
v___x_1398_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__5));
v___x_1399_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__0));
v___x_1400_ = l_mkPanicMessageWithDecl(v___x_1399_, v___x_1398_, v___x_1397_, v___x_1396_, v___x_1395_);
return v___x_1400_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__8(void){
_start:
{
lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; 
v___x_1401_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__6));
v___x_1402_ = lean_unsigned_to_nat(21u);
v___x_1403_ = lean_unsigned_to_nat(277u);
v___x_1404_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__5));
v___x_1405_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__0));
v___x_1406_ = l_mkPanicMessageWithDecl(v___x_1405_, v___x_1404_, v___x_1403_, v___x_1402_, v___x_1401_);
return v___x_1406_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg(lean_object* v_k_1407_, lean_object* v_v_1408_, lean_object* v_t_1409_){
_start:
{
if (lean_obj_tag(v_t_1409_) == 0)
{
lean_object* v_size_1410_; lean_object* v_k_1411_; lean_object* v_v_1412_; lean_object* v_l_1413_; lean_object* v_r_1414_; lean_object* v___x_1416_; uint8_t v_isShared_1417_; uint8_t v_isSharedCheck_1770_; 
v_size_1410_ = lean_ctor_get(v_t_1409_, 0);
v_k_1411_ = lean_ctor_get(v_t_1409_, 1);
v_v_1412_ = lean_ctor_get(v_t_1409_, 2);
v_l_1413_ = lean_ctor_get(v_t_1409_, 3);
v_r_1414_ = lean_ctor_get(v_t_1409_, 4);
v_isSharedCheck_1770_ = !lean_is_exclusive(v_t_1409_);
if (v_isSharedCheck_1770_ == 0)
{
v___x_1416_ = v_t_1409_;
v_isShared_1417_ = v_isSharedCheck_1770_;
goto v_resetjp_1415_;
}
else
{
lean_inc(v_r_1414_);
lean_inc(v_l_1413_);
lean_inc(v_v_1412_);
lean_inc(v_k_1411_);
lean_inc(v_size_1410_);
lean_dec(v_t_1409_);
v___x_1416_ = lean_box(0);
v_isShared_1417_ = v_isSharedCheck_1770_;
goto v_resetjp_1415_;
}
v_resetjp_1415_:
{
uint8_t v___x_1418_; 
v___x_1418_ = lean_string_compare(v_k_1407_, v_k_1411_);
switch(v___x_1418_)
{
case 0:
{
lean_object* v___x_1419_; 
lean_dec(v_size_1410_);
v___x_1419_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg(v_k_1407_, v_v_1408_, v_l_1413_);
if (lean_obj_tag(v_r_1414_) == 0)
{
if (lean_obj_tag(v___x_1419_) == 0)
{
lean_object* v_size_1420_; lean_object* v_size_1421_; lean_object* v_k_1422_; lean_object* v_v_1423_; lean_object* v_l_1424_; lean_object* v_r_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; uint8_t v___x_1428_; 
v_size_1420_ = lean_ctor_get(v_r_1414_, 0);
v_size_1421_ = lean_ctor_get(v___x_1419_, 0);
v_k_1422_ = lean_ctor_get(v___x_1419_, 1);
v_v_1423_ = lean_ctor_get(v___x_1419_, 2);
v_l_1424_ = lean_ctor_get(v___x_1419_, 3);
v_r_1425_ = lean_ctor_get(v___x_1419_, 4);
lean_inc(v_r_1425_);
v___x_1426_ = lean_unsigned_to_nat(3u);
v___x_1427_ = lean_nat_mul(v___x_1426_, v_size_1420_);
v___x_1428_ = lean_nat_dec_lt(v___x_1427_, v_size_1421_);
lean_dec(v___x_1427_);
if (v___x_1428_ == 0)
{
lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1433_; 
lean_dec(v_r_1425_);
v___x_1429_ = lean_unsigned_to_nat(1u);
v___x_1430_ = lean_nat_add(v___x_1429_, v_size_1421_);
v___x_1431_ = lean_nat_add(v___x_1430_, v_size_1420_);
lean_dec(v___x_1430_);
if (v_isShared_1417_ == 0)
{
lean_ctor_set(v___x_1416_, 3, v___x_1419_);
lean_ctor_set(v___x_1416_, 0, v___x_1431_);
v___x_1433_ = v___x_1416_;
goto v_reusejp_1432_;
}
else
{
lean_object* v_reuseFailAlloc_1434_; 
v_reuseFailAlloc_1434_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1434_, 0, v___x_1431_);
lean_ctor_set(v_reuseFailAlloc_1434_, 1, v_k_1411_);
lean_ctor_set(v_reuseFailAlloc_1434_, 2, v_v_1412_);
lean_ctor_set(v_reuseFailAlloc_1434_, 3, v___x_1419_);
lean_ctor_set(v_reuseFailAlloc_1434_, 4, v_r_1414_);
v___x_1433_ = v_reuseFailAlloc_1434_;
goto v_reusejp_1432_;
}
v_reusejp_1432_:
{
return v___x_1433_;
}
}
else
{
lean_object* v___x_1436_; uint8_t v_isShared_1437_; uint8_t v_isSharedCheck_1506_; 
lean_inc(v_l_1424_);
lean_inc(v_v_1423_);
lean_inc(v_k_1422_);
lean_inc(v_size_1421_);
v_isSharedCheck_1506_ = !lean_is_exclusive(v___x_1419_);
if (v_isSharedCheck_1506_ == 0)
{
lean_object* v_unused_1507_; lean_object* v_unused_1508_; lean_object* v_unused_1509_; lean_object* v_unused_1510_; lean_object* v_unused_1511_; 
v_unused_1507_ = lean_ctor_get(v___x_1419_, 4);
lean_dec(v_unused_1507_);
v_unused_1508_ = lean_ctor_get(v___x_1419_, 3);
lean_dec(v_unused_1508_);
v_unused_1509_ = lean_ctor_get(v___x_1419_, 2);
lean_dec(v_unused_1509_);
v_unused_1510_ = lean_ctor_get(v___x_1419_, 1);
lean_dec(v_unused_1510_);
v_unused_1511_ = lean_ctor_get(v___x_1419_, 0);
lean_dec(v_unused_1511_);
v___x_1436_ = v___x_1419_;
v_isShared_1437_ = v_isSharedCheck_1506_;
goto v_resetjp_1435_;
}
else
{
lean_dec(v___x_1419_);
v___x_1436_ = lean_box(0);
v_isShared_1437_ = v_isSharedCheck_1506_;
goto v_resetjp_1435_;
}
v_resetjp_1435_:
{
if (lean_obj_tag(v_l_1424_) == 0)
{
if (lean_obj_tag(v_r_1425_) == 0)
{
lean_object* v_size_1438_; lean_object* v_size_1439_; lean_object* v_k_1440_; lean_object* v_v_1441_; lean_object* v_l_1442_; lean_object* v_r_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; uint8_t v___x_1446_; 
v_size_1438_ = lean_ctor_get(v_l_1424_, 0);
v_size_1439_ = lean_ctor_get(v_r_1425_, 0);
v_k_1440_ = lean_ctor_get(v_r_1425_, 1);
v_v_1441_ = lean_ctor_get(v_r_1425_, 2);
v_l_1442_ = lean_ctor_get(v_r_1425_, 3);
v_r_1443_ = lean_ctor_get(v_r_1425_, 4);
v___x_1444_ = lean_unsigned_to_nat(2u);
v___x_1445_ = lean_nat_mul(v___x_1444_, v_size_1438_);
v___x_1446_ = lean_nat_dec_lt(v_size_1439_, v___x_1445_);
lean_dec(v___x_1445_);
if (v___x_1446_ == 0)
{
lean_object* v___x_1448_; uint8_t v_isShared_1449_; uint8_t v_isSharedCheck_1476_; 
lean_inc(v_r_1443_);
lean_inc(v_l_1442_);
lean_inc(v_v_1441_);
lean_inc(v_k_1440_);
v_isSharedCheck_1476_ = !lean_is_exclusive(v_r_1425_);
if (v_isSharedCheck_1476_ == 0)
{
lean_object* v_unused_1477_; lean_object* v_unused_1478_; lean_object* v_unused_1479_; lean_object* v_unused_1480_; lean_object* v_unused_1481_; 
v_unused_1477_ = lean_ctor_get(v_r_1425_, 4);
lean_dec(v_unused_1477_);
v_unused_1478_ = lean_ctor_get(v_r_1425_, 3);
lean_dec(v_unused_1478_);
v_unused_1479_ = lean_ctor_get(v_r_1425_, 2);
lean_dec(v_unused_1479_);
v_unused_1480_ = lean_ctor_get(v_r_1425_, 1);
lean_dec(v_unused_1480_);
v_unused_1481_ = lean_ctor_get(v_r_1425_, 0);
lean_dec(v_unused_1481_);
v___x_1448_ = v_r_1425_;
v_isShared_1449_ = v_isSharedCheck_1476_;
goto v_resetjp_1447_;
}
else
{
lean_dec(v_r_1425_);
v___x_1448_ = lean_box(0);
v_isShared_1449_ = v_isSharedCheck_1476_;
goto v_resetjp_1447_;
}
v_resetjp_1447_:
{
lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___y_1454_; lean_object* v___y_1455_; lean_object* v___y_1456_; lean_object* v___x_1464_; lean_object* v___y_1466_; 
v___x_1450_ = lean_unsigned_to_nat(1u);
v___x_1451_ = lean_nat_add(v___x_1450_, v_size_1421_);
lean_dec(v_size_1421_);
v___x_1452_ = lean_nat_add(v___x_1451_, v_size_1420_);
lean_dec(v___x_1451_);
v___x_1464_ = lean_nat_add(v___x_1450_, v_size_1438_);
if (lean_obj_tag(v_l_1442_) == 0)
{
lean_object* v_size_1474_; 
v_size_1474_ = lean_ctor_get(v_l_1442_, 0);
lean_inc(v_size_1474_);
v___y_1466_ = v_size_1474_;
goto v___jp_1465_;
}
else
{
lean_object* v___x_1475_; 
v___x_1475_ = lean_unsigned_to_nat(0u);
v___y_1466_ = v___x_1475_;
goto v___jp_1465_;
}
v___jp_1453_:
{
lean_object* v___x_1457_; lean_object* v___x_1459_; 
v___x_1457_ = lean_nat_add(v___y_1455_, v___y_1456_);
lean_dec(v___y_1456_);
lean_dec(v___y_1455_);
if (v_isShared_1449_ == 0)
{
lean_ctor_set(v___x_1448_, 4, v_r_1414_);
lean_ctor_set(v___x_1448_, 3, v_r_1443_);
lean_ctor_set(v___x_1448_, 2, v_v_1412_);
lean_ctor_set(v___x_1448_, 1, v_k_1411_);
lean_ctor_set(v___x_1448_, 0, v___x_1457_);
v___x_1459_ = v___x_1448_;
goto v_reusejp_1458_;
}
else
{
lean_object* v_reuseFailAlloc_1463_; 
v_reuseFailAlloc_1463_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1463_, 0, v___x_1457_);
lean_ctor_set(v_reuseFailAlloc_1463_, 1, v_k_1411_);
lean_ctor_set(v_reuseFailAlloc_1463_, 2, v_v_1412_);
lean_ctor_set(v_reuseFailAlloc_1463_, 3, v_r_1443_);
lean_ctor_set(v_reuseFailAlloc_1463_, 4, v_r_1414_);
v___x_1459_ = v_reuseFailAlloc_1463_;
goto v_reusejp_1458_;
}
v_reusejp_1458_:
{
lean_object* v___x_1461_; 
if (v_isShared_1437_ == 0)
{
lean_ctor_set(v___x_1436_, 4, v___x_1459_);
lean_ctor_set(v___x_1436_, 3, v___y_1454_);
lean_ctor_set(v___x_1436_, 2, v_v_1441_);
lean_ctor_set(v___x_1436_, 1, v_k_1440_);
lean_ctor_set(v___x_1436_, 0, v___x_1452_);
v___x_1461_ = v___x_1436_;
goto v_reusejp_1460_;
}
else
{
lean_object* v_reuseFailAlloc_1462_; 
v_reuseFailAlloc_1462_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1462_, 0, v___x_1452_);
lean_ctor_set(v_reuseFailAlloc_1462_, 1, v_k_1440_);
lean_ctor_set(v_reuseFailAlloc_1462_, 2, v_v_1441_);
lean_ctor_set(v_reuseFailAlloc_1462_, 3, v___y_1454_);
lean_ctor_set(v_reuseFailAlloc_1462_, 4, v___x_1459_);
v___x_1461_ = v_reuseFailAlloc_1462_;
goto v_reusejp_1460_;
}
v_reusejp_1460_:
{
return v___x_1461_;
}
}
}
v___jp_1465_:
{
lean_object* v___x_1467_; lean_object* v___x_1469_; 
v___x_1467_ = lean_nat_add(v___x_1464_, v___y_1466_);
lean_dec(v___y_1466_);
lean_dec(v___x_1464_);
if (v_isShared_1417_ == 0)
{
lean_ctor_set(v___x_1416_, 4, v_l_1442_);
lean_ctor_set(v___x_1416_, 3, v_l_1424_);
lean_ctor_set(v___x_1416_, 2, v_v_1423_);
lean_ctor_set(v___x_1416_, 1, v_k_1422_);
lean_ctor_set(v___x_1416_, 0, v___x_1467_);
v___x_1469_ = v___x_1416_;
goto v_reusejp_1468_;
}
else
{
lean_object* v_reuseFailAlloc_1473_; 
v_reuseFailAlloc_1473_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1473_, 0, v___x_1467_);
lean_ctor_set(v_reuseFailAlloc_1473_, 1, v_k_1422_);
lean_ctor_set(v_reuseFailAlloc_1473_, 2, v_v_1423_);
lean_ctor_set(v_reuseFailAlloc_1473_, 3, v_l_1424_);
lean_ctor_set(v_reuseFailAlloc_1473_, 4, v_l_1442_);
v___x_1469_ = v_reuseFailAlloc_1473_;
goto v_reusejp_1468_;
}
v_reusejp_1468_:
{
lean_object* v___x_1470_; 
v___x_1470_ = lean_nat_add(v___x_1450_, v_size_1420_);
if (lean_obj_tag(v_r_1443_) == 0)
{
lean_object* v_size_1471_; 
v_size_1471_ = lean_ctor_get(v_r_1443_, 0);
lean_inc(v_size_1471_);
v___y_1454_ = v___x_1469_;
v___y_1455_ = v___x_1470_;
v___y_1456_ = v_size_1471_;
goto v___jp_1453_;
}
else
{
lean_object* v___x_1472_; 
v___x_1472_ = lean_unsigned_to_nat(0u);
v___y_1454_ = v___x_1469_;
v___y_1455_ = v___x_1470_;
v___y_1456_ = v___x_1472_;
goto v___jp_1453_;
}
}
}
}
}
else
{
lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1488_; 
lean_del_object(v___x_1416_);
v___x_1482_ = lean_unsigned_to_nat(1u);
v___x_1483_ = lean_nat_add(v___x_1482_, v_size_1421_);
lean_dec(v_size_1421_);
v___x_1484_ = lean_nat_add(v___x_1483_, v_size_1420_);
lean_dec(v___x_1483_);
v___x_1485_ = lean_nat_add(v___x_1482_, v_size_1420_);
v___x_1486_ = lean_nat_add(v___x_1485_, v_size_1439_);
lean_dec(v___x_1485_);
lean_inc_ref(v_r_1414_);
if (v_isShared_1437_ == 0)
{
lean_ctor_set(v___x_1436_, 4, v_r_1414_);
lean_ctor_set(v___x_1436_, 3, v_r_1425_);
lean_ctor_set(v___x_1436_, 2, v_v_1412_);
lean_ctor_set(v___x_1436_, 1, v_k_1411_);
lean_ctor_set(v___x_1436_, 0, v___x_1486_);
v___x_1488_ = v___x_1436_;
goto v_reusejp_1487_;
}
else
{
lean_object* v_reuseFailAlloc_1501_; 
v_reuseFailAlloc_1501_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1501_, 0, v___x_1486_);
lean_ctor_set(v_reuseFailAlloc_1501_, 1, v_k_1411_);
lean_ctor_set(v_reuseFailAlloc_1501_, 2, v_v_1412_);
lean_ctor_set(v_reuseFailAlloc_1501_, 3, v_r_1425_);
lean_ctor_set(v_reuseFailAlloc_1501_, 4, v_r_1414_);
v___x_1488_ = v_reuseFailAlloc_1501_;
goto v_reusejp_1487_;
}
v_reusejp_1487_:
{
lean_object* v___x_1490_; uint8_t v_isShared_1491_; uint8_t v_isSharedCheck_1495_; 
v_isSharedCheck_1495_ = !lean_is_exclusive(v_r_1414_);
if (v_isSharedCheck_1495_ == 0)
{
lean_object* v_unused_1496_; lean_object* v_unused_1497_; lean_object* v_unused_1498_; lean_object* v_unused_1499_; lean_object* v_unused_1500_; 
v_unused_1496_ = lean_ctor_get(v_r_1414_, 4);
lean_dec(v_unused_1496_);
v_unused_1497_ = lean_ctor_get(v_r_1414_, 3);
lean_dec(v_unused_1497_);
v_unused_1498_ = lean_ctor_get(v_r_1414_, 2);
lean_dec(v_unused_1498_);
v_unused_1499_ = lean_ctor_get(v_r_1414_, 1);
lean_dec(v_unused_1499_);
v_unused_1500_ = lean_ctor_get(v_r_1414_, 0);
lean_dec(v_unused_1500_);
v___x_1490_ = v_r_1414_;
v_isShared_1491_ = v_isSharedCheck_1495_;
goto v_resetjp_1489_;
}
else
{
lean_dec(v_r_1414_);
v___x_1490_ = lean_box(0);
v_isShared_1491_ = v_isSharedCheck_1495_;
goto v_resetjp_1489_;
}
v_resetjp_1489_:
{
lean_object* v___x_1493_; 
if (v_isShared_1491_ == 0)
{
lean_ctor_set(v___x_1490_, 4, v___x_1488_);
lean_ctor_set(v___x_1490_, 3, v_l_1424_);
lean_ctor_set(v___x_1490_, 2, v_v_1423_);
lean_ctor_set(v___x_1490_, 1, v_k_1422_);
lean_ctor_set(v___x_1490_, 0, v___x_1484_);
v___x_1493_ = v___x_1490_;
goto v_reusejp_1492_;
}
else
{
lean_object* v_reuseFailAlloc_1494_; 
v_reuseFailAlloc_1494_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1494_, 0, v___x_1484_);
lean_ctor_set(v_reuseFailAlloc_1494_, 1, v_k_1422_);
lean_ctor_set(v_reuseFailAlloc_1494_, 2, v_v_1423_);
lean_ctor_set(v_reuseFailAlloc_1494_, 3, v_l_1424_);
lean_ctor_set(v_reuseFailAlloc_1494_, 4, v___x_1488_);
v___x_1493_ = v_reuseFailAlloc_1494_;
goto v_reusejp_1492_;
}
v_reusejp_1492_:
{
return v___x_1493_;
}
}
}
}
}
else
{
lean_object* v___x_1502_; lean_object* v___x_1503_; 
lean_dec_ref_known(v_l_1424_, 5);
lean_del_object(v___x_1436_);
lean_dec(v_v_1423_);
lean_dec(v_k_1422_);
lean_dec(v_size_1421_);
lean_dec_ref_known(v_r_1414_, 5);
lean_del_object(v___x_1416_);
lean_dec(v_v_1412_);
lean_dec(v_k_1411_);
v___x_1502_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__3);
v___x_1503_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0_spec__0___redArg(v___x_1502_);
return v___x_1503_;
}
}
else
{
lean_object* v___x_1504_; lean_object* v___x_1505_; 
lean_del_object(v___x_1436_);
lean_dec(v_r_1425_);
lean_dec(v_v_1423_);
lean_dec(v_k_1422_);
lean_dec(v_size_1421_);
lean_dec_ref_known(v_r_1414_, 5);
lean_del_object(v___x_1416_);
lean_dec(v_v_1412_);
lean_dec(v_k_1411_);
v___x_1504_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__4, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__4_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__4);
v___x_1505_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0_spec__0___redArg(v___x_1504_);
return v___x_1505_;
}
}
}
}
else
{
lean_object* v_size_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1516_; 
v_size_1512_ = lean_ctor_get(v_r_1414_, 0);
v___x_1513_ = lean_unsigned_to_nat(1u);
v___x_1514_ = lean_nat_add(v___x_1513_, v_size_1512_);
if (v_isShared_1417_ == 0)
{
lean_ctor_set(v___x_1416_, 3, v___x_1419_);
lean_ctor_set(v___x_1416_, 0, v___x_1514_);
v___x_1516_ = v___x_1416_;
goto v_reusejp_1515_;
}
else
{
lean_object* v_reuseFailAlloc_1517_; 
v_reuseFailAlloc_1517_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1517_, 0, v___x_1514_);
lean_ctor_set(v_reuseFailAlloc_1517_, 1, v_k_1411_);
lean_ctor_set(v_reuseFailAlloc_1517_, 2, v_v_1412_);
lean_ctor_set(v_reuseFailAlloc_1517_, 3, v___x_1419_);
lean_ctor_set(v_reuseFailAlloc_1517_, 4, v_r_1414_);
v___x_1516_ = v_reuseFailAlloc_1517_;
goto v_reusejp_1515_;
}
v_reusejp_1515_:
{
return v___x_1516_;
}
}
}
else
{
if (lean_obj_tag(v___x_1419_) == 0)
{
lean_object* v_l_1518_; 
v_l_1518_ = lean_ctor_get(v___x_1419_, 3);
if (lean_obj_tag(v_l_1518_) == 0)
{
lean_object* v_r_1519_; 
lean_inc_ref(v_l_1518_);
v_r_1519_ = lean_ctor_get(v___x_1419_, 4);
lean_inc(v_r_1519_);
if (lean_obj_tag(v_r_1519_) == 0)
{
lean_object* v_size_1520_; lean_object* v_k_1521_; lean_object* v_v_1522_; lean_object* v___x_1524_; uint8_t v_isShared_1525_; uint8_t v_isSharedCheck_1536_; 
v_size_1520_ = lean_ctor_get(v___x_1419_, 0);
v_k_1521_ = lean_ctor_get(v___x_1419_, 1);
v_v_1522_ = lean_ctor_get(v___x_1419_, 2);
v_isSharedCheck_1536_ = !lean_is_exclusive(v___x_1419_);
if (v_isSharedCheck_1536_ == 0)
{
lean_object* v_unused_1537_; lean_object* v_unused_1538_; 
v_unused_1537_ = lean_ctor_get(v___x_1419_, 4);
lean_dec(v_unused_1537_);
v_unused_1538_ = lean_ctor_get(v___x_1419_, 3);
lean_dec(v_unused_1538_);
v___x_1524_ = v___x_1419_;
v_isShared_1525_ = v_isSharedCheck_1536_;
goto v_resetjp_1523_;
}
else
{
lean_inc(v_v_1522_);
lean_inc(v_k_1521_);
lean_inc(v_size_1520_);
lean_dec(v___x_1419_);
v___x_1524_ = lean_box(0);
v_isShared_1525_ = v_isSharedCheck_1536_;
goto v_resetjp_1523_;
}
v_resetjp_1523_:
{
lean_object* v_size_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1531_; 
v_size_1526_ = lean_ctor_get(v_r_1519_, 0);
v___x_1527_ = lean_unsigned_to_nat(1u);
v___x_1528_ = lean_nat_add(v___x_1527_, v_size_1520_);
lean_dec(v_size_1520_);
v___x_1529_ = lean_nat_add(v___x_1527_, v_size_1526_);
if (v_isShared_1525_ == 0)
{
lean_ctor_set(v___x_1524_, 4, v_r_1414_);
lean_ctor_set(v___x_1524_, 3, v_r_1519_);
lean_ctor_set(v___x_1524_, 2, v_v_1412_);
lean_ctor_set(v___x_1524_, 1, v_k_1411_);
lean_ctor_set(v___x_1524_, 0, v___x_1529_);
v___x_1531_ = v___x_1524_;
goto v_reusejp_1530_;
}
else
{
lean_object* v_reuseFailAlloc_1535_; 
v_reuseFailAlloc_1535_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1535_, 0, v___x_1529_);
lean_ctor_set(v_reuseFailAlloc_1535_, 1, v_k_1411_);
lean_ctor_set(v_reuseFailAlloc_1535_, 2, v_v_1412_);
lean_ctor_set(v_reuseFailAlloc_1535_, 3, v_r_1519_);
lean_ctor_set(v_reuseFailAlloc_1535_, 4, v_r_1414_);
v___x_1531_ = v_reuseFailAlloc_1535_;
goto v_reusejp_1530_;
}
v_reusejp_1530_:
{
lean_object* v___x_1533_; 
if (v_isShared_1417_ == 0)
{
lean_ctor_set(v___x_1416_, 4, v___x_1531_);
lean_ctor_set(v___x_1416_, 3, v_l_1518_);
lean_ctor_set(v___x_1416_, 2, v_v_1522_);
lean_ctor_set(v___x_1416_, 1, v_k_1521_);
lean_ctor_set(v___x_1416_, 0, v___x_1528_);
v___x_1533_ = v___x_1416_;
goto v_reusejp_1532_;
}
else
{
lean_object* v_reuseFailAlloc_1534_; 
v_reuseFailAlloc_1534_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1534_, 0, v___x_1528_);
lean_ctor_set(v_reuseFailAlloc_1534_, 1, v_k_1521_);
lean_ctor_set(v_reuseFailAlloc_1534_, 2, v_v_1522_);
lean_ctor_set(v_reuseFailAlloc_1534_, 3, v_l_1518_);
lean_ctor_set(v_reuseFailAlloc_1534_, 4, v___x_1531_);
v___x_1533_ = v_reuseFailAlloc_1534_;
goto v_reusejp_1532_;
}
v_reusejp_1532_:
{
return v___x_1533_;
}
}
}
}
else
{
lean_object* v_k_1539_; lean_object* v_v_1540_; lean_object* v___x_1542_; uint8_t v_isShared_1543_; uint8_t v_isSharedCheck_1552_; 
v_k_1539_ = lean_ctor_get(v___x_1419_, 1);
v_v_1540_ = lean_ctor_get(v___x_1419_, 2);
v_isSharedCheck_1552_ = !lean_is_exclusive(v___x_1419_);
if (v_isSharedCheck_1552_ == 0)
{
lean_object* v_unused_1553_; lean_object* v_unused_1554_; lean_object* v_unused_1555_; 
v_unused_1553_ = lean_ctor_get(v___x_1419_, 4);
lean_dec(v_unused_1553_);
v_unused_1554_ = lean_ctor_get(v___x_1419_, 3);
lean_dec(v_unused_1554_);
v_unused_1555_ = lean_ctor_get(v___x_1419_, 0);
lean_dec(v_unused_1555_);
v___x_1542_ = v___x_1419_;
v_isShared_1543_ = v_isSharedCheck_1552_;
goto v_resetjp_1541_;
}
else
{
lean_inc(v_v_1540_);
lean_inc(v_k_1539_);
lean_dec(v___x_1419_);
v___x_1542_ = lean_box(0);
v_isShared_1543_ = v_isSharedCheck_1552_;
goto v_resetjp_1541_;
}
v_resetjp_1541_:
{
lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1547_; 
v___x_1544_ = lean_unsigned_to_nat(3u);
v___x_1545_ = lean_unsigned_to_nat(1u);
if (v_isShared_1543_ == 0)
{
lean_ctor_set(v___x_1542_, 3, v_r_1519_);
lean_ctor_set(v___x_1542_, 2, v_v_1412_);
lean_ctor_set(v___x_1542_, 1, v_k_1411_);
lean_ctor_set(v___x_1542_, 0, v___x_1545_);
v___x_1547_ = v___x_1542_;
goto v_reusejp_1546_;
}
else
{
lean_object* v_reuseFailAlloc_1551_; 
v_reuseFailAlloc_1551_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1551_, 0, v___x_1545_);
lean_ctor_set(v_reuseFailAlloc_1551_, 1, v_k_1411_);
lean_ctor_set(v_reuseFailAlloc_1551_, 2, v_v_1412_);
lean_ctor_set(v_reuseFailAlloc_1551_, 3, v_r_1519_);
lean_ctor_set(v_reuseFailAlloc_1551_, 4, v_r_1519_);
v___x_1547_ = v_reuseFailAlloc_1551_;
goto v_reusejp_1546_;
}
v_reusejp_1546_:
{
lean_object* v___x_1549_; 
if (v_isShared_1417_ == 0)
{
lean_ctor_set(v___x_1416_, 4, v___x_1547_);
lean_ctor_set(v___x_1416_, 3, v_l_1518_);
lean_ctor_set(v___x_1416_, 2, v_v_1540_);
lean_ctor_set(v___x_1416_, 1, v_k_1539_);
lean_ctor_set(v___x_1416_, 0, v___x_1544_);
v___x_1549_ = v___x_1416_;
goto v_reusejp_1548_;
}
else
{
lean_object* v_reuseFailAlloc_1550_; 
v_reuseFailAlloc_1550_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1550_, 0, v___x_1544_);
lean_ctor_set(v_reuseFailAlloc_1550_, 1, v_k_1539_);
lean_ctor_set(v_reuseFailAlloc_1550_, 2, v_v_1540_);
lean_ctor_set(v_reuseFailAlloc_1550_, 3, v_l_1518_);
lean_ctor_set(v_reuseFailAlloc_1550_, 4, v___x_1547_);
v___x_1549_ = v_reuseFailAlloc_1550_;
goto v_reusejp_1548_;
}
v_reusejp_1548_:
{
return v___x_1549_;
}
}
}
}
}
else
{
lean_object* v_r_1556_; 
v_r_1556_ = lean_ctor_get(v___x_1419_, 4);
lean_inc(v_r_1556_);
if (lean_obj_tag(v_r_1556_) == 0)
{
lean_object* v_k_1557_; lean_object* v_v_1558_; lean_object* v___x_1560_; uint8_t v_isShared_1561_; uint8_t v_isSharedCheck_1582_; 
lean_inc(v_l_1518_);
v_k_1557_ = lean_ctor_get(v___x_1419_, 1);
v_v_1558_ = lean_ctor_get(v___x_1419_, 2);
v_isSharedCheck_1582_ = !lean_is_exclusive(v___x_1419_);
if (v_isSharedCheck_1582_ == 0)
{
lean_object* v_unused_1583_; lean_object* v_unused_1584_; lean_object* v_unused_1585_; 
v_unused_1583_ = lean_ctor_get(v___x_1419_, 4);
lean_dec(v_unused_1583_);
v_unused_1584_ = lean_ctor_get(v___x_1419_, 3);
lean_dec(v_unused_1584_);
v_unused_1585_ = lean_ctor_get(v___x_1419_, 0);
lean_dec(v_unused_1585_);
v___x_1560_ = v___x_1419_;
v_isShared_1561_ = v_isSharedCheck_1582_;
goto v_resetjp_1559_;
}
else
{
lean_inc(v_v_1558_);
lean_inc(v_k_1557_);
lean_dec(v___x_1419_);
v___x_1560_ = lean_box(0);
v_isShared_1561_ = v_isSharedCheck_1582_;
goto v_resetjp_1559_;
}
v_resetjp_1559_:
{
lean_object* v_k_1562_; lean_object* v_v_1563_; lean_object* v___x_1565_; uint8_t v_isShared_1566_; uint8_t v_isSharedCheck_1578_; 
v_k_1562_ = lean_ctor_get(v_r_1556_, 1);
v_v_1563_ = lean_ctor_get(v_r_1556_, 2);
v_isSharedCheck_1578_ = !lean_is_exclusive(v_r_1556_);
if (v_isSharedCheck_1578_ == 0)
{
lean_object* v_unused_1579_; lean_object* v_unused_1580_; lean_object* v_unused_1581_; 
v_unused_1579_ = lean_ctor_get(v_r_1556_, 4);
lean_dec(v_unused_1579_);
v_unused_1580_ = lean_ctor_get(v_r_1556_, 3);
lean_dec(v_unused_1580_);
v_unused_1581_ = lean_ctor_get(v_r_1556_, 0);
lean_dec(v_unused_1581_);
v___x_1565_ = v_r_1556_;
v_isShared_1566_ = v_isSharedCheck_1578_;
goto v_resetjp_1564_;
}
else
{
lean_inc(v_v_1563_);
lean_inc(v_k_1562_);
lean_dec(v_r_1556_);
v___x_1565_ = lean_box(0);
v_isShared_1566_ = v_isSharedCheck_1578_;
goto v_resetjp_1564_;
}
v_resetjp_1564_:
{
lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1570_; 
v___x_1567_ = lean_unsigned_to_nat(3u);
v___x_1568_ = lean_unsigned_to_nat(1u);
if (v_isShared_1566_ == 0)
{
lean_ctor_set(v___x_1565_, 4, v_l_1518_);
lean_ctor_set(v___x_1565_, 3, v_l_1518_);
lean_ctor_set(v___x_1565_, 2, v_v_1558_);
lean_ctor_set(v___x_1565_, 1, v_k_1557_);
lean_ctor_set(v___x_1565_, 0, v___x_1568_);
v___x_1570_ = v___x_1565_;
goto v_reusejp_1569_;
}
else
{
lean_object* v_reuseFailAlloc_1577_; 
v_reuseFailAlloc_1577_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1577_, 0, v___x_1568_);
lean_ctor_set(v_reuseFailAlloc_1577_, 1, v_k_1557_);
lean_ctor_set(v_reuseFailAlloc_1577_, 2, v_v_1558_);
lean_ctor_set(v_reuseFailAlloc_1577_, 3, v_l_1518_);
lean_ctor_set(v_reuseFailAlloc_1577_, 4, v_l_1518_);
v___x_1570_ = v_reuseFailAlloc_1577_;
goto v_reusejp_1569_;
}
v_reusejp_1569_:
{
lean_object* v___x_1572_; 
if (v_isShared_1561_ == 0)
{
lean_ctor_set(v___x_1560_, 4, v_l_1518_);
lean_ctor_set(v___x_1560_, 2, v_v_1412_);
lean_ctor_set(v___x_1560_, 1, v_k_1411_);
lean_ctor_set(v___x_1560_, 0, v___x_1568_);
v___x_1572_ = v___x_1560_;
goto v_reusejp_1571_;
}
else
{
lean_object* v_reuseFailAlloc_1576_; 
v_reuseFailAlloc_1576_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1576_, 0, v___x_1568_);
lean_ctor_set(v_reuseFailAlloc_1576_, 1, v_k_1411_);
lean_ctor_set(v_reuseFailAlloc_1576_, 2, v_v_1412_);
lean_ctor_set(v_reuseFailAlloc_1576_, 3, v_l_1518_);
lean_ctor_set(v_reuseFailAlloc_1576_, 4, v_l_1518_);
v___x_1572_ = v_reuseFailAlloc_1576_;
goto v_reusejp_1571_;
}
v_reusejp_1571_:
{
lean_object* v___x_1574_; 
if (v_isShared_1417_ == 0)
{
lean_ctor_set(v___x_1416_, 4, v___x_1572_);
lean_ctor_set(v___x_1416_, 3, v___x_1570_);
lean_ctor_set(v___x_1416_, 2, v_v_1563_);
lean_ctor_set(v___x_1416_, 1, v_k_1562_);
lean_ctor_set(v___x_1416_, 0, v___x_1567_);
v___x_1574_ = v___x_1416_;
goto v_reusejp_1573_;
}
else
{
lean_object* v_reuseFailAlloc_1575_; 
v_reuseFailAlloc_1575_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1575_, 0, v___x_1567_);
lean_ctor_set(v_reuseFailAlloc_1575_, 1, v_k_1562_);
lean_ctor_set(v_reuseFailAlloc_1575_, 2, v_v_1563_);
lean_ctor_set(v_reuseFailAlloc_1575_, 3, v___x_1570_);
lean_ctor_set(v_reuseFailAlloc_1575_, 4, v___x_1572_);
v___x_1574_ = v_reuseFailAlloc_1575_;
goto v_reusejp_1573_;
}
v_reusejp_1573_:
{
return v___x_1574_;
}
}
}
}
}
}
else
{
lean_object* v___x_1586_; lean_object* v___x_1588_; 
v___x_1586_ = lean_unsigned_to_nat(2u);
if (v_isShared_1417_ == 0)
{
lean_ctor_set(v___x_1416_, 4, v_r_1556_);
lean_ctor_set(v___x_1416_, 3, v___x_1419_);
lean_ctor_set(v___x_1416_, 0, v___x_1586_);
v___x_1588_ = v___x_1416_;
goto v_reusejp_1587_;
}
else
{
lean_object* v_reuseFailAlloc_1589_; 
v_reuseFailAlloc_1589_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1589_, 0, v___x_1586_);
lean_ctor_set(v_reuseFailAlloc_1589_, 1, v_k_1411_);
lean_ctor_set(v_reuseFailAlloc_1589_, 2, v_v_1412_);
lean_ctor_set(v_reuseFailAlloc_1589_, 3, v___x_1419_);
lean_ctor_set(v_reuseFailAlloc_1589_, 4, v_r_1556_);
v___x_1588_ = v_reuseFailAlloc_1589_;
goto v_reusejp_1587_;
}
v_reusejp_1587_:
{
return v___x_1588_;
}
}
}
}
else
{
lean_object* v___x_1590_; lean_object* v___x_1592_; 
v___x_1590_ = lean_unsigned_to_nat(1u);
if (v_isShared_1417_ == 0)
{
lean_ctor_set(v___x_1416_, 4, v___x_1419_);
lean_ctor_set(v___x_1416_, 3, v___x_1419_);
lean_ctor_set(v___x_1416_, 0, v___x_1590_);
v___x_1592_ = v___x_1416_;
goto v_reusejp_1591_;
}
else
{
lean_object* v_reuseFailAlloc_1593_; 
v_reuseFailAlloc_1593_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1593_, 0, v___x_1590_);
lean_ctor_set(v_reuseFailAlloc_1593_, 1, v_k_1411_);
lean_ctor_set(v_reuseFailAlloc_1593_, 2, v_v_1412_);
lean_ctor_set(v_reuseFailAlloc_1593_, 3, v___x_1419_);
lean_ctor_set(v_reuseFailAlloc_1593_, 4, v___x_1419_);
v___x_1592_ = v_reuseFailAlloc_1593_;
goto v_reusejp_1591_;
}
v_reusejp_1591_:
{
return v___x_1592_;
}
}
}
}
case 1:
{
lean_object* v___x_1595_; 
lean_dec(v_v_1412_);
lean_dec(v_k_1411_);
if (v_isShared_1417_ == 0)
{
lean_ctor_set(v___x_1416_, 2, v_v_1408_);
lean_ctor_set(v___x_1416_, 1, v_k_1407_);
v___x_1595_ = v___x_1416_;
goto v_reusejp_1594_;
}
else
{
lean_object* v_reuseFailAlloc_1596_; 
v_reuseFailAlloc_1596_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1596_, 0, v_size_1410_);
lean_ctor_set(v_reuseFailAlloc_1596_, 1, v_k_1407_);
lean_ctor_set(v_reuseFailAlloc_1596_, 2, v_v_1408_);
lean_ctor_set(v_reuseFailAlloc_1596_, 3, v_l_1413_);
lean_ctor_set(v_reuseFailAlloc_1596_, 4, v_r_1414_);
v___x_1595_ = v_reuseFailAlloc_1596_;
goto v_reusejp_1594_;
}
v_reusejp_1594_:
{
return v___x_1595_;
}
}
default: 
{
lean_object* v___x_1597_; 
lean_dec(v_size_1410_);
v___x_1597_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg(v_k_1407_, v_v_1408_, v_r_1414_);
if (lean_obj_tag(v_l_1413_) == 0)
{
if (lean_obj_tag(v___x_1597_) == 0)
{
lean_object* v_size_1598_; lean_object* v_size_1599_; lean_object* v_k_1600_; lean_object* v_v_1601_; lean_object* v_l_1602_; lean_object* v_r_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; uint8_t v___x_1606_; 
v_size_1598_ = lean_ctor_get(v_l_1413_, 0);
v_size_1599_ = lean_ctor_get(v___x_1597_, 0);
v_k_1600_ = lean_ctor_get(v___x_1597_, 1);
v_v_1601_ = lean_ctor_get(v___x_1597_, 2);
v_l_1602_ = lean_ctor_get(v___x_1597_, 3);
lean_inc(v_l_1602_);
v_r_1603_ = lean_ctor_get(v___x_1597_, 4);
v___x_1604_ = lean_unsigned_to_nat(3u);
v___x_1605_ = lean_nat_mul(v___x_1604_, v_size_1598_);
v___x_1606_ = lean_nat_dec_lt(v___x_1605_, v_size_1599_);
lean_dec(v___x_1605_);
if (v___x_1606_ == 0)
{
lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1611_; 
lean_dec(v_l_1602_);
v___x_1607_ = lean_unsigned_to_nat(1u);
v___x_1608_ = lean_nat_add(v___x_1607_, v_size_1598_);
v___x_1609_ = lean_nat_add(v___x_1608_, v_size_1599_);
lean_dec(v___x_1608_);
if (v_isShared_1417_ == 0)
{
lean_ctor_set(v___x_1416_, 4, v___x_1597_);
lean_ctor_set(v___x_1416_, 0, v___x_1609_);
v___x_1611_ = v___x_1416_;
goto v_reusejp_1610_;
}
else
{
lean_object* v_reuseFailAlloc_1612_; 
v_reuseFailAlloc_1612_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1612_, 0, v___x_1609_);
lean_ctor_set(v_reuseFailAlloc_1612_, 1, v_k_1411_);
lean_ctor_set(v_reuseFailAlloc_1612_, 2, v_v_1412_);
lean_ctor_set(v_reuseFailAlloc_1612_, 3, v_l_1413_);
lean_ctor_set(v_reuseFailAlloc_1612_, 4, v___x_1597_);
v___x_1611_ = v_reuseFailAlloc_1612_;
goto v_reusejp_1610_;
}
v_reusejp_1610_:
{
return v___x_1611_;
}
}
else
{
lean_object* v___x_1614_; uint8_t v_isShared_1615_; uint8_t v_isSharedCheck_1682_; 
lean_inc(v_r_1603_);
lean_inc(v_v_1601_);
lean_inc(v_k_1600_);
lean_inc(v_size_1599_);
v_isSharedCheck_1682_ = !lean_is_exclusive(v___x_1597_);
if (v_isSharedCheck_1682_ == 0)
{
lean_object* v_unused_1683_; lean_object* v_unused_1684_; lean_object* v_unused_1685_; lean_object* v_unused_1686_; lean_object* v_unused_1687_; 
v_unused_1683_ = lean_ctor_get(v___x_1597_, 4);
lean_dec(v_unused_1683_);
v_unused_1684_ = lean_ctor_get(v___x_1597_, 3);
lean_dec(v_unused_1684_);
v_unused_1685_ = lean_ctor_get(v___x_1597_, 2);
lean_dec(v_unused_1685_);
v_unused_1686_ = lean_ctor_get(v___x_1597_, 1);
lean_dec(v_unused_1686_);
v_unused_1687_ = lean_ctor_get(v___x_1597_, 0);
lean_dec(v_unused_1687_);
v___x_1614_ = v___x_1597_;
v_isShared_1615_ = v_isSharedCheck_1682_;
goto v_resetjp_1613_;
}
else
{
lean_dec(v___x_1597_);
v___x_1614_ = lean_box(0);
v_isShared_1615_ = v_isSharedCheck_1682_;
goto v_resetjp_1613_;
}
v_resetjp_1613_:
{
if (lean_obj_tag(v_l_1602_) == 0)
{
if (lean_obj_tag(v_r_1603_) == 0)
{
lean_object* v_size_1616_; lean_object* v_k_1617_; lean_object* v_v_1618_; lean_object* v_l_1619_; lean_object* v_r_1620_; lean_object* v_size_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; uint8_t v___x_1624_; 
v_size_1616_ = lean_ctor_get(v_l_1602_, 0);
v_k_1617_ = lean_ctor_get(v_l_1602_, 1);
v_v_1618_ = lean_ctor_get(v_l_1602_, 2);
v_l_1619_ = lean_ctor_get(v_l_1602_, 3);
v_r_1620_ = lean_ctor_get(v_l_1602_, 4);
v_size_1621_ = lean_ctor_get(v_r_1603_, 0);
v___x_1622_ = lean_unsigned_to_nat(2u);
v___x_1623_ = lean_nat_mul(v___x_1622_, v_size_1621_);
v___x_1624_ = lean_nat_dec_lt(v_size_1616_, v___x_1623_);
lean_dec(v___x_1623_);
if (v___x_1624_ == 0)
{
lean_object* v___x_1626_; uint8_t v_isShared_1627_; uint8_t v_isSharedCheck_1653_; 
lean_inc(v_r_1620_);
lean_inc(v_l_1619_);
lean_inc(v_v_1618_);
lean_inc(v_k_1617_);
v_isSharedCheck_1653_ = !lean_is_exclusive(v_l_1602_);
if (v_isSharedCheck_1653_ == 0)
{
lean_object* v_unused_1654_; lean_object* v_unused_1655_; lean_object* v_unused_1656_; lean_object* v_unused_1657_; lean_object* v_unused_1658_; 
v_unused_1654_ = lean_ctor_get(v_l_1602_, 4);
lean_dec(v_unused_1654_);
v_unused_1655_ = lean_ctor_get(v_l_1602_, 3);
lean_dec(v_unused_1655_);
v_unused_1656_ = lean_ctor_get(v_l_1602_, 2);
lean_dec(v_unused_1656_);
v_unused_1657_ = lean_ctor_get(v_l_1602_, 1);
lean_dec(v_unused_1657_);
v_unused_1658_ = lean_ctor_get(v_l_1602_, 0);
lean_dec(v_unused_1658_);
v___x_1626_ = v_l_1602_;
v_isShared_1627_ = v_isSharedCheck_1653_;
goto v_resetjp_1625_;
}
else
{
lean_dec(v_l_1602_);
v___x_1626_ = lean_box(0);
v_isShared_1627_ = v_isSharedCheck_1653_;
goto v_resetjp_1625_;
}
v_resetjp_1625_:
{
lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___y_1632_; lean_object* v___y_1633_; lean_object* v___y_1634_; lean_object* v___y_1643_; 
v___x_1628_ = lean_unsigned_to_nat(1u);
v___x_1629_ = lean_nat_add(v___x_1628_, v_size_1598_);
v___x_1630_ = lean_nat_add(v___x_1629_, v_size_1599_);
lean_dec(v_size_1599_);
if (lean_obj_tag(v_l_1619_) == 0)
{
lean_object* v_size_1651_; 
v_size_1651_ = lean_ctor_get(v_l_1619_, 0);
lean_inc(v_size_1651_);
v___y_1643_ = v_size_1651_;
goto v___jp_1642_;
}
else
{
lean_object* v___x_1652_; 
v___x_1652_ = lean_unsigned_to_nat(0u);
v___y_1643_ = v___x_1652_;
goto v___jp_1642_;
}
v___jp_1631_:
{
lean_object* v___x_1635_; lean_object* v___x_1637_; 
v___x_1635_ = lean_nat_add(v___y_1633_, v___y_1634_);
lean_dec(v___y_1634_);
lean_dec(v___y_1633_);
if (v_isShared_1627_ == 0)
{
lean_ctor_set(v___x_1626_, 4, v_r_1603_);
lean_ctor_set(v___x_1626_, 3, v_r_1620_);
lean_ctor_set(v___x_1626_, 2, v_v_1601_);
lean_ctor_set(v___x_1626_, 1, v_k_1600_);
lean_ctor_set(v___x_1626_, 0, v___x_1635_);
v___x_1637_ = v___x_1626_;
goto v_reusejp_1636_;
}
else
{
lean_object* v_reuseFailAlloc_1641_; 
v_reuseFailAlloc_1641_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1641_, 0, v___x_1635_);
lean_ctor_set(v_reuseFailAlloc_1641_, 1, v_k_1600_);
lean_ctor_set(v_reuseFailAlloc_1641_, 2, v_v_1601_);
lean_ctor_set(v_reuseFailAlloc_1641_, 3, v_r_1620_);
lean_ctor_set(v_reuseFailAlloc_1641_, 4, v_r_1603_);
v___x_1637_ = v_reuseFailAlloc_1641_;
goto v_reusejp_1636_;
}
v_reusejp_1636_:
{
lean_object* v___x_1639_; 
if (v_isShared_1615_ == 0)
{
lean_ctor_set(v___x_1614_, 4, v___x_1637_);
lean_ctor_set(v___x_1614_, 3, v___y_1632_);
lean_ctor_set(v___x_1614_, 2, v_v_1618_);
lean_ctor_set(v___x_1614_, 1, v_k_1617_);
lean_ctor_set(v___x_1614_, 0, v___x_1630_);
v___x_1639_ = v___x_1614_;
goto v_reusejp_1638_;
}
else
{
lean_object* v_reuseFailAlloc_1640_; 
v_reuseFailAlloc_1640_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1640_, 0, v___x_1630_);
lean_ctor_set(v_reuseFailAlloc_1640_, 1, v_k_1617_);
lean_ctor_set(v_reuseFailAlloc_1640_, 2, v_v_1618_);
lean_ctor_set(v_reuseFailAlloc_1640_, 3, v___y_1632_);
lean_ctor_set(v_reuseFailAlloc_1640_, 4, v___x_1637_);
v___x_1639_ = v_reuseFailAlloc_1640_;
goto v_reusejp_1638_;
}
v_reusejp_1638_:
{
return v___x_1639_;
}
}
}
v___jp_1642_:
{
lean_object* v___x_1644_; lean_object* v___x_1646_; 
v___x_1644_ = lean_nat_add(v___x_1629_, v___y_1643_);
lean_dec(v___y_1643_);
lean_dec(v___x_1629_);
if (v_isShared_1417_ == 0)
{
lean_ctor_set(v___x_1416_, 4, v_l_1619_);
lean_ctor_set(v___x_1416_, 0, v___x_1644_);
v___x_1646_ = v___x_1416_;
goto v_reusejp_1645_;
}
else
{
lean_object* v_reuseFailAlloc_1650_; 
v_reuseFailAlloc_1650_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1650_, 0, v___x_1644_);
lean_ctor_set(v_reuseFailAlloc_1650_, 1, v_k_1411_);
lean_ctor_set(v_reuseFailAlloc_1650_, 2, v_v_1412_);
lean_ctor_set(v_reuseFailAlloc_1650_, 3, v_l_1413_);
lean_ctor_set(v_reuseFailAlloc_1650_, 4, v_l_1619_);
v___x_1646_ = v_reuseFailAlloc_1650_;
goto v_reusejp_1645_;
}
v_reusejp_1645_:
{
lean_object* v___x_1647_; 
v___x_1647_ = lean_nat_add(v___x_1628_, v_size_1621_);
if (lean_obj_tag(v_r_1620_) == 0)
{
lean_object* v_size_1648_; 
v_size_1648_ = lean_ctor_get(v_r_1620_, 0);
lean_inc(v_size_1648_);
v___y_1632_ = v___x_1646_;
v___y_1633_ = v___x_1647_;
v___y_1634_ = v_size_1648_;
goto v___jp_1631_;
}
else
{
lean_object* v___x_1649_; 
v___x_1649_ = lean_unsigned_to_nat(0u);
v___y_1632_ = v___x_1646_;
v___y_1633_ = v___x_1647_;
v___y_1634_ = v___x_1649_;
goto v___jp_1631_;
}
}
}
}
}
else
{
lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1664_; 
lean_del_object(v___x_1416_);
v___x_1659_ = lean_unsigned_to_nat(1u);
v___x_1660_ = lean_nat_add(v___x_1659_, v_size_1598_);
v___x_1661_ = lean_nat_add(v___x_1660_, v_size_1599_);
lean_dec(v_size_1599_);
v___x_1662_ = lean_nat_add(v___x_1660_, v_size_1616_);
lean_dec(v___x_1660_);
lean_inc_ref(v_l_1413_);
if (v_isShared_1615_ == 0)
{
lean_ctor_set(v___x_1614_, 4, v_l_1602_);
lean_ctor_set(v___x_1614_, 3, v_l_1413_);
lean_ctor_set(v___x_1614_, 2, v_v_1412_);
lean_ctor_set(v___x_1614_, 1, v_k_1411_);
lean_ctor_set(v___x_1614_, 0, v___x_1662_);
v___x_1664_ = v___x_1614_;
goto v_reusejp_1663_;
}
else
{
lean_object* v_reuseFailAlloc_1677_; 
v_reuseFailAlloc_1677_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1677_, 0, v___x_1662_);
lean_ctor_set(v_reuseFailAlloc_1677_, 1, v_k_1411_);
lean_ctor_set(v_reuseFailAlloc_1677_, 2, v_v_1412_);
lean_ctor_set(v_reuseFailAlloc_1677_, 3, v_l_1413_);
lean_ctor_set(v_reuseFailAlloc_1677_, 4, v_l_1602_);
v___x_1664_ = v_reuseFailAlloc_1677_;
goto v_reusejp_1663_;
}
v_reusejp_1663_:
{
lean_object* v___x_1666_; uint8_t v_isShared_1667_; uint8_t v_isSharedCheck_1671_; 
v_isSharedCheck_1671_ = !lean_is_exclusive(v_l_1413_);
if (v_isSharedCheck_1671_ == 0)
{
lean_object* v_unused_1672_; lean_object* v_unused_1673_; lean_object* v_unused_1674_; lean_object* v_unused_1675_; lean_object* v_unused_1676_; 
v_unused_1672_ = lean_ctor_get(v_l_1413_, 4);
lean_dec(v_unused_1672_);
v_unused_1673_ = lean_ctor_get(v_l_1413_, 3);
lean_dec(v_unused_1673_);
v_unused_1674_ = lean_ctor_get(v_l_1413_, 2);
lean_dec(v_unused_1674_);
v_unused_1675_ = lean_ctor_get(v_l_1413_, 1);
lean_dec(v_unused_1675_);
v_unused_1676_ = lean_ctor_get(v_l_1413_, 0);
lean_dec(v_unused_1676_);
v___x_1666_ = v_l_1413_;
v_isShared_1667_ = v_isSharedCheck_1671_;
goto v_resetjp_1665_;
}
else
{
lean_dec(v_l_1413_);
v___x_1666_ = lean_box(0);
v_isShared_1667_ = v_isSharedCheck_1671_;
goto v_resetjp_1665_;
}
v_resetjp_1665_:
{
lean_object* v___x_1669_; 
if (v_isShared_1667_ == 0)
{
lean_ctor_set(v___x_1666_, 4, v_r_1603_);
lean_ctor_set(v___x_1666_, 3, v___x_1664_);
lean_ctor_set(v___x_1666_, 2, v_v_1601_);
lean_ctor_set(v___x_1666_, 1, v_k_1600_);
lean_ctor_set(v___x_1666_, 0, v___x_1661_);
v___x_1669_ = v___x_1666_;
goto v_reusejp_1668_;
}
else
{
lean_object* v_reuseFailAlloc_1670_; 
v_reuseFailAlloc_1670_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1670_, 0, v___x_1661_);
lean_ctor_set(v_reuseFailAlloc_1670_, 1, v_k_1600_);
lean_ctor_set(v_reuseFailAlloc_1670_, 2, v_v_1601_);
lean_ctor_set(v_reuseFailAlloc_1670_, 3, v___x_1664_);
lean_ctor_set(v_reuseFailAlloc_1670_, 4, v_r_1603_);
v___x_1669_ = v_reuseFailAlloc_1670_;
goto v_reusejp_1668_;
}
v_reusejp_1668_:
{
return v___x_1669_;
}
}
}
}
}
else
{
lean_object* v___x_1678_; lean_object* v___x_1679_; 
lean_dec_ref_known(v_l_1602_, 5);
lean_del_object(v___x_1614_);
lean_dec(v_v_1601_);
lean_dec(v_k_1600_);
lean_dec(v_size_1599_);
lean_dec_ref_known(v_l_1413_, 5);
lean_del_object(v___x_1416_);
lean_dec(v_v_1412_);
lean_dec(v_k_1411_);
v___x_1678_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__7, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__7_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__7);
v___x_1679_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0_spec__0___redArg(v___x_1678_);
return v___x_1679_;
}
}
else
{
lean_object* v___x_1680_; lean_object* v___x_1681_; 
lean_del_object(v___x_1614_);
lean_dec(v_r_1603_);
lean_dec(v_v_1601_);
lean_dec(v_k_1600_);
lean_dec(v_size_1599_);
lean_dec_ref_known(v_l_1413_, 5);
lean_del_object(v___x_1416_);
lean_dec(v_v_1412_);
lean_dec(v_k_1411_);
v___x_1680_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__8, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__8);
v___x_1681_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0_spec__0___redArg(v___x_1680_);
return v___x_1681_;
}
}
}
}
else
{
lean_object* v_size_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1692_; 
v_size_1688_ = lean_ctor_get(v_l_1413_, 0);
v___x_1689_ = lean_unsigned_to_nat(1u);
v___x_1690_ = lean_nat_add(v___x_1689_, v_size_1688_);
if (v_isShared_1417_ == 0)
{
lean_ctor_set(v___x_1416_, 4, v___x_1597_);
lean_ctor_set(v___x_1416_, 0, v___x_1690_);
v___x_1692_ = v___x_1416_;
goto v_reusejp_1691_;
}
else
{
lean_object* v_reuseFailAlloc_1693_; 
v_reuseFailAlloc_1693_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1693_, 0, v___x_1690_);
lean_ctor_set(v_reuseFailAlloc_1693_, 1, v_k_1411_);
lean_ctor_set(v_reuseFailAlloc_1693_, 2, v_v_1412_);
lean_ctor_set(v_reuseFailAlloc_1693_, 3, v_l_1413_);
lean_ctor_set(v_reuseFailAlloc_1693_, 4, v___x_1597_);
v___x_1692_ = v_reuseFailAlloc_1693_;
goto v_reusejp_1691_;
}
v_reusejp_1691_:
{
return v___x_1692_;
}
}
}
else
{
if (lean_obj_tag(v___x_1597_) == 0)
{
lean_object* v_l_1694_; 
v_l_1694_ = lean_ctor_get(v___x_1597_, 3);
lean_inc(v_l_1694_);
if (lean_obj_tag(v_l_1694_) == 0)
{
lean_object* v_r_1695_; 
v_r_1695_ = lean_ctor_get(v___x_1597_, 4);
lean_inc(v_r_1695_);
if (lean_obj_tag(v_r_1695_) == 0)
{
lean_object* v_size_1696_; lean_object* v_k_1697_; lean_object* v_v_1698_; lean_object* v___x_1700_; uint8_t v_isShared_1701_; uint8_t v_isSharedCheck_1712_; 
v_size_1696_ = lean_ctor_get(v___x_1597_, 0);
v_k_1697_ = lean_ctor_get(v___x_1597_, 1);
v_v_1698_ = lean_ctor_get(v___x_1597_, 2);
v_isSharedCheck_1712_ = !lean_is_exclusive(v___x_1597_);
if (v_isSharedCheck_1712_ == 0)
{
lean_object* v_unused_1713_; lean_object* v_unused_1714_; 
v_unused_1713_ = lean_ctor_get(v___x_1597_, 4);
lean_dec(v_unused_1713_);
v_unused_1714_ = lean_ctor_get(v___x_1597_, 3);
lean_dec(v_unused_1714_);
v___x_1700_ = v___x_1597_;
v_isShared_1701_ = v_isSharedCheck_1712_;
goto v_resetjp_1699_;
}
else
{
lean_inc(v_v_1698_);
lean_inc(v_k_1697_);
lean_inc(v_size_1696_);
lean_dec(v___x_1597_);
v___x_1700_ = lean_box(0);
v_isShared_1701_ = v_isSharedCheck_1712_;
goto v_resetjp_1699_;
}
v_resetjp_1699_:
{
lean_object* v_size_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1707_; 
v_size_1702_ = lean_ctor_get(v_l_1694_, 0);
v___x_1703_ = lean_unsigned_to_nat(1u);
v___x_1704_ = lean_nat_add(v___x_1703_, v_size_1696_);
lean_dec(v_size_1696_);
v___x_1705_ = lean_nat_add(v___x_1703_, v_size_1702_);
if (v_isShared_1701_ == 0)
{
lean_ctor_set(v___x_1700_, 4, v_l_1694_);
lean_ctor_set(v___x_1700_, 3, v_l_1413_);
lean_ctor_set(v___x_1700_, 2, v_v_1412_);
lean_ctor_set(v___x_1700_, 1, v_k_1411_);
lean_ctor_set(v___x_1700_, 0, v___x_1705_);
v___x_1707_ = v___x_1700_;
goto v_reusejp_1706_;
}
else
{
lean_object* v_reuseFailAlloc_1711_; 
v_reuseFailAlloc_1711_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1711_, 0, v___x_1705_);
lean_ctor_set(v_reuseFailAlloc_1711_, 1, v_k_1411_);
lean_ctor_set(v_reuseFailAlloc_1711_, 2, v_v_1412_);
lean_ctor_set(v_reuseFailAlloc_1711_, 3, v_l_1413_);
lean_ctor_set(v_reuseFailAlloc_1711_, 4, v_l_1694_);
v___x_1707_ = v_reuseFailAlloc_1711_;
goto v_reusejp_1706_;
}
v_reusejp_1706_:
{
lean_object* v___x_1709_; 
if (v_isShared_1417_ == 0)
{
lean_ctor_set(v___x_1416_, 4, v_r_1695_);
lean_ctor_set(v___x_1416_, 3, v___x_1707_);
lean_ctor_set(v___x_1416_, 2, v_v_1698_);
lean_ctor_set(v___x_1416_, 1, v_k_1697_);
lean_ctor_set(v___x_1416_, 0, v___x_1704_);
v___x_1709_ = v___x_1416_;
goto v_reusejp_1708_;
}
else
{
lean_object* v_reuseFailAlloc_1710_; 
v_reuseFailAlloc_1710_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1710_, 0, v___x_1704_);
lean_ctor_set(v_reuseFailAlloc_1710_, 1, v_k_1697_);
lean_ctor_set(v_reuseFailAlloc_1710_, 2, v_v_1698_);
lean_ctor_set(v_reuseFailAlloc_1710_, 3, v___x_1707_);
lean_ctor_set(v_reuseFailAlloc_1710_, 4, v_r_1695_);
v___x_1709_ = v_reuseFailAlloc_1710_;
goto v_reusejp_1708_;
}
v_reusejp_1708_:
{
return v___x_1709_;
}
}
}
}
else
{
lean_object* v_k_1715_; lean_object* v_v_1716_; lean_object* v___x_1718_; uint8_t v_isShared_1719_; uint8_t v_isSharedCheck_1740_; 
v_k_1715_ = lean_ctor_get(v___x_1597_, 1);
v_v_1716_ = lean_ctor_get(v___x_1597_, 2);
v_isSharedCheck_1740_ = !lean_is_exclusive(v___x_1597_);
if (v_isSharedCheck_1740_ == 0)
{
lean_object* v_unused_1741_; lean_object* v_unused_1742_; lean_object* v_unused_1743_; 
v_unused_1741_ = lean_ctor_get(v___x_1597_, 4);
lean_dec(v_unused_1741_);
v_unused_1742_ = lean_ctor_get(v___x_1597_, 3);
lean_dec(v_unused_1742_);
v_unused_1743_ = lean_ctor_get(v___x_1597_, 0);
lean_dec(v_unused_1743_);
v___x_1718_ = v___x_1597_;
v_isShared_1719_ = v_isSharedCheck_1740_;
goto v_resetjp_1717_;
}
else
{
lean_inc(v_v_1716_);
lean_inc(v_k_1715_);
lean_dec(v___x_1597_);
v___x_1718_ = lean_box(0);
v_isShared_1719_ = v_isSharedCheck_1740_;
goto v_resetjp_1717_;
}
v_resetjp_1717_:
{
lean_object* v_k_1720_; lean_object* v_v_1721_; lean_object* v___x_1723_; uint8_t v_isShared_1724_; uint8_t v_isSharedCheck_1736_; 
v_k_1720_ = lean_ctor_get(v_l_1694_, 1);
v_v_1721_ = lean_ctor_get(v_l_1694_, 2);
v_isSharedCheck_1736_ = !lean_is_exclusive(v_l_1694_);
if (v_isSharedCheck_1736_ == 0)
{
lean_object* v_unused_1737_; lean_object* v_unused_1738_; lean_object* v_unused_1739_; 
v_unused_1737_ = lean_ctor_get(v_l_1694_, 4);
lean_dec(v_unused_1737_);
v_unused_1738_ = lean_ctor_get(v_l_1694_, 3);
lean_dec(v_unused_1738_);
v_unused_1739_ = lean_ctor_get(v_l_1694_, 0);
lean_dec(v_unused_1739_);
v___x_1723_ = v_l_1694_;
v_isShared_1724_ = v_isSharedCheck_1736_;
goto v_resetjp_1722_;
}
else
{
lean_inc(v_v_1721_);
lean_inc(v_k_1720_);
lean_dec(v_l_1694_);
v___x_1723_ = lean_box(0);
v_isShared_1724_ = v_isSharedCheck_1736_;
goto v_resetjp_1722_;
}
v_resetjp_1722_:
{
lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1728_; 
v___x_1725_ = lean_unsigned_to_nat(3u);
v___x_1726_ = lean_unsigned_to_nat(1u);
if (v_isShared_1724_ == 0)
{
lean_ctor_set(v___x_1723_, 4, v_r_1695_);
lean_ctor_set(v___x_1723_, 3, v_r_1695_);
lean_ctor_set(v___x_1723_, 2, v_v_1412_);
lean_ctor_set(v___x_1723_, 1, v_k_1411_);
lean_ctor_set(v___x_1723_, 0, v___x_1726_);
v___x_1728_ = v___x_1723_;
goto v_reusejp_1727_;
}
else
{
lean_object* v_reuseFailAlloc_1735_; 
v_reuseFailAlloc_1735_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1735_, 0, v___x_1726_);
lean_ctor_set(v_reuseFailAlloc_1735_, 1, v_k_1411_);
lean_ctor_set(v_reuseFailAlloc_1735_, 2, v_v_1412_);
lean_ctor_set(v_reuseFailAlloc_1735_, 3, v_r_1695_);
lean_ctor_set(v_reuseFailAlloc_1735_, 4, v_r_1695_);
v___x_1728_ = v_reuseFailAlloc_1735_;
goto v_reusejp_1727_;
}
v_reusejp_1727_:
{
lean_object* v___x_1730_; 
if (v_isShared_1719_ == 0)
{
lean_ctor_set(v___x_1718_, 3, v_r_1695_);
lean_ctor_set(v___x_1718_, 0, v___x_1726_);
v___x_1730_ = v___x_1718_;
goto v_reusejp_1729_;
}
else
{
lean_object* v_reuseFailAlloc_1734_; 
v_reuseFailAlloc_1734_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1734_, 0, v___x_1726_);
lean_ctor_set(v_reuseFailAlloc_1734_, 1, v_k_1715_);
lean_ctor_set(v_reuseFailAlloc_1734_, 2, v_v_1716_);
lean_ctor_set(v_reuseFailAlloc_1734_, 3, v_r_1695_);
lean_ctor_set(v_reuseFailAlloc_1734_, 4, v_r_1695_);
v___x_1730_ = v_reuseFailAlloc_1734_;
goto v_reusejp_1729_;
}
v_reusejp_1729_:
{
lean_object* v___x_1732_; 
if (v_isShared_1417_ == 0)
{
lean_ctor_set(v___x_1416_, 4, v___x_1730_);
lean_ctor_set(v___x_1416_, 3, v___x_1728_);
lean_ctor_set(v___x_1416_, 2, v_v_1721_);
lean_ctor_set(v___x_1416_, 1, v_k_1720_);
lean_ctor_set(v___x_1416_, 0, v___x_1725_);
v___x_1732_ = v___x_1416_;
goto v_reusejp_1731_;
}
else
{
lean_object* v_reuseFailAlloc_1733_; 
v_reuseFailAlloc_1733_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1733_, 0, v___x_1725_);
lean_ctor_set(v_reuseFailAlloc_1733_, 1, v_k_1720_);
lean_ctor_set(v_reuseFailAlloc_1733_, 2, v_v_1721_);
lean_ctor_set(v_reuseFailAlloc_1733_, 3, v___x_1728_);
lean_ctor_set(v_reuseFailAlloc_1733_, 4, v___x_1730_);
v___x_1732_ = v_reuseFailAlloc_1733_;
goto v_reusejp_1731_;
}
v_reusejp_1731_:
{
return v___x_1732_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_1744_; 
v_r_1744_ = lean_ctor_get(v___x_1597_, 4);
lean_inc(v_r_1744_);
if (lean_obj_tag(v_r_1744_) == 0)
{
lean_object* v_k_1745_; lean_object* v_v_1746_; lean_object* v___x_1748_; uint8_t v_isShared_1749_; uint8_t v_isSharedCheck_1758_; 
v_k_1745_ = lean_ctor_get(v___x_1597_, 1);
v_v_1746_ = lean_ctor_get(v___x_1597_, 2);
v_isSharedCheck_1758_ = !lean_is_exclusive(v___x_1597_);
if (v_isSharedCheck_1758_ == 0)
{
lean_object* v_unused_1759_; lean_object* v_unused_1760_; lean_object* v_unused_1761_; 
v_unused_1759_ = lean_ctor_get(v___x_1597_, 4);
lean_dec(v_unused_1759_);
v_unused_1760_ = lean_ctor_get(v___x_1597_, 3);
lean_dec(v_unused_1760_);
v_unused_1761_ = lean_ctor_get(v___x_1597_, 0);
lean_dec(v_unused_1761_);
v___x_1748_ = v___x_1597_;
v_isShared_1749_ = v_isSharedCheck_1758_;
goto v_resetjp_1747_;
}
else
{
lean_inc(v_v_1746_);
lean_inc(v_k_1745_);
lean_dec(v___x_1597_);
v___x_1748_ = lean_box(0);
v_isShared_1749_ = v_isSharedCheck_1758_;
goto v_resetjp_1747_;
}
v_resetjp_1747_:
{
lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1753_; 
v___x_1750_ = lean_unsigned_to_nat(3u);
v___x_1751_ = lean_unsigned_to_nat(1u);
if (v_isShared_1749_ == 0)
{
lean_ctor_set(v___x_1748_, 4, v_l_1694_);
lean_ctor_set(v___x_1748_, 2, v_v_1412_);
lean_ctor_set(v___x_1748_, 1, v_k_1411_);
lean_ctor_set(v___x_1748_, 0, v___x_1751_);
v___x_1753_ = v___x_1748_;
goto v_reusejp_1752_;
}
else
{
lean_object* v_reuseFailAlloc_1757_; 
v_reuseFailAlloc_1757_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1757_, 0, v___x_1751_);
lean_ctor_set(v_reuseFailAlloc_1757_, 1, v_k_1411_);
lean_ctor_set(v_reuseFailAlloc_1757_, 2, v_v_1412_);
lean_ctor_set(v_reuseFailAlloc_1757_, 3, v_l_1694_);
lean_ctor_set(v_reuseFailAlloc_1757_, 4, v_l_1694_);
v___x_1753_ = v_reuseFailAlloc_1757_;
goto v_reusejp_1752_;
}
v_reusejp_1752_:
{
lean_object* v___x_1755_; 
if (v_isShared_1417_ == 0)
{
lean_ctor_set(v___x_1416_, 4, v_r_1744_);
lean_ctor_set(v___x_1416_, 3, v___x_1753_);
lean_ctor_set(v___x_1416_, 2, v_v_1746_);
lean_ctor_set(v___x_1416_, 1, v_k_1745_);
lean_ctor_set(v___x_1416_, 0, v___x_1750_);
v___x_1755_ = v___x_1416_;
goto v_reusejp_1754_;
}
else
{
lean_object* v_reuseFailAlloc_1756_; 
v_reuseFailAlloc_1756_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1756_, 0, v___x_1750_);
lean_ctor_set(v_reuseFailAlloc_1756_, 1, v_k_1745_);
lean_ctor_set(v_reuseFailAlloc_1756_, 2, v_v_1746_);
lean_ctor_set(v_reuseFailAlloc_1756_, 3, v___x_1753_);
lean_ctor_set(v_reuseFailAlloc_1756_, 4, v_r_1744_);
v___x_1755_ = v_reuseFailAlloc_1756_;
goto v_reusejp_1754_;
}
v_reusejp_1754_:
{
return v___x_1755_;
}
}
}
}
else
{
lean_object* v___x_1762_; lean_object* v___x_1764_; 
v___x_1762_ = lean_unsigned_to_nat(2u);
if (v_isShared_1417_ == 0)
{
lean_ctor_set(v___x_1416_, 4, v___x_1597_);
lean_ctor_set(v___x_1416_, 3, v_r_1744_);
lean_ctor_set(v___x_1416_, 0, v___x_1762_);
v___x_1764_ = v___x_1416_;
goto v_reusejp_1763_;
}
else
{
lean_object* v_reuseFailAlloc_1765_; 
v_reuseFailAlloc_1765_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1765_, 0, v___x_1762_);
lean_ctor_set(v_reuseFailAlloc_1765_, 1, v_k_1411_);
lean_ctor_set(v_reuseFailAlloc_1765_, 2, v_v_1412_);
lean_ctor_set(v_reuseFailAlloc_1765_, 3, v_r_1744_);
lean_ctor_set(v_reuseFailAlloc_1765_, 4, v___x_1597_);
v___x_1764_ = v_reuseFailAlloc_1765_;
goto v_reusejp_1763_;
}
v_reusejp_1763_:
{
return v___x_1764_;
}
}
}
}
else
{
lean_object* v___x_1766_; lean_object* v___x_1768_; 
v___x_1766_ = lean_unsigned_to_nat(1u);
if (v_isShared_1417_ == 0)
{
lean_ctor_set(v___x_1416_, 4, v___x_1597_);
lean_ctor_set(v___x_1416_, 3, v___x_1597_);
lean_ctor_set(v___x_1416_, 0, v___x_1766_);
v___x_1768_ = v___x_1416_;
goto v_reusejp_1767_;
}
else
{
lean_object* v_reuseFailAlloc_1769_; 
v_reuseFailAlloc_1769_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1769_, 0, v___x_1766_);
lean_ctor_set(v_reuseFailAlloc_1769_, 1, v_k_1411_);
lean_ctor_set(v_reuseFailAlloc_1769_, 2, v_v_1412_);
lean_ctor_set(v_reuseFailAlloc_1769_, 3, v___x_1597_);
lean_ctor_set(v_reuseFailAlloc_1769_, 4, v___x_1597_);
v___x_1768_ = v_reuseFailAlloc_1769_;
goto v_reusejp_1767_;
}
v_reusejp_1767_:
{
return v___x_1768_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1771_; lean_object* v___x_1772_; 
v___x_1771_ = lean_unsigned_to_nat(1u);
v___x_1772_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1772_, 0, v___x_1771_);
lean_ctor_set(v___x_1772_, 1, v_k_1407_);
lean_ctor_set(v___x_1772_, 2, v_v_1408_);
lean_ctor_set(v___x_1772_, 3, v_t_1409_);
lean_ctor_set(v___x_1772_, 4, v_t_1409_);
return v___x_1772_;
}
}
}
static lean_object* _init_l_Lean_Json_setObjVal_x21___closed__2(void){
_start:
{
lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; 
v___x_1775_ = ((lean_object*)(l_Lean_Json_setObjVal_x21___closed__1));
v___x_1776_ = lean_unsigned_to_nat(21u);
v___x_1777_ = lean_unsigned_to_nat(292u);
v___x_1778_ = ((lean_object*)(l_Lean_Json_setObjVal_x21___closed__0));
v___x_1779_ = ((lean_object*)(l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21___closed__0));
v___x_1780_ = l_mkPanicMessageWithDecl(v___x_1779_, v___x_1778_, v___x_1777_, v___x_1776_, v___x_1775_);
return v___x_1780_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_setObjVal_x21(lean_object* v_x_1781_, lean_object* v_x_1782_, lean_object* v_x_1783_){
_start:
{
if (lean_obj_tag(v_x_1781_) == 5)
{
lean_object* v_kvPairs_1784_; lean_object* v___x_1786_; uint8_t v_isShared_1787_; uint8_t v_isSharedCheck_1792_; 
v_kvPairs_1784_ = lean_ctor_get(v_x_1781_, 0);
v_isSharedCheck_1792_ = !lean_is_exclusive(v_x_1781_);
if (v_isSharedCheck_1792_ == 0)
{
v___x_1786_ = v_x_1781_;
v_isShared_1787_ = v_isSharedCheck_1792_;
goto v_resetjp_1785_;
}
else
{
lean_inc(v_kvPairs_1784_);
lean_dec(v_x_1781_);
v___x_1786_ = lean_box(0);
v_isShared_1787_ = v_isSharedCheck_1792_;
goto v_resetjp_1785_;
}
v_resetjp_1785_:
{
lean_object* v___x_1788_; lean_object* v___x_1790_; 
v___x_1788_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg(v_x_1782_, v_x_1783_, v_kvPairs_1784_);
if (v_isShared_1787_ == 0)
{
lean_ctor_set(v___x_1786_, 0, v___x_1788_);
v___x_1790_ = v___x_1786_;
goto v_reusejp_1789_;
}
else
{
lean_object* v_reuseFailAlloc_1791_; 
v_reuseFailAlloc_1791_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1791_, 0, v___x_1788_);
v___x_1790_ = v_reuseFailAlloc_1791_;
goto v_reusejp_1789_;
}
v_reusejp_1789_:
{
return v___x_1790_;
}
}
}
else
{
lean_object* v___x_1793_; lean_object* v___x_1794_; 
lean_dec(v_x_1783_);
lean_dec_ref(v_x_1782_);
lean_dec(v_x_1781_);
v___x_1793_ = lean_obj_once(&l_Lean_Json_setObjVal_x21___closed__2, &l_Lean_Json_setObjVal_x21___closed__2_once, _init_l_Lean_Json_setObjVal_x21___closed__2);
v___x_1794_ = l_panic___at___00Lean_Json_setObjVal_x21_spec__1(v___x_1793_);
return v___x_1794_;
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0_spec__0(lean_object* v_00_u03b2_1795_, lean_object* v_msg_1796_){
_start:
{
lean_object* v___x_1797_; 
v___x_1797_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0_spec__0___redArg(v_msg_1796_);
return v___x_1797_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0(lean_object* v_00_u03b2_1798_, lean_object* v_k_1799_, lean_object* v_v_1800_, lean_object* v_t_1801_){
_start:
{
lean_object* v___x_1802_; 
v___x_1802_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg(v_k_1799_, v_v_1800_, v_t_1801_);
return v___x_1802_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Json_mergeObj_spec__0_spec__0(lean_object* v_init_1803_, lean_object* v_x_1804_){
_start:
{
if (lean_obj_tag(v_x_1804_) == 0)
{
lean_object* v_k_1805_; lean_object* v_v_1806_; lean_object* v_l_1807_; lean_object* v_r_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; 
v_k_1805_ = lean_ctor_get(v_x_1804_, 1);
lean_inc(v_k_1805_);
v_v_1806_ = lean_ctor_get(v_x_1804_, 2);
lean_inc(v_v_1806_);
v_l_1807_ = lean_ctor_get(v_x_1804_, 3);
lean_inc(v_l_1807_);
v_r_1808_ = lean_ctor_get(v_x_1804_, 4);
lean_inc(v_r_1808_);
lean_dec_ref_known(v_x_1804_, 5);
v___x_1809_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Json_mergeObj_spec__0_spec__0(v_init_1803_, v_l_1807_);
v___x_1810_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg(v_k_1805_, v_v_1806_, v___x_1809_);
v_init_1803_ = v___x_1810_;
v_x_1804_ = v_r_1808_;
goto _start;
}
else
{
return v_init_1803_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_mergeObj(lean_object* v_x_1812_, lean_object* v_x_1813_){
_start:
{
if (lean_obj_tag(v_x_1812_) == 5)
{
if (lean_obj_tag(v_x_1813_) == 5)
{
lean_object* v_kvPairs_1814_; lean_object* v_kvPairs_1815_; lean_object* v___x_1817_; uint8_t v_isShared_1818_; uint8_t v_isSharedCheck_1823_; 
v_kvPairs_1814_ = lean_ctor_get(v_x_1812_, 0);
lean_inc(v_kvPairs_1814_);
lean_dec_ref_known(v_x_1812_, 1);
v_kvPairs_1815_ = lean_ctor_get(v_x_1813_, 0);
v_isSharedCheck_1823_ = !lean_is_exclusive(v_x_1813_);
if (v_isSharedCheck_1823_ == 0)
{
v___x_1817_ = v_x_1813_;
v_isShared_1818_ = v_isSharedCheck_1823_;
goto v_resetjp_1816_;
}
else
{
lean_inc(v_kvPairs_1815_);
lean_dec(v_x_1813_);
v___x_1817_ = lean_box(0);
v_isShared_1818_ = v_isSharedCheck_1823_;
goto v_resetjp_1816_;
}
v_resetjp_1816_:
{
lean_object* v___x_1819_; lean_object* v___x_1821_; 
v___x_1819_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Json_mergeObj_spec__0_spec__0(v_kvPairs_1814_, v_kvPairs_1815_);
if (v_isShared_1818_ == 0)
{
lean_ctor_set(v___x_1817_, 0, v___x_1819_);
v___x_1821_ = v___x_1817_;
goto v_reusejp_1820_;
}
else
{
lean_object* v_reuseFailAlloc_1822_; 
v_reuseFailAlloc_1822_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1822_, 0, v___x_1819_);
v___x_1821_ = v_reuseFailAlloc_1822_;
goto v_reusejp_1820_;
}
v_reusejp_1820_:
{
return v___x_1821_;
}
}
}
else
{
lean_dec_ref_known(v_x_1812_, 1);
return v_x_1813_;
}
}
else
{
lean_dec(v_x_1812_);
return v_x_1813_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Json_mergeObj_spec__0(lean_object* v_init_1824_, lean_object* v_t_1825_){
_start:
{
lean_object* v___x_1826_; 
v___x_1826_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Json_mergeObj_spec__0_spec__0(v_init_1824_, v_t_1825_);
return v___x_1826_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_ctorIdx___impl(lean_object* v_x_1827_){
_start:
{
lean_object* v___x_1828_; 
v___x_1828_ = lean_obj_tag_nat(v_x_1827_);
return v___x_1828_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_ctorIdx___impl___boxed(lean_object* v_x_1829_){
_start:
{
lean_object* v_res_1830_; 
v_res_1830_ = l_Lean_Json_Structured_ctorIdx___impl(v_x_1829_);
lean_dec_ref(v_x_1829_);
return v_res_1830_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_ctorElim___redArg(lean_object* v_t_1831_, lean_object* v_k_1832_){
_start:
{
if (lean_obj_tag(v_t_1831_) == 0)
{
lean_object* v_elems_1833_; lean_object* v___x_1834_; 
v_elems_1833_ = lean_ctor_get(v_t_1831_, 0);
lean_inc_ref(v_elems_1833_);
lean_dec_ref_known(v_t_1831_, 1);
v___x_1834_ = lean_apply_1(v_k_1832_, v_elems_1833_);
return v___x_1834_;
}
else
{
lean_object* v_kvPairs_1835_; lean_object* v___x_1836_; 
v_kvPairs_1835_ = lean_ctor_get(v_t_1831_, 0);
lean_inc(v_kvPairs_1835_);
lean_dec_ref_known(v_t_1831_, 1);
v___x_1836_ = lean_apply_1(v_k_1832_, v_kvPairs_1835_);
return v___x_1836_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_ctorElim(lean_object* v_motive_1837_, lean_object* v_ctorIdx_1838_, lean_object* v_t_1839_, lean_object* v_h_1840_, lean_object* v_k_1841_){
_start:
{
lean_object* v___x_1842_; 
v___x_1842_ = l_Lean_Json_Structured_ctorElim___redArg(v_t_1839_, v_k_1841_);
return v___x_1842_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_ctorElim___boxed(lean_object* v_motive_1843_, lean_object* v_ctorIdx_1844_, lean_object* v_t_1845_, lean_object* v_h_1846_, lean_object* v_k_1847_){
_start:
{
lean_object* v_res_1848_; 
v_res_1848_ = l_Lean_Json_Structured_ctorElim(v_motive_1843_, v_ctorIdx_1844_, v_t_1845_, v_h_1846_, v_k_1847_);
lean_dec(v_ctorIdx_1844_);
return v_res_1848_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_arr_elim___redArg(lean_object* v_t_1849_, lean_object* v_arr_1850_){
_start:
{
lean_object* v___x_1851_; 
v___x_1851_ = l_Lean_Json_Structured_ctorElim___redArg(v_t_1849_, v_arr_1850_);
return v___x_1851_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_arr_elim(lean_object* v_motive_1852_, lean_object* v_t_1853_, lean_object* v_h_1854_, lean_object* v_arr_1855_){
_start:
{
lean_object* v___x_1856_; 
v___x_1856_ = l_Lean_Json_Structured_ctorElim___redArg(v_t_1853_, v_arr_1855_);
return v___x_1856_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_obj_elim___redArg(lean_object* v_t_1857_, lean_object* v_obj_1858_){
_start:
{
lean_object* v___x_1859_; 
v___x_1859_ = l_Lean_Json_Structured_ctorElim___redArg(v_t_1857_, v_obj_1858_);
return v___x_1859_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_obj_elim(lean_object* v_motive_1860_, lean_object* v_t_1861_, lean_object* v_h_1862_, lean_object* v_obj_1863_){
_start:
{
lean_object* v___x_1864_; 
v___x_1864_ = l_Lean_Json_Structured_ctorElim___redArg(v_t_1861_, v_obj_1863_);
return v___x_1864_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instCoeArrayStructured___lam__0(lean_object* v_elems_1865_){
_start:
{
lean_object* v___x_1866_; 
v___x_1866_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1866_, 0, v_elems_1865_);
return v___x_1866_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instCoeRawStringStructured___lam__0(lean_object* v_kvPairs_1869_){
_start:
{
lean_object* v___x_1870_; 
v___x_1870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1870_, 0, v_kvPairs_1869_);
return v___x_1870_;
}
}
lean_object* runtime_initialize_Init_Data_Range(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_OfScientific(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Hashable(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_TreeMap_Raw_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Ord_String(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Nat(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Substring(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Macro(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_Json_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Range(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_OfScientific(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_TreeMap_Raw_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Ord_String(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Nat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Substring(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_JsonNumber_ltProp = _init_l_Lean_JsonNumber_ltProp();
lean_mark_persistent(l_Lean_JsonNumber_ltProp);
l_Lean_JsonNumber_instInhabited = _init_l_Lean_JsonNumber_instInhabited();
lean_mark_persistent(l_Lean_JsonNumber_instInhabited);
l_Lean_instInhabitedJson_default = _init_l_Lean_instInhabitedJson_default();
lean_mark_persistent(l_Lean_instInhabitedJson_default);
l_Lean_instInhabitedJson = _init_l_Lean_instInhabitedJson();
lean_mark_persistent(l_Lean_instInhabitedJson);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_Json_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Range(uint8_t builtin);
lean_object* initialize_Init_Data_OfScientific(uint8_t builtin);
lean_object* initialize_Init_Data_Hashable(uint8_t builtin);
lean_object* initialize_Std_Data_TreeMap_Raw_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Ord_String(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Nat(uint8_t builtin);
lean_object* initialize_Init_Data_String_Substring(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Macro(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_Json_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Range(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_OfScientific(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_TreeMap_Raw_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Ord_String(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Nat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Substring(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Json_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_Json_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_Json_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
