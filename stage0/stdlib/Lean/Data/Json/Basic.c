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
uint8_t lean_float_isnan(double);
uint8_t lean_float_isinf(double);
uint8_t lean_float_beq(double, double);
uint8_t lean_float_decLt(double, double);
double lean_float_negate(double);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
double l_Float_ofScientific(lean_object*, uint8_t, lean_object*);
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
static lean_object* l_Lean_JsonNumber_fromFloat_x3f___closed__0;
static const lean_string_object l_Lean_JsonNumber_fromFloat_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "-Infinity"};
static const lean_object* l_Lean_JsonNumber_fromFloat_x3f___closed__1 = (const lean_object*)&l_Lean_JsonNumber_fromFloat_x3f___closed__1_value;
static const lean_ctor_object l_Lean_JsonNumber_fromFloat_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_JsonNumber_fromFloat_x3f___closed__1_value)}};
static const lean_object* l_Lean_JsonNumber_fromFloat_x3f___closed__2 = (const lean_object*)&l_Lean_JsonNumber_fromFloat_x3f___closed__2_value;
static const lean_string_object l_Lean_JsonNumber_fromFloat_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Infinity"};
static const lean_object* l_Lean_JsonNumber_fromFloat_x3f___closed__3 = (const lean_object*)&l_Lean_JsonNumber_fromFloat_x3f___closed__3_value;
static const lean_ctor_object l_Lean_JsonNumber_fromFloat_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_JsonNumber_fromFloat_x3f___closed__3_value)}};
static const lean_object* l_Lean_JsonNumber_fromFloat_x3f___closed__4 = (const lean_object*)&l_Lean_JsonNumber_fromFloat_x3f___closed__4_value;
static const lean_string_object l_Lean_JsonNumber_fromFloat_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "NaN"};
static const lean_object* l_Lean_JsonNumber_fromFloat_x3f___closed__5 = (const lean_object*)&l_Lean_JsonNumber_fromFloat_x3f___closed__5_value;
static const lean_ctor_object l_Lean_JsonNumber_fromFloat_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_JsonNumber_fromFloat_x3f___closed__5_value)}};
static const lean_object* l_Lean_JsonNumber_fromFloat_x3f___closed__6 = (const lean_object*)&l_Lean_JsonNumber_fromFloat_x3f___closed__6_value;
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObj_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObj_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_Json_getArr_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "array expected"};
static const lean_object* l_Lean_Json_getArr_x3f___closed__0 = (const lean_object*)&l_Lean_Json_getArr_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Json_getArr_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Json_getArr_x3f___closed__0_value)}};
static const lean_object* l_Lean_Json_getArr_x3f___closed__1 = (const lean_object*)&l_Lean_Json_getArr_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getArr_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getArr_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_Json_getStr_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "String expected"};
static const lean_object* l_Lean_Json_getStr_x3f___closed__0 = (const lean_object*)&l_Lean_Json_getStr_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Json_getStr_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Json_getStr_x3f___closed__0_value)}};
static const lean_object* l_Lean_Json_getStr_x3f___closed__1 = (const lean_object*)&l_Lean_Json_getStr_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getStr_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getStr_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_Json_getNat_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Natural number expected"};
static const lean_object* l_Lean_Json_getNat_x3f___closed__0 = (const lean_object*)&l_Lean_Json_getNat_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Json_getNat_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Json_getNat_x3f___closed__0_value)}};
static const lean_object* l_Lean_Json_getNat_x3f___closed__1 = (const lean_object*)&l_Lean_Json_getNat_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getNat_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getNat_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_Json_getInt_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Integer expected"};
static const lean_object* l_Lean_Json_getInt_x3f___closed__0 = (const lean_object*)&l_Lean_Json_getInt_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Json_getInt_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Json_getInt_x3f___closed__0_value)}};
static const lean_object* l_Lean_Json_getInt_x3f___closed__1 = (const lean_object*)&l_Lean_Json_getInt_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getInt_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getInt_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_Json_getBool_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Bool expected"};
static const lean_object* l_Lean_Json_getBool_x3f___closed__0 = (const lean_object*)&l_Lean_Json_getBool_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Json_getBool_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Json_getBool_x3f___closed__0_value)}};
static const lean_object* l_Lean_Json_getBool_x3f___closed__1 = (const lean_object*)&l_Lean_Json_getBool_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getBool_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getBool_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_Json_getNum_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "number expected"};
static const lean_object* l_Lean_Json_getNum_x3f___closed__0 = (const lean_object*)&l_Lean_Json_getNum_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Json_getNum_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Json_getNum_x3f___closed__0_value)}};
static const lean_object* l_Lean_Json_getNum_x3f___closed__1 = (const lean_object*)&l_Lean_Json_getNum_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getNum_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getNum_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_Json_getObjVal_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "property not found: "};
static const lean_object* l_Lean_Json_getObjVal_x3f___closed__0 = (const lean_object*)&l_Lean_Json_getObjVal_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Json_getObjVal_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Json_getObj_x3f___closed__0_value)}};
static const lean_object* l_Lean_Json_getObjVal_x3f___closed__1 = (const lean_object*)&l_Lean_Json_getObjVal_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjVal_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjVal_x3f___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Json_getArrVal_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "index out of bounds: "};
static const lean_object* l_Lean_Json_getArrVal_x3f___closed__0 = (const lean_object*)&l_Lean_Json_getArrVal_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Json_getArrVal_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Json_getArr_x3f___closed__0_value)}};
static const lean_object* l_Lean_Json_getArrVal_x3f___closed__1 = (const lean_object*)&l_Lean_Json_getArrVal_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getArrVal_x3f(lean_object*, lean_object*);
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
uint8_t v___x_206_; 
v___x_206_ = lean_nat_dec_lt(v_begPos_204_, v_i_205_);
if (v___x_206_ == 0)
{
return v_i_205_;
}
else
{
lean_object* v_i_x27_207_; uint32_t v_c_208_; uint32_t v___x_209_; uint8_t v___x_210_; 
v_i_x27_207_ = lean_string_utf8_prev(v_s_203_, v_i_205_);
v_c_208_ = lean_string_utf8_get(v_s_203_, v_i_x27_207_);
v___x_209_ = 48;
v___x_210_ = lean_uint32_dec_eq(v_c_208_, v___x_209_);
if (v___x_210_ == 0)
{
lean_dec(v_i_x27_207_);
return v_i_205_;
}
else
{
lean_dec(v_i_205_);
v_i_205_ = v_i_x27_207_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_takeRightWhileAux___at___00Lean_JsonNumber_toString_spec__0___boxed(lean_object* v_s_212_, lean_object* v_begPos_213_, lean_object* v_i_214_){
_start:
{
lean_object* v_res_215_; 
v_res_215_ = l_Substring_Raw_takeRightWhileAux___at___00Lean_JsonNumber_toString_spec__0(v_s_212_, v_begPos_213_, v_i_214_);
lean_dec(v_begPos_213_);
lean_dec_ref(v_s_212_);
return v_res_215_;
}
}
static lean_object* _init_l_Lean_JsonNumber_toString___closed__3(void){
_start:
{
lean_object* v___x_219_; lean_object* v___x_220_; 
v___x_219_ = lean_unsigned_to_nat(9u);
v___x_220_ = lean_nat_to_int(v___x_219_);
return v___x_220_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_toString(lean_object* v_x_223_){
_start:
{
lean_object* v___y_225_; lean_object* v___y_226_; lean_object* v___y_227_; lean_object* v___y_228_; lean_object* v_mantissa_234_; lean_object* v_exponent_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___y_239_; lean_object* v___y_240_; lean_object* v___y_241_; lean_object* v___y_242_; lean_object* v___y_243_; lean_object* v___y_258_; lean_object* v___y_259_; lean_object* v___y_260_; lean_object* v___y_272_; uint8_t v___x_281_; 
v_mantissa_234_ = lean_ctor_get(v_x_223_, 0);
lean_inc(v_mantissa_234_);
v_exponent_235_ = lean_ctor_get(v_x_223_, 1);
lean_inc(v_exponent_235_);
lean_dec_ref(v_x_223_);
v___x_236_ = lean_unsigned_to_nat(0u);
v___x_237_ = lean_obj_once(&l_Lean_instHashableJsonNumber_hash___closed__0, &l_Lean_instHashableJsonNumber_hash___closed__0_once, _init_l_Lean_instHashableJsonNumber_hash___closed__0);
v___x_281_ = lean_int_dec_eq(v_mantissa_234_, v___x_237_);
if (v___x_281_ == 0)
{
uint8_t v___x_282_; 
v___x_282_ = lean_nat_dec_eq(v_exponent_235_, v___x_236_);
if (v___x_282_ == 0)
{
uint8_t v___x_283_; 
v___x_283_ = lean_int_dec_le(v___x_237_, v_mantissa_234_);
if (v___x_283_ == 0)
{
lean_object* v___x_284_; 
v___x_284_ = ((lean_object*)(l_Lean_JsonNumber_toString___closed__4));
v___y_272_ = v___x_284_;
goto v___jp_271_;
}
else
{
lean_object* v___x_285_; 
v___x_285_ = ((lean_object*)(l_Lean_JsonNumber_toString___closed__2));
v___y_272_ = v___x_285_;
goto v___jp_271_;
}
}
else
{
lean_object* v___x_286_; 
lean_dec(v_exponent_235_);
v___x_286_ = l_Int_repr(v_mantissa_234_);
lean_dec(v_mantissa_234_);
return v___x_286_;
}
}
else
{
lean_object* v___x_287_; 
lean_dec(v_exponent_235_);
lean_dec(v_mantissa_234_);
v___x_287_ = ((lean_object*)(l_Lean_JsonNumber_toString___closed__5));
return v___x_287_;
}
v___jp_224_:
{
lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; 
lean_inc_ref(v___y_225_);
v___x_229_ = lean_string_append(v___y_225_, v___y_226_);
lean_dec_ref(v___y_226_);
v___x_230_ = ((lean_object*)(l_Lean_JsonNumber_toString___closed__0));
v___x_231_ = lean_string_append(v___x_229_, v___x_230_);
v___x_232_ = lean_string_append(v___x_231_, v___y_227_);
lean_dec_ref(v___y_227_);
v___x_233_ = lean_string_append(v___x_232_, v___y_228_);
lean_dec_ref(v___y_228_);
return v___x_233_;
}
v___jp_238_:
{
lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v_e_250_; lean_object* v_right_251_; uint8_t v___x_252_; 
v___x_244_ = lean_nat_add(v___y_239_, v___y_243_);
lean_dec(v___y_243_);
lean_dec(v___y_239_);
v___x_245_ = l_Nat_reprFast(v___x_244_);
lean_dec(v___x_244_);
v___x_246_ = lean_string_utf8_byte_size(v___x_245_);
lean_inc_ref(v___x_245_);
v___x_247_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_247_, 0, v___x_245_);
lean_ctor_set(v___x_247_, 1, v___x_236_);
lean_ctor_set(v___x_247_, 2, v___x_246_);
v___x_248_ = lean_unsigned_to_nat(1u);
v___x_249_ = l_Substring_Raw_nextn(v___x_247_, v___x_248_, v___x_236_);
lean_dec_ref_known(v___x_247_, 3);
v_e_250_ = l_Substring_Raw_takeRightWhileAux___at___00Lean_JsonNumber_toString_spec__0(v___x_245_, v___x_249_, v___x_246_);
v_right_251_ = lean_string_utf8_extract(v___x_245_, v___x_249_, v_e_250_);
lean_dec(v_e_250_);
lean_dec(v___x_249_);
lean_dec_ref(v___x_245_);
v___x_252_ = lean_int_dec_eq(v___y_242_, v___x_237_);
if (v___x_252_ == 0)
{
lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; 
v___x_253_ = ((lean_object*)(l_Lean_JsonNumber_toString___closed__1));
v___x_254_ = l_Int_repr(v___y_242_);
lean_dec(v___y_242_);
v___x_255_ = lean_string_append(v___x_253_, v___x_254_);
lean_dec_ref(v___x_254_);
v___y_225_ = v___y_240_;
v___y_226_ = v___y_241_;
v___y_227_ = v_right_251_;
v___y_228_ = v___x_255_;
goto v___jp_224_;
}
else
{
lean_object* v___x_256_; 
lean_dec(v___y_242_);
v___x_256_ = ((lean_object*)(l_Lean_JsonNumber_toString___closed__2));
v___y_225_ = v___y_240_;
v___y_226_ = v___y_241_;
v___y_227_ = v_right_251_;
v___y_228_ = v___x_256_;
goto v___jp_224_;
}
}
v___jp_257_:
{
lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v_e_x27_264_; lean_object* v___x_265_; lean_object* v_left_266_; lean_object* v___x_267_; uint8_t v___x_268_; 
v___x_261_ = lean_unsigned_to_nat(10u);
v___x_262_ = lean_nat_abs(v___y_260_);
v___x_263_ = lean_nat_sub(v_exponent_235_, v___x_262_);
lean_dec(v___x_262_);
lean_dec(v_exponent_235_);
v_e_x27_264_ = lean_nat_pow(v___x_261_, v___x_263_);
lean_dec(v___x_263_);
v___x_265_ = lean_nat_div(v___y_259_, v_e_x27_264_);
v_left_266_ = l_Nat_reprFast(v___x_265_);
lean_dec(v___x_265_);
v___x_267_ = lean_nat_mod(v___y_259_, v_e_x27_264_);
lean_dec(v___y_259_);
v___x_268_ = lean_nat_dec_eq(v___x_267_, v___x_236_);
if (v___x_268_ == 0)
{
v___y_239_ = v_e_x27_264_;
v___y_240_ = v___y_258_;
v___y_241_ = v_left_266_;
v___y_242_ = v___y_260_;
v___y_243_ = v___x_267_;
goto v___jp_238_;
}
else
{
uint8_t v___x_269_; 
v___x_269_ = lean_int_dec_eq(v___y_260_, v___x_237_);
if (v___x_269_ == 0)
{
v___y_239_ = v_e_x27_264_;
v___y_240_ = v___y_258_;
v___y_241_ = v_left_266_;
v___y_242_ = v___y_260_;
v___y_243_ = v___x_267_;
goto v___jp_238_;
}
else
{
lean_object* v___x_270_; 
lean_dec(v___x_267_);
lean_dec(v_e_x27_264_);
lean_dec(v___y_260_);
lean_inc_ref(v___y_258_);
v___x_270_ = lean_string_append(v___y_258_, v_left_266_);
lean_dec_ref(v_left_266_);
return v___x_270_;
}
}
}
v___jp_271_:
{
lean_object* v_m_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v_exp_279_; uint8_t v___x_280_; 
v_m_273_ = lean_nat_abs(v_mantissa_234_);
lean_dec(v_mantissa_234_);
v___x_274_ = lean_obj_once(&l_Lean_JsonNumber_toString___closed__3, &l_Lean_JsonNumber_toString___closed__3_once, _init_l_Lean_JsonNumber_toString___closed__3);
lean_inc(v_m_273_);
v___x_275_ = l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_countDigits(v_m_273_);
v___x_276_ = lean_nat_to_int(v___x_275_);
v___x_277_ = lean_int_add(v___x_274_, v___x_276_);
lean_dec(v___x_276_);
lean_inc(v_exponent_235_);
v___x_278_ = lean_nat_to_int(v_exponent_235_);
v_exp_279_ = lean_int_sub(v___x_277_, v___x_278_);
lean_dec(v___x_278_);
lean_dec(v___x_277_);
v___x_280_ = lean_int_dec_lt(v_exp_279_, v___x_237_);
if (v___x_280_ == 0)
{
lean_dec(v_exp_279_);
v___y_258_ = v___y_272_;
v___y_259_ = v_m_273_;
v___y_260_ = v___x_237_;
goto v___jp_257_;
}
else
{
v___y_258_ = v___y_272_;
v___y_259_ = v_m_273_;
v___y_260_ = v_exp_279_;
goto v___jp_257_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_shiftl(lean_object* v_x_288_, lean_object* v_x_289_){
_start:
{
lean_object* v_mantissa_290_; lean_object* v_exponent_291_; lean_object* v___x_293_; uint8_t v_isShared_294_; uint8_t v_isSharedCheck_304_; 
v_mantissa_290_ = lean_ctor_get(v_x_288_, 0);
v_exponent_291_ = lean_ctor_get(v_x_288_, 1);
v_isSharedCheck_304_ = !lean_is_exclusive(v_x_288_);
if (v_isSharedCheck_304_ == 0)
{
v___x_293_ = v_x_288_;
v_isShared_294_ = v_isSharedCheck_304_;
goto v_resetjp_292_;
}
else
{
lean_inc(v_exponent_291_);
lean_inc(v_mantissa_290_);
lean_dec(v_x_288_);
v___x_293_ = lean_box(0);
v_isShared_294_ = v_isSharedCheck_304_;
goto v_resetjp_292_;
}
v_resetjp_292_:
{
lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_302_; 
v___x_295_ = lean_unsigned_to_nat(10u);
v___x_296_ = lean_nat_sub(v_x_289_, v_exponent_291_);
v___x_297_ = lean_nat_pow(v___x_295_, v___x_296_);
lean_dec(v___x_296_);
v___x_298_ = lean_nat_to_int(v___x_297_);
v___x_299_ = lean_int_mul(v_mantissa_290_, v___x_298_);
lean_dec(v___x_298_);
lean_dec(v_mantissa_290_);
v___x_300_ = lean_nat_sub(v_exponent_291_, v_x_289_);
lean_dec(v_exponent_291_);
if (v_isShared_294_ == 0)
{
lean_ctor_set(v___x_293_, 1, v___x_300_);
lean_ctor_set(v___x_293_, 0, v___x_299_);
v___x_302_ = v___x_293_;
goto v_reusejp_301_;
}
else
{
lean_object* v_reuseFailAlloc_303_; 
v_reuseFailAlloc_303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_303_, 0, v___x_299_);
lean_ctor_set(v_reuseFailAlloc_303_, 1, v___x_300_);
v___x_302_ = v_reuseFailAlloc_303_;
goto v_reusejp_301_;
}
v_reusejp_301_:
{
return v___x_302_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_shiftl___boxed(lean_object* v_x_305_, lean_object* v_x_306_){
_start:
{
lean_object* v_res_307_; 
v_res_307_ = l_Lean_JsonNumber_shiftl(v_x_305_, v_x_306_);
lean_dec(v_x_306_);
return v_res_307_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_shiftr(lean_object* v_x_308_, lean_object* v_x_309_){
_start:
{
lean_object* v_mantissa_310_; lean_object* v_exponent_311_; lean_object* v___x_313_; uint8_t v_isShared_314_; uint8_t v_isSharedCheck_319_; 
v_mantissa_310_ = lean_ctor_get(v_x_308_, 0);
v_exponent_311_ = lean_ctor_get(v_x_308_, 1);
v_isSharedCheck_319_ = !lean_is_exclusive(v_x_308_);
if (v_isSharedCheck_319_ == 0)
{
v___x_313_ = v_x_308_;
v_isShared_314_ = v_isSharedCheck_319_;
goto v_resetjp_312_;
}
else
{
lean_inc(v_exponent_311_);
lean_inc(v_mantissa_310_);
lean_dec(v_x_308_);
v___x_313_ = lean_box(0);
v_isShared_314_ = v_isSharedCheck_319_;
goto v_resetjp_312_;
}
v_resetjp_312_:
{
lean_object* v___x_315_; lean_object* v___x_317_; 
v___x_315_ = lean_nat_add(v_exponent_311_, v_x_309_);
lean_dec(v_exponent_311_);
if (v_isShared_314_ == 0)
{
lean_ctor_set(v___x_313_, 1, v___x_315_);
v___x_317_ = v___x_313_;
goto v_reusejp_316_;
}
else
{
lean_object* v_reuseFailAlloc_318_; 
v_reuseFailAlloc_318_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_318_, 0, v_mantissa_310_);
lean_ctor_set(v_reuseFailAlloc_318_, 1, v___x_315_);
v___x_317_ = v_reuseFailAlloc_318_;
goto v_reusejp_316_;
}
v_reusejp_316_:
{
return v___x_317_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_shiftr___boxed(lean_object* v_x_320_, lean_object* v_x_321_){
_start:
{
lean_object* v_res_322_; 
v_res_322_ = l_Lean_JsonNumber_shiftr(v_x_320_, v_x_321_);
lean_dec(v_x_321_);
return v_res_322_;
}
}
static lean_object* _init_l_Lean_JsonNumber_instRepr___lam__0___closed__4(void){
_start:
{
lean_object* v___x_330_; lean_object* v___x_331_; 
v___x_330_ = ((lean_object*)(l_Lean_JsonNumber_instRepr___lam__0___closed__0));
v___x_331_ = lean_string_length(v___x_330_);
return v___x_331_;
}
}
static lean_object* _init_l_Lean_JsonNumber_instRepr___lam__0___closed__5(void){
_start:
{
lean_object* v___x_332_; lean_object* v___x_333_; 
v___x_332_ = lean_obj_once(&l_Lean_JsonNumber_instRepr___lam__0___closed__4, &l_Lean_JsonNumber_instRepr___lam__0___closed__4_once, _init_l_Lean_JsonNumber_instRepr___lam__0___closed__4);
v___x_333_ = lean_nat_to_int(v___x_332_);
return v___x_333_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_instRepr___lam__0(lean_object* v_x_338_, lean_object* v_x_339_){
_start:
{
lean_object* v_mantissa_340_; lean_object* v_exponent_341_; lean_object* v___x_343_; uint8_t v_isShared_344_; uint8_t v_isSharedCheck_370_; 
v_mantissa_340_ = lean_ctor_get(v_x_338_, 0);
v_exponent_341_ = lean_ctor_get(v_x_338_, 1);
v_isSharedCheck_370_ = !lean_is_exclusive(v_x_338_);
if (v_isSharedCheck_370_ == 0)
{
v___x_343_ = v_x_338_;
v_isShared_344_ = v_isSharedCheck_370_;
goto v_resetjp_342_;
}
else
{
lean_inc(v_exponent_341_);
lean_inc(v_mantissa_340_);
lean_dec(v_x_338_);
v___x_343_ = lean_box(0);
v_isShared_344_ = v_isSharedCheck_370_;
goto v_resetjp_342_;
}
v_resetjp_342_:
{
lean_object* v___y_346_; lean_object* v___x_362_; lean_object* v___x_363_; uint8_t v___x_364_; 
v___x_362_ = lean_unsigned_to_nat(0u);
v___x_363_ = lean_obj_once(&l_Lean_instHashableJsonNumber_hash___closed__0, &l_Lean_instHashableJsonNumber_hash___closed__0_once, _init_l_Lean_instHashableJsonNumber_hash___closed__0);
v___x_364_ = lean_int_dec_lt(v_mantissa_340_, v___x_363_);
if (v___x_364_ == 0)
{
lean_object* v___x_365_; lean_object* v___x_366_; 
v___x_365_ = l_Int_repr(v_mantissa_340_);
lean_dec(v_mantissa_340_);
v___x_366_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_366_, 0, v___x_365_);
v___y_346_ = v___x_366_;
goto v___jp_345_;
}
else
{
lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; 
v___x_367_ = l_Int_repr(v_mantissa_340_);
lean_dec(v_mantissa_340_);
v___x_368_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_368_, 0, v___x_367_);
v___x_369_ = l_Repr_addAppParen(v___x_368_, v___x_362_);
v___y_346_ = v___x_369_;
goto v___jp_345_;
}
v___jp_345_:
{
lean_object* v___x_347_; lean_object* v___x_349_; 
v___x_347_ = ((lean_object*)(l_Lean_JsonNumber_instRepr___lam__0___closed__2));
if (v_isShared_344_ == 0)
{
lean_ctor_set_tag(v___x_343_, 5);
lean_ctor_set(v___x_343_, 1, v___x_347_);
lean_ctor_set(v___x_343_, 0, v___y_346_);
v___x_349_ = v___x_343_;
goto v_reusejp_348_;
}
else
{
lean_object* v_reuseFailAlloc_361_; 
v_reuseFailAlloc_361_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_361_, 0, v___y_346_);
lean_ctor_set(v_reuseFailAlloc_361_, 1, v___x_347_);
v___x_349_ = v_reuseFailAlloc_361_;
goto v_reusejp_348_;
}
v_reusejp_348_:
{
lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; uint8_t v___x_359_; lean_object* v___x_360_; 
v___x_350_ = l_Nat_reprFast(v_exponent_341_);
lean_dec(v_exponent_341_);
v___x_351_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_351_, 0, v___x_350_);
v___x_352_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_352_, 0, v___x_349_);
lean_ctor_set(v___x_352_, 1, v___x_351_);
v___x_353_ = lean_obj_once(&l_Lean_JsonNumber_instRepr___lam__0___closed__5, &l_Lean_JsonNumber_instRepr___lam__0___closed__5_once, _init_l_Lean_JsonNumber_instRepr___lam__0___closed__5);
v___x_354_ = ((lean_object*)(l_Lean_JsonNumber_instRepr___lam__0___closed__6));
v___x_355_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_355_, 0, v___x_354_);
lean_ctor_set(v___x_355_, 1, v___x_352_);
v___x_356_ = ((lean_object*)(l_Lean_JsonNumber_instRepr___lam__0___closed__7));
v___x_357_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_357_, 0, v___x_355_);
lean_ctor_set(v___x_357_, 1, v___x_356_);
v___x_358_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_358_, 0, v___x_353_);
lean_ctor_set(v___x_358_, 1, v___x_357_);
v___x_359_ = 0;
v___x_360_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_360_, 0, v___x_358_);
lean_ctor_set_uint8(v___x_360_, sizeof(void*)*1, v___x_359_);
return v___x_360_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_instRepr___lam__0___boxed(lean_object* v_x_371_, lean_object* v_x_372_){
_start:
{
lean_object* v_res_373_; 
v_res_373_ = l_Lean_JsonNumber_instRepr___lam__0(v_x_371_, v_x_372_);
lean_dec(v_x_372_);
return v_res_373_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_instOfScientific___lam__0(lean_object* v_mantissa_376_, uint8_t v_exponentSign_377_, lean_object* v_decimalExponent_378_){
_start:
{
if (v_exponentSign_377_ == 0)
{
lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; 
v___x_379_ = lean_unsigned_to_nat(10u);
v___x_380_ = lean_nat_pow(v___x_379_, v_decimalExponent_378_);
lean_dec(v_decimalExponent_378_);
v___x_381_ = lean_nat_mul(v_mantissa_376_, v___x_380_);
lean_dec(v___x_380_);
lean_dec(v_mantissa_376_);
v___x_382_ = lean_nat_to_int(v___x_381_);
v___x_383_ = lean_unsigned_to_nat(0u);
v___x_384_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_384_, 0, v___x_382_);
lean_ctor_set(v___x_384_, 1, v___x_383_);
return v___x_384_;
}
else
{
lean_object* v___x_385_; lean_object* v___x_386_; 
v___x_385_ = lean_nat_to_int(v_mantissa_376_);
v___x_386_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_386_, 0, v___x_385_);
lean_ctor_set(v___x_386_, 1, v_decimalExponent_378_);
return v___x_386_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_instOfScientific___lam__0___boxed(lean_object* v_mantissa_387_, lean_object* v_exponentSign_388_, lean_object* v_decimalExponent_389_){
_start:
{
uint8_t v_exponentSign_boxed_390_; lean_object* v_res_391_; 
v_exponentSign_boxed_390_ = lean_unbox(v_exponentSign_388_);
v_res_391_ = l_Lean_JsonNumber_instOfScientific___lam__0(v_mantissa_387_, v_exponentSign_boxed_390_, v_decimalExponent_389_);
return v_res_391_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_instNeg___lam__0(lean_object* v_jn_394_){
_start:
{
lean_object* v_mantissa_395_; lean_object* v_exponent_396_; lean_object* v___x_398_; uint8_t v_isShared_399_; uint8_t v_isSharedCheck_404_; 
v_mantissa_395_ = lean_ctor_get(v_jn_394_, 0);
v_exponent_396_ = lean_ctor_get(v_jn_394_, 1);
v_isSharedCheck_404_ = !lean_is_exclusive(v_jn_394_);
if (v_isSharedCheck_404_ == 0)
{
v___x_398_ = v_jn_394_;
v_isShared_399_ = v_isSharedCheck_404_;
goto v_resetjp_397_;
}
else
{
lean_inc(v_exponent_396_);
lean_inc(v_mantissa_395_);
lean_dec(v_jn_394_);
v___x_398_ = lean_box(0);
v_isShared_399_ = v_isSharedCheck_404_;
goto v_resetjp_397_;
}
v_resetjp_397_:
{
lean_object* v___x_400_; lean_object* v___x_402_; 
v___x_400_ = lean_int_neg(v_mantissa_395_);
lean_dec(v_mantissa_395_);
if (v_isShared_399_ == 0)
{
lean_ctor_set(v___x_398_, 0, v___x_400_);
v___x_402_ = v___x_398_;
goto v_reusejp_401_;
}
else
{
lean_object* v_reuseFailAlloc_403_; 
v_reuseFailAlloc_403_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_403_, 0, v___x_400_);
lean_ctor_set(v_reuseFailAlloc_403_, 1, v_exponent_396_);
v___x_402_ = v_reuseFailAlloc_403_;
goto v_reusejp_401_;
}
v_reusejp_401_:
{
return v___x_402_;
}
}
}
}
static lean_object* _init_l_Lean_JsonNumber_instInhabited___closed__0(void){
_start:
{
lean_object* v___x_407_; lean_object* v___x_408_; 
v___x_407_ = lean_unsigned_to_nat(0u);
v___x_408_ = l_Lean_JsonNumber_fromNat(v___x_407_);
return v___x_408_;
}
}
static lean_object* _init_l_Lean_JsonNumber_instInhabited(void){
_start:
{
lean_object* v___x_409_; 
v___x_409_ = lean_obj_once(&l_Lean_JsonNumber_instInhabited___closed__0, &l_Lean_JsonNumber_instInhabited___closed__0_once, _init_l_Lean_JsonNumber_instInhabited___closed__0);
return v___x_409_;
}
}
LEAN_EXPORT double l_Lean_JsonNumber_toFloat(lean_object* v_x_410_){
_start:
{
lean_object* v_mantissa_411_; lean_object* v_exponent_412_; double v___y_414_; lean_object* v___x_419_; uint8_t v___x_420_; 
v_mantissa_411_ = lean_ctor_get(v_x_410_, 0);
lean_inc(v_mantissa_411_);
v_exponent_412_ = lean_ctor_get(v_x_410_, 1);
lean_inc(v_exponent_412_);
lean_dec_ref(v_x_410_);
v___x_419_ = lean_obj_once(&l_Lean_instHashableJsonNumber_hash___closed__0, &l_Lean_instHashableJsonNumber_hash___closed__0_once, _init_l_Lean_instHashableJsonNumber_hash___closed__0);
v___x_420_ = lean_int_dec_le(v___x_419_, v_mantissa_411_);
if (v___x_420_ == 0)
{
double v___x_421_; 
v___x_421_ = lean_float_of_bits(13830554455654793216ULL);
v___y_414_ = v___x_421_;
goto v___jp_413_;
}
else
{
lean_object* v___x_422_; lean_object* v___x_423_; double v___x_424_; 
v___x_422_ = lean_unsigned_to_nat(10u);
v___x_423_ = lean_unsigned_to_nat(1u);
v___x_424_ = l_Float_ofScientific(v___x_422_, v___x_420_, v___x_423_);
v___y_414_ = v___x_424_;
goto v___jp_413_;
}
v___jp_413_:
{
lean_object* v___x_415_; uint8_t v___x_416_; double v___x_417_; double v___x_418_; 
v___x_415_ = lean_nat_abs(v_mantissa_411_);
lean_dec(v_mantissa_411_);
v___x_416_ = 1;
v___x_417_ = l_Float_ofScientific(v___x_415_, v___x_416_, v_exponent_412_);
v___x_418_ = lean_float_mul(v___y_414_, v___x_417_);
return v___x_418_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_toFloat___boxed(lean_object* v_x_425_){
_start:
{
double v_res_426_; lean_object* v_r_427_; 
v_res_426_ = l_Lean_JsonNumber_toFloat(v_x_425_);
v_r_427_ = lean_box_float(v_res_426_);
return v_r_427_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21_spec__0(lean_object* v_msg_428_){
_start:
{
lean_object* v___x_429_; lean_object* v___x_430_; 
v___x_429_ = l_Lean_JsonNumber_instInhabited;
v___x_430_ = lean_panic_fn_borrowed(v___x_429_, v_msg_428_);
return v___x_430_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21(double v_x_434_){
_start:
{
lean_object* v___x_435_; lean_object* v___x_436_; 
v___x_435_ = lean_float_to_string(v_x_434_);
v___x_436_ = l_Lean_Syntax_decodeScientificLitVal_x3f(v___x_435_);
if (!lean_is_scalar(v___x_436_))
{
lean_object* v_val_445_; lean_object* v_snd_446_; lean_object* v_fst_447_; uint8_t v___x_448_; 
lean_dec_ref(v___x_435_);
v_val_445_ = lean_ctor_get(v___x_436_, 0);
lean_inc(v_val_445_);
lean_dec_ref_known(v___x_436_, 1);
v_snd_446_ = lean_ctor_get(v_val_445_, 1);
lean_inc(v_snd_446_);
v_fst_447_ = lean_ctor_get(v_snd_446_, 0);
v___x_448_ = lean_unbox(v_fst_447_);
if (v___x_448_ == 0)
{
lean_object* v_fst_449_; lean_object* v_snd_450_; lean_object* v___x_452_; uint8_t v_isShared_453_; uint8_t v_isSharedCheck_462_; 
v_fst_449_ = lean_ctor_get(v_val_445_, 0);
lean_inc(v_fst_449_);
lean_dec(v_val_445_);
v_snd_450_ = lean_ctor_get(v_snd_446_, 1);
v_isSharedCheck_462_ = !lean_is_exclusive(v_snd_446_);
if (v_isSharedCheck_462_ == 0)
{
lean_object* v_unused_463_; 
v_unused_463_ = lean_ctor_get(v_snd_446_, 0);
lean_dec(v_unused_463_);
v___x_452_ = v_snd_446_;
v_isShared_453_ = v_isSharedCheck_462_;
goto v_resetjp_451_;
}
else
{
lean_inc(v_snd_450_);
lean_dec(v_snd_446_);
v___x_452_ = lean_box(0);
v_isShared_453_ = v_isSharedCheck_462_;
goto v_resetjp_451_;
}
v_resetjp_451_:
{
lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_460_; 
v___x_454_ = lean_unsigned_to_nat(10u);
v___x_455_ = lean_nat_pow(v___x_454_, v_snd_450_);
lean_dec(v_snd_450_);
v___x_456_ = lean_nat_mul(v_fst_449_, v___x_455_);
lean_dec(v___x_455_);
lean_dec(v_fst_449_);
v___x_457_ = lean_nat_to_int(v___x_456_);
v___x_458_ = lean_unsigned_to_nat(0u);
if (v_isShared_453_ == 0)
{
lean_ctor_set(v___x_452_, 1, v___x_458_);
lean_ctor_set(v___x_452_, 0, v___x_457_);
v___x_460_ = v___x_452_;
goto v_reusejp_459_;
}
else
{
lean_object* v_reuseFailAlloc_461_; 
v_reuseFailAlloc_461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_461_, 0, v___x_457_);
lean_ctor_set(v_reuseFailAlloc_461_, 1, v___x_458_);
v___x_460_ = v_reuseFailAlloc_461_;
goto v_reusejp_459_;
}
v_reusejp_459_:
{
return v___x_460_;
}
}
}
else
{
lean_object* v_fst_464_; lean_object* v_snd_465_; lean_object* v___x_467_; uint8_t v_isShared_468_; uint8_t v_isSharedCheck_473_; 
v_fst_464_ = lean_ctor_get(v_val_445_, 0);
lean_inc(v_fst_464_);
lean_dec(v_val_445_);
v_snd_465_ = lean_ctor_get(v_snd_446_, 1);
v_isSharedCheck_473_ = !lean_is_exclusive(v_snd_446_);
if (v_isSharedCheck_473_ == 0)
{
lean_object* v_unused_474_; 
v_unused_474_ = lean_ctor_get(v_snd_446_, 0);
lean_dec(v_unused_474_);
v___x_467_ = v_snd_446_;
v_isShared_468_ = v_isSharedCheck_473_;
goto v_resetjp_466_;
}
else
{
lean_inc(v_snd_465_);
lean_dec(v_snd_446_);
v___x_467_ = lean_box(0);
v_isShared_468_ = v_isSharedCheck_473_;
goto v_resetjp_466_;
}
v_resetjp_466_:
{
lean_object* v___x_469_; lean_object* v___x_471_; 
v___x_469_ = lean_nat_to_int(v_fst_464_);
if (v_isShared_468_ == 0)
{
lean_ctor_set(v___x_467_, 0, v___x_469_);
v___x_471_ = v___x_467_;
goto v_reusejp_470_;
}
else
{
lean_object* v_reuseFailAlloc_472_; 
v_reuseFailAlloc_472_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_472_, 0, v___x_469_);
lean_ctor_set(v_reuseFailAlloc_472_, 1, v_snd_465_);
v___x_471_ = v_reuseFailAlloc_472_;
goto v_reusejp_470_;
}
v_reusejp_470_:
{
return v___x_471_;
}
}
}
}
else
{
lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; 
v___x_437_ = ((lean_object*)(l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21___closed__0));
v___x_438_ = ((lean_object*)(l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21___closed__1));
v___x_439_ = lean_unsigned_to_nat(166u);
v___x_440_ = lean_unsigned_to_nat(12u);
v___x_441_ = ((lean_object*)(l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21___closed__2));
v___x_442_ = lean_string_append(v___x_441_, v___x_435_);
lean_dec_ref(v___x_435_);
v___x_443_ = l_mkPanicMessageWithDecl(v___x_437_, v___x_438_, v___x_439_, v___x_440_, v___x_442_);
lean_dec_ref(v___x_442_);
v___x_444_ = l_panic___at___00__private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21_spec__0(v___x_443_);
return v___x_444_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21___boxed(lean_object* v_x_475_){
_start:
{
double v_x_boxed_476_; lean_object* v_res_477_; 
v_x_boxed_476_ = lean_unbox_float(v_x_475_);
lean_dec_ref(v_x_475_);
v_res_477_ = l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21(v_x_boxed_476_);
return v_res_477_;
}
}
static lean_object* _init_l_Lean_JsonNumber_fromFloat_x3f___closed__0(void){
_start:
{
lean_object* v___x_478_; lean_object* v___x_479_; 
v___x_478_ = lean_obj_once(&l_Lean_JsonNumber_instInhabited___closed__0, &l_Lean_JsonNumber_instInhabited___closed__0_once, _init_l_Lean_JsonNumber_instInhabited___closed__0);
v___x_479_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_479_, 0, v___x_478_);
return v___x_479_;
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_fromFloat_x3f(double v_x_489_){
_start:
{
uint8_t v___x_490_; 
v___x_490_ = lean_float_isnan(v_x_489_);
if (v___x_490_ == 0)
{
uint8_t v___x_491_; 
v___x_491_ = lean_float_isinf(v_x_489_);
if (v___x_491_ == 0)
{
double v___x_492_; uint8_t v___x_493_; 
v___x_492_ = lean_float_of_bits(0ULL);
v___x_493_ = lean_float_beq(v_x_489_, v___x_492_);
if (v___x_493_ == 0)
{
uint8_t v___x_494_; 
v___x_494_ = lean_float_decLt(v_x_489_, v___x_492_);
if (v___x_494_ == 0)
{
lean_object* v___x_495_; lean_object* v___x_496_; 
v___x_495_ = l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21(v_x_489_);
v___x_496_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_496_, 0, v___x_495_);
return v___x_496_;
}
else
{
double v___x_497_; lean_object* v___x_498_; lean_object* v_mantissa_499_; lean_object* v_exponent_500_; lean_object* v___x_502_; uint8_t v_isShared_503_; uint8_t v_isSharedCheck_509_; 
v___x_497_ = lean_float_negate(v_x_489_);
v___x_498_ = l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21(v___x_497_);
v_mantissa_499_ = lean_ctor_get(v___x_498_, 0);
v_exponent_500_ = lean_ctor_get(v___x_498_, 1);
v_isSharedCheck_509_ = !lean_is_exclusive(v___x_498_);
if (v_isSharedCheck_509_ == 0)
{
v___x_502_ = v___x_498_;
v_isShared_503_ = v_isSharedCheck_509_;
goto v_resetjp_501_;
}
else
{
lean_inc(v_exponent_500_);
lean_inc(v_mantissa_499_);
lean_dec(v___x_498_);
v___x_502_ = lean_box(0);
v_isShared_503_ = v_isSharedCheck_509_;
goto v_resetjp_501_;
}
v_resetjp_501_:
{
lean_object* v___x_504_; lean_object* v___x_506_; 
v___x_504_ = lean_int_neg(v_mantissa_499_);
lean_dec(v_mantissa_499_);
if (v_isShared_503_ == 0)
{
lean_ctor_set(v___x_502_, 0, v___x_504_);
v___x_506_ = v___x_502_;
goto v_reusejp_505_;
}
else
{
lean_object* v_reuseFailAlloc_508_; 
v_reuseFailAlloc_508_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_508_, 0, v___x_504_);
lean_ctor_set(v_reuseFailAlloc_508_, 1, v_exponent_500_);
v___x_506_ = v_reuseFailAlloc_508_;
goto v_reusejp_505_;
}
v_reusejp_505_:
{
lean_object* v___x_507_; 
v___x_507_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_507_, 0, v___x_506_);
return v___x_507_;
}
}
}
}
else
{
lean_object* v___x_510_; 
v___x_510_ = lean_obj_once(&l_Lean_JsonNumber_fromFloat_x3f___closed__0, &l_Lean_JsonNumber_fromFloat_x3f___closed__0_once, _init_l_Lean_JsonNumber_fromFloat_x3f___closed__0);
return v___x_510_;
}
}
else
{
double v___x_511_; uint8_t v___x_512_; 
v___x_511_ = lean_float_of_bits(0ULL);
v___x_512_ = lean_float_decLt(v___x_511_, v_x_489_);
if (v___x_512_ == 0)
{
lean_object* v___x_513_; 
v___x_513_ = ((lean_object*)(l_Lean_JsonNumber_fromFloat_x3f___closed__2));
return v___x_513_;
}
else
{
lean_object* v___x_514_; 
v___x_514_ = ((lean_object*)(l_Lean_JsonNumber_fromFloat_x3f___closed__4));
return v___x_514_;
}
}
}
else
{
lean_object* v___x_515_; 
v___x_515_ = ((lean_object*)(l_Lean_JsonNumber_fromFloat_x3f___closed__6));
return v___x_515_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_JsonNumber_fromFloat_x3f___boxed(lean_object* v_x_516_){
_start:
{
double v_x_boxed_517_; lean_object* v_res_518_; 
v_x_boxed_517_ = lean_unbox_float(v_x_516_);
lean_dec_ref(v_x_516_);
v_res_518_ = l_Lean_JsonNumber_fromFloat_x3f(v_x_boxed_517_);
return v_res_518_;
}
}
LEAN_EXPORT uint8_t l_Lean_strLt(lean_object* v_a_519_, lean_object* v_b_520_){
_start:
{
uint8_t v___x_521_; 
v___x_521_ = lean_string_dec_lt(v_a_519_, v_b_520_);
return v___x_521_;
}
}
LEAN_EXPORT lean_object* l_Lean_strLt___boxed(lean_object* v_a_522_, lean_object* v_b_523_){
_start:
{
uint8_t v_res_524_; lean_object* v_r_525_; 
v_res_524_ = l_Lean_strLt(v_a_522_, v_b_523_);
lean_dec_ref(v_b_523_);
lean_dec_ref(v_a_522_);
v_r_525_ = lean_box(v_res_524_);
return v_r_525_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_ctorIdx___impl(lean_object* v_x_526_){
_start:
{
lean_object* v___x_527_; 
v___x_527_ = lean_obj_tag_nat(v_x_526_);
return v___x_527_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_ctorIdx___impl___boxed(lean_object* v_x_528_){
_start:
{
lean_object* v_res_529_; 
v_res_529_ = l_Lean_Json_ctorIdx___impl(v_x_528_);
lean_dec(v_x_528_);
return v_res_529_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_ctorElim___redArg(lean_object* v_t_530_, lean_object* v_k_531_){
_start:
{
switch(lean_obj_tag(v_t_530_))
{
case 0:
{
return v_k_531_;
}
case 1:
{
uint8_t v_b_532_; lean_object* v___x_533_; lean_object* v___x_534_; 
v_b_532_ = lean_ctor_get_uint8(v_t_530_, 0);
lean_dec_ref_known(v_t_530_, 0);
v___x_533_ = lean_box(v_b_532_);
v___x_534_ = lean_apply_1(v_k_531_, v___x_533_);
return v___x_534_;
}
case 5:
{
lean_object* v_kvPairs_535_; lean_object* v___x_536_; 
v_kvPairs_535_ = lean_ctor_get(v_t_530_, 0);
lean_inc(v_kvPairs_535_);
lean_dec_ref_known(v_t_530_, 1);
v___x_536_ = lean_apply_1(v_k_531_, v_kvPairs_535_);
return v___x_536_;
}
default: 
{
lean_object* v_n_537_; lean_object* v___x_538_; 
v_n_537_ = lean_ctor_get(v_t_530_, 0);
lean_inc_ref(v_n_537_);
lean_dec(v_t_530_);
v___x_538_ = lean_apply_1(v_k_531_, v_n_537_);
return v___x_538_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_ctorElim(lean_object* v_motive__1_539_, lean_object* v_ctorIdx_540_, lean_object* v_t_541_, lean_object* v_h_542_, lean_object* v_k_543_){
_start:
{
lean_object* v___x_544_; 
v___x_544_ = l_Lean_Json_ctorElim___redArg(v_t_541_, v_k_543_);
return v___x_544_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_ctorElim___boxed(lean_object* v_motive__1_545_, lean_object* v_ctorIdx_546_, lean_object* v_t_547_, lean_object* v_h_548_, lean_object* v_k_549_){
_start:
{
lean_object* v_res_550_; 
v_res_550_ = l_Lean_Json_ctorElim(v_motive__1_545_, v_ctorIdx_546_, v_t_547_, v_h_548_, v_k_549_);
lean_dec(v_ctorIdx_546_);
return v_res_550_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_null_elim___redArg(lean_object* v_t_551_, lean_object* v_null_552_){
_start:
{
lean_object* v___x_553_; 
v___x_553_ = l_Lean_Json_ctorElim___redArg(v_t_551_, v_null_552_);
return v___x_553_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_null_elim(lean_object* v_motive__1_554_, lean_object* v_t_555_, lean_object* v_h_556_, lean_object* v_null_557_){
_start:
{
lean_object* v___x_558_; 
v___x_558_ = l_Lean_Json_ctorElim___redArg(v_t_555_, v_null_557_);
return v___x_558_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_bool_elim___redArg(lean_object* v_t_559_, lean_object* v_bool_560_){
_start:
{
lean_object* v___x_561_; 
v___x_561_ = l_Lean_Json_ctorElim___redArg(v_t_559_, v_bool_560_);
return v___x_561_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_bool_elim(lean_object* v_motive__1_562_, lean_object* v_t_563_, lean_object* v_h_564_, lean_object* v_bool_565_){
_start:
{
lean_object* v___x_566_; 
v___x_566_ = l_Lean_Json_ctorElim___redArg(v_t_563_, v_bool_565_);
return v___x_566_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_num_elim___redArg(lean_object* v_t_567_, lean_object* v_num_568_){
_start:
{
lean_object* v___x_569_; 
v___x_569_ = l_Lean_Json_ctorElim___redArg(v_t_567_, v_num_568_);
return v___x_569_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_num_elim(lean_object* v_motive__1_570_, lean_object* v_t_571_, lean_object* v_h_572_, lean_object* v_num_573_){
_start:
{
lean_object* v___x_574_; 
v___x_574_ = l_Lean_Json_ctorElim___redArg(v_t_571_, v_num_573_);
return v___x_574_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_str_elim___redArg(lean_object* v_t_575_, lean_object* v_str_576_){
_start:
{
lean_object* v___x_577_; 
v___x_577_ = l_Lean_Json_ctorElim___redArg(v_t_575_, v_str_576_);
return v___x_577_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_str_elim(lean_object* v_motive__1_578_, lean_object* v_t_579_, lean_object* v_h_580_, lean_object* v_str_581_){
_start:
{
lean_object* v___x_582_; 
v___x_582_ = l_Lean_Json_ctorElim___redArg(v_t_579_, v_str_581_);
return v___x_582_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_arr_elim___redArg(lean_object* v_t_583_, lean_object* v_arr_584_){
_start:
{
lean_object* v___x_585_; 
v___x_585_ = l_Lean_Json_ctorElim___redArg(v_t_583_, v_arr_584_);
return v___x_585_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_arr_elim(lean_object* v_motive__1_586_, lean_object* v_t_587_, lean_object* v_h_588_, lean_object* v_arr_589_){
_start:
{
lean_object* v___x_590_; 
v___x_590_ = l_Lean_Json_ctorElim___redArg(v_t_587_, v_arr_589_);
return v___x_590_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_obj_elim___redArg(lean_object* v_t_591_, lean_object* v_obj_592_){
_start:
{
lean_object* v___x_593_; 
v___x_593_ = l_Lean_Json_ctorElim___redArg(v_t_591_, v_obj_592_);
return v___x_593_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_obj_elim(lean_object* v_motive__1_594_, lean_object* v_t_595_, lean_object* v_h_596_, lean_object* v_obj_597_){
_start:
{
lean_object* v___x_598_; 
v___x_598_ = l_Lean_Json_ctorElim___redArg(v_t_595_, v_obj_597_);
return v___x_598_;
}
}
static lean_object* _init_l_Lean_instInhabitedJson_default(void){
_start:
{
lean_object* v___x_599_; 
v___x_599_ = lean_box(0);
return v___x_599_;
}
}
static lean_object* _init_l_Lean_instInhabitedJson(void){
_start:
{
lean_object* v___x_600_; 
v___x_600_ = lean_box(0);
return v___x_600_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__1_spec__1(lean_object* v_init_601_, lean_object* v_x_602_){
_start:
{
if (!lean_is_scalar(v_x_602_))
{
lean_object* v_l_603_; lean_object* v_r_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; 
v_l_603_ = lean_ctor_get(v_x_602_, 3);
v_r_604_ = lean_ctor_get(v_x_602_, 4);
v___x_605_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__1_spec__1(v_init_601_, v_l_603_);
v___x_606_ = lean_unsigned_to_nat(1u);
v___x_607_ = lean_nat_add(v___x_605_, v___x_606_);
lean_dec(v___x_605_);
v_init_601_ = v___x_607_;
v_x_602_ = v_r_604_;
goto _start;
}
else
{
return v_init_601_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__1_spec__1___boxed(lean_object* v_init_609_, lean_object* v_x_610_){
_start:
{
lean_object* v_res_611_; 
v_res_611_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__1_spec__1(v_init_609_, v_x_610_);
lean_dec(v_x_610_);
return v_res_611_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__2___redArg(lean_object* v_t_612_, lean_object* v_k_613_){
_start:
{
if (!lean_is_scalar(v_t_612_))
{
lean_object* v_k_614_; lean_object* v_v_615_; lean_object* v_l_616_; lean_object* v_r_617_; uint8_t v___x_618_; 
v_k_614_ = lean_ctor_get(v_t_612_, 1);
v_v_615_ = lean_ctor_get(v_t_612_, 2);
v_l_616_ = lean_ctor_get(v_t_612_, 3);
v_r_617_ = lean_ctor_get(v_t_612_, 4);
v___x_618_ = lean_string_compare(v_k_613_, v_k_614_);
switch(v___x_618_)
{
case 0:
{
v_t_612_ = v_l_616_;
goto _start;
}
case 1:
{
lean_object* v___x_620_; 
lean_inc(v_v_615_);
v___x_620_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_620_, 0, v_v_615_);
return v___x_620_;
}
case 2:
{
v_t_612_ = v_r_617_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_622_; 
v___x_622_ = lean_box(0);
return v___x_622_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__2___redArg___boxed(lean_object* v_t_623_, lean_object* v_k_624_){
_start:
{
lean_object* v_res_625_; 
v_res_625_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__2___redArg(v_t_623_, v_k_624_);
lean_dec_ref(v_k_624_);
lean_dec(v_t_623_);
return v_res_625_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3(lean_object* v_szA_637_, lean_object* v_szB_638_, lean_object* v_kvPairs_639_, lean_object* v_init_640_, lean_object* v_x_641_){
_start:
{
if (!lean_is_scalar(v_x_641_))
{
lean_object* v_k_642_; lean_object* v_v_643_; lean_object* v_l_644_; lean_object* v_r_645_; uint8_t v___x_646_; lean_object* v___x_647_; 
v_k_642_ = lean_ctor_get(v_x_641_, 1);
v_v_643_ = lean_ctor_get(v_x_641_, 2);
v_l_644_ = lean_ctor_get(v_x_641_, 3);
v_r_645_ = lean_ctor_get(v_x_641_, 4);
v___x_646_ = lean_nat_dec_eq(v_szA_637_, v_szB_638_);
v___x_647_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3(v_szA_637_, v_szB_638_, v_kvPairs_639_, v_init_640_, v_l_644_);
if (lean_ptr_tag(v___x_647_) == 0)
{
return v___x_647_;
}
else
{
lean_object* v___x_648_; lean_object* v___x_652_; 
lean_dec_ref_known(v___x_647_, 1);
v___x_648_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3___closed__0));
v___x_652_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__2___redArg(v_kvPairs_639_, v_k_642_);
if (!lean_is_scalar(v___x_652_))
{
lean_object* v_val_653_; uint8_t v___x_654_; 
v_val_653_ = lean_ctor_get(v___x_652_, 0);
lean_inc(v_val_653_);
lean_dec_ref_known(v___x_652_, 1);
v___x_654_ = l___private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27(v_v_643_, v_val_653_);
lean_dec(v_val_653_);
if (v___x_654_ == 0)
{
goto v___jp_649_;
}
else
{
v_init_640_ = v___x_648_;
v_x_641_ = v_r_645_;
goto _start;
}
}
else
{
goto v___jp_649_;
}
v___jp_649_:
{
if (v___x_646_ == 0)
{
v_init_640_ = v___x_648_;
v_x_641_ = v_r_645_;
goto _start;
}
else
{
lean_object* v___x_651_; 
v___x_651_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3___closed__3));
return v___x_651_;
}
}
}
}
else
{
lean_object* v___x_656_; 
v___x_656_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_656_, 0, v_init_640_);
return v___x_656_;
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27(lean_object* v_x_657_, lean_object* v_x_658_){
_start:
{
switch(lean_obj_tag(v_x_657_))
{
case 0:
{
if (lean_obj_tag(v_x_658_) == 0)
{
uint8_t v___x_659_; 
v___x_659_ = 1;
return v___x_659_;
}
else
{
uint8_t v___x_660_; 
v___x_660_ = 0;
return v___x_660_;
}
}
case 1:
{
if (lean_obj_tag(v_x_658_) == 1)
{
uint8_t v_b_661_; 
v_b_661_ = lean_ctor_get_uint8(v_x_658_, 0);
if (v_b_661_ == 0)
{
uint8_t v_b_662_; 
v_b_662_ = lean_ctor_get_uint8(v_x_657_, 0);
if (v_b_662_ == 0)
{
uint8_t v___x_663_; 
v___x_663_ = 1;
return v___x_663_;
}
else
{
return v_b_661_;
}
}
else
{
uint8_t v_b_664_; 
v_b_664_ = lean_ctor_get_uint8(v_x_657_, 0);
return v_b_664_;
}
}
else
{
uint8_t v___x_665_; 
v___x_665_ = 0;
return v___x_665_;
}
}
case 2:
{
if (lean_obj_tag(v_x_658_) == 2)
{
lean_object* v_n_666_; lean_object* v_n_667_; uint8_t v___x_668_; 
v_n_666_ = lean_ctor_get(v_x_657_, 0);
v_n_667_ = lean_ctor_get(v_x_658_, 0);
v___x_668_ = l_Lean_instDecidableEqJsonNumber_decEq(v_n_666_, v_n_667_);
return v___x_668_;
}
else
{
uint8_t v___x_669_; 
v___x_669_ = 0;
return v___x_669_;
}
}
case 3:
{
if (lean_obj_tag(v_x_658_) == 3)
{
lean_object* v_s_670_; lean_object* v_s_671_; uint8_t v___x_672_; 
v_s_670_ = lean_ctor_get(v_x_657_, 0);
v_s_671_ = lean_ctor_get(v_x_658_, 0);
v___x_672_ = lean_string_dec_eq(v_s_670_, v_s_671_);
return v___x_672_;
}
else
{
uint8_t v___x_673_; 
v___x_673_ = 0;
return v___x_673_;
}
}
case 4:
{
if (lean_obj_tag(v_x_658_) == 4)
{
lean_object* v_elems_674_; lean_object* v_elems_675_; lean_object* v___x_676_; lean_object* v___x_677_; uint8_t v___x_678_; 
v_elems_674_ = lean_ctor_get(v_x_657_, 0);
v_elems_675_ = lean_ctor_get(v_x_658_, 0);
v___x_676_ = lean_array_get_size(v_elems_674_);
v___x_677_ = lean_array_get_size(v_elems_675_);
v___x_678_ = lean_nat_dec_eq(v___x_676_, v___x_677_);
if (v___x_678_ == 0)
{
return v___x_678_;
}
else
{
uint8_t v___x_679_; 
v___x_679_ = l_Array_isEqvAux___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__0___redArg(v_elems_674_, v_elems_675_, v___x_676_);
return v___x_679_;
}
}
else
{
uint8_t v___x_680_; 
v___x_680_ = 0;
return v___x_680_;
}
}
case 5:
{
if (lean_obj_tag(v_x_658_) == 5)
{
lean_object* v_kvPairs_681_; lean_object* v_kvPairs_682_; lean_object* v___x_683_; lean_object* v_szA_684_; lean_object* v_szB_685_; uint8_t v___x_686_; lean_object* v___y_688_; 
v_kvPairs_681_ = lean_ctor_get(v_x_657_, 0);
v_kvPairs_682_ = lean_ctor_get(v_x_658_, 0);
v___x_683_ = lean_unsigned_to_nat(0u);
v_szA_684_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__1_spec__1(v___x_683_, v_kvPairs_681_);
v_szB_685_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__1_spec__1(v___x_683_, v_kvPairs_682_);
v___x_686_ = lean_nat_dec_eq(v_szA_684_, v_szB_685_);
if (v___x_686_ == 0)
{
lean_dec(v_szB_685_);
lean_dec(v_szA_684_);
return v___x_686_;
}
else
{
lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v_a_694_; 
v___x_692_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3___closed__0));
v___x_693_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3(v_szA_684_, v_szB_685_, v_kvPairs_682_, v___x_692_, v_kvPairs_681_);
lean_dec(v_szB_685_);
lean_dec(v_szA_684_);
v_a_694_ = lean_ctor_get(v___x_693_, 0);
lean_inc(v_a_694_);
lean_dec_ref(v___x_693_);
v___y_688_ = v_a_694_;
goto v___jp_687_;
}
v___jp_687_:
{
lean_object* v_fst_689_; 
v_fst_689_ = lean_ctor_get(v___y_688_, 0);
lean_inc(v_fst_689_);
lean_dec_ref(v___y_688_);
if (!lean_is_scalar(v_fst_689_))
{
lean_object* v_val_690_; uint8_t v___x_691_; 
v_val_690_ = lean_ctor_get(v_fst_689_, 0);
lean_inc(v_val_690_);
lean_dec_ref_known(v_fst_689_, 1);
v___x_691_ = lean_unbox(v_val_690_);
lean_dec(v_val_690_);
return v___x_691_;
}
else
{
return v___x_686_;
}
}
}
else
{
uint8_t v___x_695_; 
v___x_695_ = 0;
return v___x_695_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__0___redArg(lean_object* v_xs_696_, lean_object* v_ys_697_, lean_object* v_x_698_){
_start:
{
lean_object* v_zero_699_; uint8_t v_isZero_700_; 
v_zero_699_ = lean_unsigned_to_nat(0u);
v_isZero_700_ = lean_nat_dec_eq(v_x_698_, v_zero_699_);
if (v_isZero_700_ == 1)
{
lean_dec(v_x_698_);
return v_isZero_700_;
}
else
{
lean_object* v_one_701_; lean_object* v_n_702_; lean_object* v___x_703_; lean_object* v___x_704_; uint8_t v___x_705_; 
v_one_701_ = lean_unsigned_to_nat(1u);
v_n_702_ = lean_nat_sub(v_x_698_, v_one_701_);
lean_dec(v_x_698_);
v___x_703_ = lean_array_fget_borrowed(v_xs_696_, v_n_702_);
v___x_704_ = lean_array_fget_borrowed(v_ys_697_, v_n_702_);
v___x_705_ = l___private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27(v___x_703_, v___x_704_);
if (v___x_705_ == 0)
{
lean_dec(v_n_702_);
return v___x_705_;
}
else
{
v_x_698_ = v_n_702_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__0___redArg___boxed(lean_object* v_xs_707_, lean_object* v_ys_708_, lean_object* v_x_709_){
_start:
{
uint8_t v_res_710_; lean_object* v_r_711_; 
v_res_710_ = l_Array_isEqvAux___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__0___redArg(v_xs_707_, v_ys_708_, v_x_709_);
lean_dec_ref(v_ys_708_);
lean_dec_ref(v_xs_707_);
v_r_711_ = lean_box(v_res_710_);
return v_r_711_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3___boxed(lean_object* v_szA_712_, lean_object* v_szB_713_, lean_object* v_kvPairs_714_, lean_object* v_init_715_, lean_object* v_x_716_){
_start:
{
lean_object* v_res_717_; 
v_res_717_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__3(v_szA_712_, v_szB_713_, v_kvPairs_714_, v_init_715_, v_x_716_);
lean_dec(v_x_716_);
lean_dec(v_kvPairs_714_);
lean_dec(v_szB_713_);
lean_dec(v_szA_712_);
return v_res_717_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27___boxed(lean_object* v_x_718_, lean_object* v_x_719_){
_start:
{
uint8_t v_res_720_; lean_object* v_r_721_; 
v_res_720_ = l___private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27(v_x_718_, v_x_719_);
lean_dec(v_x_719_);
lean_dec(v_x_718_);
v_r_721_ = lean_box(v_res_720_);
return v_r_721_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__0(lean_object* v_xs_722_, lean_object* v_ys_723_, lean_object* v_hsz_724_, lean_object* v_x_725_, lean_object* v_x_726_){
_start:
{
uint8_t v___x_727_; 
v___x_727_ = l_Array_isEqvAux___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__0___redArg(v_xs_722_, v_ys_723_, v_x_725_);
return v___x_727_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__0___boxed(lean_object* v_xs_728_, lean_object* v_ys_729_, lean_object* v_hsz_730_, lean_object* v_x_731_, lean_object* v_x_732_){
_start:
{
uint8_t v_res_733_; lean_object* v_r_734_; 
v_res_733_ = l_Array_isEqvAux___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__0(v_xs_728_, v_ys_729_, v_hsz_730_, v_x_731_, v_x_732_);
lean_dec_ref(v_ys_729_);
lean_dec_ref(v_xs_728_);
v_r_734_ = lean_box(v_res_733_);
return v_r_734_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__1(lean_object* v_init_735_, lean_object* v_t_736_){
_start:
{
lean_object* v___x_737_; 
v___x_737_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__1_spec__1(v_init_735_, v_t_736_);
return v___x_737_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__1___boxed(lean_object* v_init_738_, lean_object* v_t_739_){
_start:
{
lean_object* v_res_740_; 
v_res_740_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__1(v_init_738_, v_t_739_);
lean_dec(v_t_739_);
return v_res_740_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__2(lean_object* v_00_u03b4_741_, lean_object* v_t_742_, lean_object* v_k_743_){
_start:
{
lean_object* v___x_744_; 
v___x_744_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__2___redArg(v_t_742_, v_k_743_);
return v___x_744_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__2___boxed(lean_object* v_00_u03b4_745_, lean_object* v_t_746_, lean_object* v_k_747_){
_start:
{
lean_object* v_res_748_; 
v_res_748_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__2(v_00_u03b4_745_, v_t_746_, v_k_747_);
lean_dec_ref(v_k_747_);
lean_dec(v_t_746_);
return v_res_748_;
}
}
LEAN_EXPORT uint8_t l_Lean_Json_instBEq___private__1(lean_object* v_a_749_, lean_object* v_a_750_){
_start:
{
uint8_t v___x_751_; 
v___x_751_ = l___private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27(v_a_749_, v_a_750_);
return v___x_751_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instBEq___private__1___boxed(lean_object* v_a_752_, lean_object* v_a_753_){
_start:
{
uint8_t v_res_754_; lean_object* v_r_755_; 
v_res_754_ = l_Lean_Json_instBEq___private__1(v_a_752_, v_a_753_);
lean_dec(v_a_753_);
lean_dec(v_a_752_);
v_r_755_ = lean_box(v_res_754_);
return v_r_755_;
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__0(lean_object* v_as_758_, size_t v_i_759_, size_t v_stop_760_, uint64_t v_b_761_){
_start:
{
uint8_t v___x_762_; 
v___x_762_ = lean_usize_dec_eq(v_i_759_, v_stop_760_);
if (v___x_762_ == 0)
{
lean_object* v___x_763_; uint64_t v___x_764_; uint64_t v___x_765_; size_t v___x_766_; size_t v___x_767_; 
v___x_763_ = lean_array_uget_borrowed(v_as_758_, v_i_759_);
v___x_764_ = l___private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27(v___x_763_);
v___x_765_ = lean_uint64_mix_hash(v_b_761_, v___x_764_);
v___x_766_ = ((size_t)1ULL);
v___x_767_ = lean_usize_add(v_i_759_, v___x_766_);
v_i_759_ = v___x_767_;
v_b_761_ = v___x_765_;
goto _start;
}
else
{
return v_b_761_;
}
}
}
LEAN_EXPORT uint64_t l___private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27(lean_object* v_x_769_){
_start:
{
switch(lean_obj_tag(v_x_769_))
{
case 0:
{
uint64_t v___x_770_; 
v___x_770_ = 11ULL;
return v___x_770_;
}
case 1:
{
uint8_t v_b_771_; 
v_b_771_ = lean_ctor_get_uint8(v_x_769_, 0);
if (v_b_771_ == 0)
{
uint64_t v___x_772_; 
v___x_772_ = 889925284873970544ULL;
return v___x_772_;
}
else
{
uint64_t v___x_773_; 
v___x_773_ = 7849220421742680397ULL;
return v___x_773_;
}
}
case 2:
{
lean_object* v_n_774_; uint64_t v___x_775_; uint64_t v___x_776_; uint64_t v___x_777_; 
v_n_774_ = lean_ctor_get(v_x_769_, 0);
v___x_775_ = 17ULL;
v___x_776_ = l_Lean_instHashableJsonNumber_hash(v_n_774_);
v___x_777_ = lean_uint64_mix_hash(v___x_775_, v___x_776_);
return v___x_777_;
}
case 3:
{
lean_object* v_s_778_; uint64_t v___x_779_; uint64_t v___x_780_; uint64_t v___x_781_; 
v_s_778_ = lean_ctor_get(v_x_769_, 0);
v___x_779_ = 19ULL;
v___x_780_ = lean_string_hash(v_s_778_);
v___x_781_ = lean_uint64_mix_hash(v___x_779_, v___x_780_);
return v___x_781_;
}
case 4:
{
lean_object* v_elems_782_; lean_object* v___x_783_; lean_object* v___x_784_; uint8_t v___x_785_; 
v_elems_782_ = lean_ctor_get(v_x_769_, 0);
v___x_783_ = lean_unsigned_to_nat(0u);
v___x_784_ = lean_array_get_size(v_elems_782_);
v___x_785_ = lean_nat_dec_lt(v___x_783_, v___x_784_);
if (v___x_785_ == 0)
{
uint64_t v___x_786_; 
v___x_786_ = 179905158410471120ULL;
return v___x_786_;
}
else
{
uint64_t v___x_787_; uint64_t v___x_788_; size_t v___x_789_; size_t v___x_790_; uint64_t v___x_791_; uint64_t v___x_792_; 
v___x_787_ = 23ULL;
v___x_788_ = 7ULL;
v___x_789_ = ((size_t)0ULL);
v___x_790_ = lean_usize_of_nat(v___x_784_);
v___x_791_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__0(v_elems_782_, v___x_789_, v___x_790_, v___x_788_);
v___x_792_ = lean_uint64_mix_hash(v___x_787_, v___x_791_);
return v___x_792_;
}
}
case 5:
{
lean_object* v_kvPairs_793_; uint64_t v___x_794_; uint64_t v___x_795_; uint64_t v___x_796_; uint64_t v___x_797_; 
v_kvPairs_793_ = lean_ctor_get(v_x_769_, 0);
v___x_794_ = 29ULL;
v___x_795_ = 7ULL;
v___x_796_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__1_spec__1(v___x_795_, v_kvPairs_793_);
v___x_797_ = lean_uint64_mix_hash(v___x_794_, v___x_796_);
return v___x_797_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT uint64_t l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__1_spec__1(uint64_t v_init_798_, lean_object* v_x_799_){
_start:
{
if (!lean_is_scalar(v_x_799_))
{
lean_object* v_k_800_; lean_object* v_v_801_; lean_object* v_l_802_; lean_object* v_r_803_; uint64_t v___x_804_; uint64_t v___x_805_; uint64_t v___x_806_; uint64_t v___x_807_; uint64_t v___x_808_; 
v_k_800_ = lean_ctor_get(v_x_799_, 1);
v_v_801_ = lean_ctor_get(v_x_799_, 2);
v_l_802_ = lean_ctor_get(v_x_799_, 3);
v_r_803_ = lean_ctor_get(v_x_799_, 4);
v___x_804_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__1_spec__1(v_init_798_, v_l_802_);
v___x_805_ = lean_string_hash(v_k_800_);
v___x_806_ = l___private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27(v_v_801_);
v___x_807_ = lean_uint64_mix_hash(v___x_805_, v___x_806_);
v___x_808_ = lean_uint64_mix_hash(v___x_804_, v___x_807_);
v_init_798_ = v___x_808_;
v_x_799_ = v_r_803_;
goto _start;
}
else
{
return v_init_798_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__1_spec__1___boxed(lean_object* v_init_810_, lean_object* v_x_811_){
_start:
{
uint64_t v_init_boxed_812_; uint64_t v_res_813_; lean_object* v_r_814_; 
v_init_boxed_812_ = lean_unbox_uint64(v_init_810_);
lean_dec_ref(v_init_810_);
v_res_813_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__1_spec__1(v_init_boxed_812_, v_x_811_);
lean_dec(v_x_811_);
v_r_814_ = lean_box_uint64(v_res_813_);
return v_r_814_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__0___boxed(lean_object* v_as_815_, lean_object* v_i_816_, lean_object* v_stop_817_, lean_object* v_b_818_){
_start:
{
size_t v_i_boxed_819_; size_t v_stop_boxed_820_; uint64_t v_b_boxed_821_; uint64_t v_res_822_; lean_object* v_r_823_; 
v_i_boxed_819_ = lean_unbox_usize(v_i_816_);
lean_dec(v_i_816_);
v_stop_boxed_820_ = lean_unbox_usize(v_stop_817_);
lean_dec(v_stop_817_);
v_b_boxed_821_ = lean_unbox_uint64(v_b_818_);
lean_dec_ref(v_b_818_);
v_res_822_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__0(v_as_815_, v_i_boxed_819_, v_stop_boxed_820_, v_b_boxed_821_);
lean_dec_ref(v_as_815_);
v_r_823_ = lean_box_uint64(v_res_822_);
return v_r_823_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27___boxed(lean_object* v_x_824_){
_start:
{
uint64_t v_res_825_; lean_object* v_r_826_; 
v_res_825_ = l___private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27(v_x_824_);
lean_dec(v_x_824_);
v_r_826_ = lean_box_uint64(v_res_825_);
return v_r_826_;
}
}
LEAN_EXPORT uint64_t l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__1(uint64_t v_init_827_, lean_object* v_t_828_){
_start:
{
uint64_t v___x_829_; 
v___x_829_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__1_spec__1(v_init_827_, v_t_828_);
return v___x_829_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__1___boxed(lean_object* v_init_830_, lean_object* v_t_831_){
_start:
{
uint64_t v_init_boxed_832_; uint64_t v_res_833_; lean_object* v_r_834_; 
v_init_boxed_832_ = lean_unbox_uint64(v_init_830_);
lean_dec_ref(v_init_830_);
v_res_833_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27_spec__1(v_init_boxed_832_, v_t_831_);
lean_dec(v_t_831_);
v_r_834_ = lean_box_uint64(v_res_833_);
return v_r_834_;
}
}
LEAN_EXPORT uint64_t l_Lean_Json_instHashable___private__1(lean_object* v_a_835_){
_start:
{
uint64_t v___x_836_; 
v___x_836_ = l___private_Lean_Data_Json_Basic_0__Lean_Json_hash_x27(v_a_835_);
return v___x_836_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instHashable___private__1___boxed(lean_object* v_a_837_){
_start:
{
uint64_t v_res_838_; lean_object* v_r_839_; 
v_res_838_ = l_Lean_Json_instHashable___private__1(v_a_837_);
lean_dec(v_a_837_);
v_r_839_ = lean_box_uint64(v_res_838_);
return v_r_839_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_mkObj_spec__0___redArg(lean_object* v_k_842_, lean_object* v_v_843_, lean_object* v_t_844_){
_start:
{
if (!lean_is_scalar(v_t_844_))
{
lean_object* v_size_845_; lean_object* v_k_846_; lean_object* v_v_847_; lean_object* v_l_848_; lean_object* v_r_849_; lean_object* v___x_851_; uint8_t v_isShared_852_; uint8_t v_isSharedCheck_1111_; 
v_size_845_ = lean_ctor_get(v_t_844_, 0);
v_k_846_ = lean_ctor_get(v_t_844_, 1);
v_v_847_ = lean_ctor_get(v_t_844_, 2);
v_l_848_ = lean_ctor_get(v_t_844_, 3);
v_r_849_ = lean_ctor_get(v_t_844_, 4);
v_isSharedCheck_1111_ = !lean_is_exclusive(v_t_844_);
if (v_isSharedCheck_1111_ == 0)
{
v___x_851_ = v_t_844_;
v_isShared_852_ = v_isSharedCheck_1111_;
goto v_resetjp_850_;
}
else
{
lean_inc(v_r_849_);
lean_inc(v_l_848_);
lean_inc(v_v_847_);
lean_inc(v_k_846_);
lean_inc(v_size_845_);
lean_dec(v_t_844_);
v___x_851_ = lean_box(0);
v_isShared_852_ = v_isSharedCheck_1111_;
goto v_resetjp_850_;
}
v_resetjp_850_:
{
uint8_t v___x_853_; 
v___x_853_ = lean_string_compare(v_k_842_, v_k_846_);
switch(v___x_853_)
{
case 0:
{
lean_object* v_impl_854_; lean_object* v___x_855_; 
lean_dec(v_size_845_);
v_impl_854_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_mkObj_spec__0___redArg(v_k_842_, v_v_843_, v_l_848_);
v___x_855_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_849_))
{
lean_object* v_size_856_; lean_object* v_size_857_; lean_object* v_k_858_; lean_object* v_v_859_; lean_object* v_l_860_; lean_object* v_r_861_; lean_object* v___x_862_; lean_object* v___x_863_; uint8_t v___x_864_; 
v_size_856_ = lean_ctor_get(v_r_849_, 0);
v_size_857_ = lean_ctor_get(v_impl_854_, 0);
v_k_858_ = lean_ctor_get(v_impl_854_, 1);
v_v_859_ = lean_ctor_get(v_impl_854_, 2);
v_l_860_ = lean_ctor_get(v_impl_854_, 3);
v_r_861_ = lean_ctor_get(v_impl_854_, 4);
lean_inc(v_r_861_);
v___x_862_ = lean_unsigned_to_nat(3u);
v___x_863_ = lean_nat_mul(v___x_862_, v_size_856_);
v___x_864_ = lean_nat_dec_lt(v___x_863_, v_size_857_);
lean_dec(v___x_863_);
if (v___x_864_ == 0)
{
lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_868_; 
lean_dec(v_r_861_);
v___x_865_ = lean_nat_add(v___x_855_, v_size_857_);
v___x_866_ = lean_nat_add(v___x_865_, v_size_856_);
lean_dec(v___x_865_);
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 3, v_impl_854_);
lean_ctor_set(v___x_851_, 0, v___x_866_);
v___x_868_ = v___x_851_;
goto v_reusejp_867_;
}
else
{
lean_object* v_reuseFailAlloc_869_; 
v_reuseFailAlloc_869_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_869_, 0, v___x_866_);
lean_ctor_set(v_reuseFailAlloc_869_, 1, v_k_846_);
lean_ctor_set(v_reuseFailAlloc_869_, 2, v_v_847_);
lean_ctor_set(v_reuseFailAlloc_869_, 3, v_impl_854_);
lean_ctor_set(v_reuseFailAlloc_869_, 4, v_r_849_);
v___x_868_ = v_reuseFailAlloc_869_;
goto v_reusejp_867_;
}
v_reusejp_867_:
{
return v___x_868_;
}
}
else
{
lean_object* v___x_871_; uint8_t v_isShared_872_; uint8_t v_isSharedCheck_926_; 
lean_inc(v_l_860_);
lean_inc(v_v_859_);
lean_inc(v_k_858_);
lean_inc(v_size_857_);
v_isSharedCheck_926_ = !lean_is_exclusive(v_impl_854_);
if (v_isSharedCheck_926_ == 0)
{
lean_object* v_unused_927_; lean_object* v_unused_928_; lean_object* v_unused_929_; lean_object* v_unused_930_; lean_object* v_unused_931_; 
v_unused_927_ = lean_ctor_get(v_impl_854_, 4);
lean_dec(v_unused_927_);
v_unused_928_ = lean_ctor_get(v_impl_854_, 3);
lean_dec(v_unused_928_);
v_unused_929_ = lean_ctor_get(v_impl_854_, 2);
lean_dec(v_unused_929_);
v_unused_930_ = lean_ctor_get(v_impl_854_, 1);
lean_dec(v_unused_930_);
v_unused_931_ = lean_ctor_get(v_impl_854_, 0);
lean_dec(v_unused_931_);
v___x_871_ = v_impl_854_;
v_isShared_872_ = v_isSharedCheck_926_;
goto v_resetjp_870_;
}
else
{
lean_dec(v_impl_854_);
v___x_871_ = lean_box(0);
v_isShared_872_ = v_isSharedCheck_926_;
goto v_resetjp_870_;
}
v_resetjp_870_:
{
lean_object* v_size_873_; lean_object* v_size_874_; lean_object* v_k_875_; lean_object* v_v_876_; lean_object* v_l_877_; lean_object* v_r_878_; lean_object* v___x_879_; lean_object* v___x_880_; uint8_t v___x_881_; 
v_size_873_ = lean_ctor_get(v_l_860_, 0);
v_size_874_ = lean_ctor_get(v_r_861_, 0);
v_k_875_ = lean_ctor_get(v_r_861_, 1);
v_v_876_ = lean_ctor_get(v_r_861_, 2);
v_l_877_ = lean_ctor_get(v_r_861_, 3);
v_r_878_ = lean_ctor_get(v_r_861_, 4);
v___x_879_ = lean_unsigned_to_nat(2u);
v___x_880_ = lean_nat_mul(v___x_879_, v_size_873_);
v___x_881_ = lean_nat_dec_lt(v_size_874_, v___x_880_);
lean_dec(v___x_880_);
if (v___x_881_ == 0)
{
lean_object* v___x_883_; uint8_t v_isShared_884_; uint8_t v_isSharedCheck_910_; 
lean_inc(v_r_878_);
lean_inc(v_l_877_);
lean_inc(v_v_876_);
lean_inc(v_k_875_);
v_isSharedCheck_910_ = !lean_is_exclusive(v_r_861_);
if (v_isSharedCheck_910_ == 0)
{
lean_object* v_unused_911_; lean_object* v_unused_912_; lean_object* v_unused_913_; lean_object* v_unused_914_; lean_object* v_unused_915_; 
v_unused_911_ = lean_ctor_get(v_r_861_, 4);
lean_dec(v_unused_911_);
v_unused_912_ = lean_ctor_get(v_r_861_, 3);
lean_dec(v_unused_912_);
v_unused_913_ = lean_ctor_get(v_r_861_, 2);
lean_dec(v_unused_913_);
v_unused_914_ = lean_ctor_get(v_r_861_, 1);
lean_dec(v_unused_914_);
v_unused_915_ = lean_ctor_get(v_r_861_, 0);
lean_dec(v_unused_915_);
v___x_883_ = v_r_861_;
v_isShared_884_ = v_isSharedCheck_910_;
goto v_resetjp_882_;
}
else
{
lean_dec(v_r_861_);
v___x_883_ = lean_box(0);
v_isShared_884_ = v_isSharedCheck_910_;
goto v_resetjp_882_;
}
v_resetjp_882_:
{
lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___y_888_; lean_object* v___y_889_; lean_object* v___y_890_; lean_object* v___x_898_; lean_object* v___y_900_; 
v___x_885_ = lean_nat_add(v___x_855_, v_size_857_);
lean_dec(v_size_857_);
v___x_886_ = lean_nat_add(v___x_885_, v_size_856_);
lean_dec(v___x_885_);
v___x_898_ = lean_nat_add(v___x_855_, v_size_873_);
if (!lean_is_scalar(v_l_877_))
{
lean_object* v_size_908_; 
v_size_908_ = lean_ctor_get(v_l_877_, 0);
lean_inc(v_size_908_);
v___y_900_ = v_size_908_;
goto v___jp_899_;
}
else
{
lean_object* v___x_909_; 
v___x_909_ = lean_unsigned_to_nat(0u);
v___y_900_ = v___x_909_;
goto v___jp_899_;
}
v___jp_887_:
{
lean_object* v___x_891_; lean_object* v___x_893_; 
v___x_891_ = lean_nat_add(v___y_889_, v___y_890_);
lean_dec(v___y_890_);
lean_dec(v___y_889_);
if (v_isShared_884_ == 0)
{
lean_ctor_set(v___x_883_, 4, v_r_849_);
lean_ctor_set(v___x_883_, 3, v_r_878_);
lean_ctor_set(v___x_883_, 2, v_v_847_);
lean_ctor_set(v___x_883_, 1, v_k_846_);
lean_ctor_set(v___x_883_, 0, v___x_891_);
v___x_893_ = v___x_883_;
goto v_reusejp_892_;
}
else
{
lean_object* v_reuseFailAlloc_897_; 
v_reuseFailAlloc_897_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_897_, 0, v___x_891_);
lean_ctor_set(v_reuseFailAlloc_897_, 1, v_k_846_);
lean_ctor_set(v_reuseFailAlloc_897_, 2, v_v_847_);
lean_ctor_set(v_reuseFailAlloc_897_, 3, v_r_878_);
lean_ctor_set(v_reuseFailAlloc_897_, 4, v_r_849_);
v___x_893_ = v_reuseFailAlloc_897_;
goto v_reusejp_892_;
}
v_reusejp_892_:
{
lean_object* v___x_895_; 
if (v_isShared_872_ == 0)
{
lean_ctor_set(v___x_871_, 4, v___x_893_);
lean_ctor_set(v___x_871_, 3, v___y_888_);
lean_ctor_set(v___x_871_, 2, v_v_876_);
lean_ctor_set(v___x_871_, 1, v_k_875_);
lean_ctor_set(v___x_871_, 0, v___x_886_);
v___x_895_ = v___x_871_;
goto v_reusejp_894_;
}
else
{
lean_object* v_reuseFailAlloc_896_; 
v_reuseFailAlloc_896_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_896_, 0, v___x_886_);
lean_ctor_set(v_reuseFailAlloc_896_, 1, v_k_875_);
lean_ctor_set(v_reuseFailAlloc_896_, 2, v_v_876_);
lean_ctor_set(v_reuseFailAlloc_896_, 3, v___y_888_);
lean_ctor_set(v_reuseFailAlloc_896_, 4, v___x_893_);
v___x_895_ = v_reuseFailAlloc_896_;
goto v_reusejp_894_;
}
v_reusejp_894_:
{
return v___x_895_;
}
}
}
v___jp_899_:
{
lean_object* v___x_901_; lean_object* v___x_903_; 
v___x_901_ = lean_nat_add(v___x_898_, v___y_900_);
lean_dec(v___y_900_);
lean_dec(v___x_898_);
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 4, v_l_877_);
lean_ctor_set(v___x_851_, 3, v_l_860_);
lean_ctor_set(v___x_851_, 2, v_v_859_);
lean_ctor_set(v___x_851_, 1, v_k_858_);
lean_ctor_set(v___x_851_, 0, v___x_901_);
v___x_903_ = v___x_851_;
goto v_reusejp_902_;
}
else
{
lean_object* v_reuseFailAlloc_907_; 
v_reuseFailAlloc_907_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_907_, 0, v___x_901_);
lean_ctor_set(v_reuseFailAlloc_907_, 1, v_k_858_);
lean_ctor_set(v_reuseFailAlloc_907_, 2, v_v_859_);
lean_ctor_set(v_reuseFailAlloc_907_, 3, v_l_860_);
lean_ctor_set(v_reuseFailAlloc_907_, 4, v_l_877_);
v___x_903_ = v_reuseFailAlloc_907_;
goto v_reusejp_902_;
}
v_reusejp_902_:
{
lean_object* v___x_904_; 
v___x_904_ = lean_nat_add(v___x_855_, v_size_856_);
if (!lean_is_scalar(v_r_878_))
{
lean_object* v_size_905_; 
v_size_905_ = lean_ctor_get(v_r_878_, 0);
lean_inc(v_size_905_);
v___y_888_ = v___x_903_;
v___y_889_ = v___x_904_;
v___y_890_ = v_size_905_;
goto v___jp_887_;
}
else
{
lean_object* v___x_906_; 
v___x_906_ = lean_unsigned_to_nat(0u);
v___y_888_ = v___x_903_;
v___y_889_ = v___x_904_;
v___y_890_ = v___x_906_;
goto v___jp_887_;
}
}
}
}
}
else
{
lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_921_; 
v___x_916_ = lean_nat_add(v___x_855_, v_size_857_);
lean_dec(v_size_857_);
v___x_917_ = lean_nat_add(v___x_916_, v_size_856_);
lean_dec(v___x_916_);
v___x_918_ = lean_nat_add(v___x_855_, v_size_856_);
v___x_919_ = lean_nat_add(v___x_918_, v_size_874_);
lean_dec(v___x_918_);
if (v_isShared_872_ == 0)
{
lean_ctor_set(v___x_871_, 4, v_r_849_);
lean_ctor_set(v___x_871_, 3, v_r_861_);
lean_ctor_set(v___x_871_, 2, v_v_847_);
lean_ctor_set(v___x_871_, 1, v_k_846_);
lean_ctor_set(v___x_871_, 0, v___x_919_);
v___x_921_ = v___x_871_;
goto v_reusejp_920_;
}
else
{
lean_object* v_reuseFailAlloc_925_; 
v_reuseFailAlloc_925_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_925_, 0, v___x_919_);
lean_ctor_set(v_reuseFailAlloc_925_, 1, v_k_846_);
lean_ctor_set(v_reuseFailAlloc_925_, 2, v_v_847_);
lean_ctor_set(v_reuseFailAlloc_925_, 3, v_r_861_);
lean_ctor_set(v_reuseFailAlloc_925_, 4, v_r_849_);
v___x_921_ = v_reuseFailAlloc_925_;
goto v_reusejp_920_;
}
v_reusejp_920_:
{
lean_object* v___x_923_; 
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 4, v___x_921_);
lean_ctor_set(v___x_851_, 3, v_l_860_);
lean_ctor_set(v___x_851_, 2, v_v_859_);
lean_ctor_set(v___x_851_, 1, v_k_858_);
lean_ctor_set(v___x_851_, 0, v___x_917_);
v___x_923_ = v___x_851_;
goto v_reusejp_922_;
}
else
{
lean_object* v_reuseFailAlloc_924_; 
v_reuseFailAlloc_924_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_924_, 0, v___x_917_);
lean_ctor_set(v_reuseFailAlloc_924_, 1, v_k_858_);
lean_ctor_set(v_reuseFailAlloc_924_, 2, v_v_859_);
lean_ctor_set(v_reuseFailAlloc_924_, 3, v_l_860_);
lean_ctor_set(v_reuseFailAlloc_924_, 4, v___x_921_);
v___x_923_ = v_reuseFailAlloc_924_;
goto v_reusejp_922_;
}
v_reusejp_922_:
{
return v___x_923_;
}
}
}
}
}
}
else
{
lean_object* v_l_932_; 
v_l_932_ = lean_ctor_get(v_impl_854_, 3);
if (!lean_is_scalar(v_l_932_))
{
lean_object* v_r_933_; lean_object* v_k_934_; lean_object* v_v_935_; lean_object* v___x_937_; uint8_t v_isShared_938_; uint8_t v_isSharedCheck_946_; 
lean_inc_ref(v_l_932_);
v_r_933_ = lean_ctor_get(v_impl_854_, 4);
v_k_934_ = lean_ctor_get(v_impl_854_, 1);
v_v_935_ = lean_ctor_get(v_impl_854_, 2);
v_isSharedCheck_946_ = !lean_is_exclusive(v_impl_854_);
if (v_isSharedCheck_946_ == 0)
{
lean_object* v_unused_947_; lean_object* v_unused_948_; 
v_unused_947_ = lean_ctor_get(v_impl_854_, 3);
lean_dec(v_unused_947_);
v_unused_948_ = lean_ctor_get(v_impl_854_, 0);
lean_dec(v_unused_948_);
v___x_937_ = v_impl_854_;
v_isShared_938_ = v_isSharedCheck_946_;
goto v_resetjp_936_;
}
else
{
lean_inc(v_r_933_);
lean_inc(v_v_935_);
lean_inc(v_k_934_);
lean_dec(v_impl_854_);
v___x_937_ = lean_box(0);
v_isShared_938_ = v_isSharedCheck_946_;
goto v_resetjp_936_;
}
v_resetjp_936_:
{
lean_object* v___x_939_; lean_object* v___x_941_; 
v___x_939_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_933_);
if (v_isShared_938_ == 0)
{
lean_ctor_set(v___x_937_, 3, v_r_933_);
lean_ctor_set(v___x_937_, 2, v_v_847_);
lean_ctor_set(v___x_937_, 1, v_k_846_);
lean_ctor_set(v___x_937_, 0, v___x_855_);
v___x_941_ = v___x_937_;
goto v_reusejp_940_;
}
else
{
lean_object* v_reuseFailAlloc_945_; 
v_reuseFailAlloc_945_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_945_, 0, v___x_855_);
lean_ctor_set(v_reuseFailAlloc_945_, 1, v_k_846_);
lean_ctor_set(v_reuseFailAlloc_945_, 2, v_v_847_);
lean_ctor_set(v_reuseFailAlloc_945_, 3, v_r_933_);
lean_ctor_set(v_reuseFailAlloc_945_, 4, v_r_933_);
v___x_941_ = v_reuseFailAlloc_945_;
goto v_reusejp_940_;
}
v_reusejp_940_:
{
lean_object* v___x_943_; 
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 4, v___x_941_);
lean_ctor_set(v___x_851_, 3, v_l_932_);
lean_ctor_set(v___x_851_, 2, v_v_935_);
lean_ctor_set(v___x_851_, 1, v_k_934_);
lean_ctor_set(v___x_851_, 0, v___x_939_);
v___x_943_ = v___x_851_;
goto v_reusejp_942_;
}
else
{
lean_object* v_reuseFailAlloc_944_; 
v_reuseFailAlloc_944_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_944_, 0, v___x_939_);
lean_ctor_set(v_reuseFailAlloc_944_, 1, v_k_934_);
lean_ctor_set(v_reuseFailAlloc_944_, 2, v_v_935_);
lean_ctor_set(v_reuseFailAlloc_944_, 3, v_l_932_);
lean_ctor_set(v_reuseFailAlloc_944_, 4, v___x_941_);
v___x_943_ = v_reuseFailAlloc_944_;
goto v_reusejp_942_;
}
v_reusejp_942_:
{
return v___x_943_;
}
}
}
}
else
{
lean_object* v_r_949_; 
v_r_949_ = lean_ctor_get(v_impl_854_, 4);
lean_inc(v_r_949_);
if (!lean_is_scalar(v_r_949_))
{
lean_object* v_k_950_; lean_object* v_v_951_; lean_object* v___x_953_; uint8_t v_isShared_954_; uint8_t v_isSharedCheck_974_; 
lean_inc(v_l_932_);
v_k_950_ = lean_ctor_get(v_impl_854_, 1);
v_v_951_ = lean_ctor_get(v_impl_854_, 2);
v_isSharedCheck_974_ = !lean_is_exclusive(v_impl_854_);
if (v_isSharedCheck_974_ == 0)
{
lean_object* v_unused_975_; lean_object* v_unused_976_; lean_object* v_unused_977_; 
v_unused_975_ = lean_ctor_get(v_impl_854_, 4);
lean_dec(v_unused_975_);
v_unused_976_ = lean_ctor_get(v_impl_854_, 3);
lean_dec(v_unused_976_);
v_unused_977_ = lean_ctor_get(v_impl_854_, 0);
lean_dec(v_unused_977_);
v___x_953_ = v_impl_854_;
v_isShared_954_ = v_isSharedCheck_974_;
goto v_resetjp_952_;
}
else
{
lean_inc(v_v_951_);
lean_inc(v_k_950_);
lean_dec(v_impl_854_);
v___x_953_ = lean_box(0);
v_isShared_954_ = v_isSharedCheck_974_;
goto v_resetjp_952_;
}
v_resetjp_952_:
{
lean_object* v_k_955_; lean_object* v_v_956_; lean_object* v___x_958_; uint8_t v_isShared_959_; uint8_t v_isSharedCheck_970_; 
v_k_955_ = lean_ctor_get(v_r_949_, 1);
v_v_956_ = lean_ctor_get(v_r_949_, 2);
v_isSharedCheck_970_ = !lean_is_exclusive(v_r_949_);
if (v_isSharedCheck_970_ == 0)
{
lean_object* v_unused_971_; lean_object* v_unused_972_; lean_object* v_unused_973_; 
v_unused_971_ = lean_ctor_get(v_r_949_, 4);
lean_dec(v_unused_971_);
v_unused_972_ = lean_ctor_get(v_r_949_, 3);
lean_dec(v_unused_972_);
v_unused_973_ = lean_ctor_get(v_r_949_, 0);
lean_dec(v_unused_973_);
v___x_958_ = v_r_949_;
v_isShared_959_ = v_isSharedCheck_970_;
goto v_resetjp_957_;
}
else
{
lean_inc(v_v_956_);
lean_inc(v_k_955_);
lean_dec(v_r_949_);
v___x_958_ = lean_box(0);
v_isShared_959_ = v_isSharedCheck_970_;
goto v_resetjp_957_;
}
v_resetjp_957_:
{
lean_object* v___x_960_; lean_object* v___x_962_; 
v___x_960_ = lean_unsigned_to_nat(3u);
if (v_isShared_959_ == 0)
{
lean_ctor_set(v___x_958_, 4, v_l_932_);
lean_ctor_set(v___x_958_, 3, v_l_932_);
lean_ctor_set(v___x_958_, 2, v_v_951_);
lean_ctor_set(v___x_958_, 1, v_k_950_);
lean_ctor_set(v___x_958_, 0, v___x_855_);
v___x_962_ = v___x_958_;
goto v_reusejp_961_;
}
else
{
lean_object* v_reuseFailAlloc_969_; 
v_reuseFailAlloc_969_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_969_, 0, v___x_855_);
lean_ctor_set(v_reuseFailAlloc_969_, 1, v_k_950_);
lean_ctor_set(v_reuseFailAlloc_969_, 2, v_v_951_);
lean_ctor_set(v_reuseFailAlloc_969_, 3, v_l_932_);
lean_ctor_set(v_reuseFailAlloc_969_, 4, v_l_932_);
v___x_962_ = v_reuseFailAlloc_969_;
goto v_reusejp_961_;
}
v_reusejp_961_:
{
lean_object* v___x_964_; 
if (v_isShared_954_ == 0)
{
lean_ctor_set(v___x_953_, 4, v_l_932_);
lean_ctor_set(v___x_953_, 2, v_v_847_);
lean_ctor_set(v___x_953_, 1, v_k_846_);
lean_ctor_set(v___x_953_, 0, v___x_855_);
v___x_964_ = v___x_953_;
goto v_reusejp_963_;
}
else
{
lean_object* v_reuseFailAlloc_968_; 
v_reuseFailAlloc_968_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_968_, 0, v___x_855_);
lean_ctor_set(v_reuseFailAlloc_968_, 1, v_k_846_);
lean_ctor_set(v_reuseFailAlloc_968_, 2, v_v_847_);
lean_ctor_set(v_reuseFailAlloc_968_, 3, v_l_932_);
lean_ctor_set(v_reuseFailAlloc_968_, 4, v_l_932_);
v___x_964_ = v_reuseFailAlloc_968_;
goto v_reusejp_963_;
}
v_reusejp_963_:
{
lean_object* v___x_966_; 
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 4, v___x_964_);
lean_ctor_set(v___x_851_, 3, v___x_962_);
lean_ctor_set(v___x_851_, 2, v_v_956_);
lean_ctor_set(v___x_851_, 1, v_k_955_);
lean_ctor_set(v___x_851_, 0, v___x_960_);
v___x_966_ = v___x_851_;
goto v_reusejp_965_;
}
else
{
lean_object* v_reuseFailAlloc_967_; 
v_reuseFailAlloc_967_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_967_, 0, v___x_960_);
lean_ctor_set(v_reuseFailAlloc_967_, 1, v_k_955_);
lean_ctor_set(v_reuseFailAlloc_967_, 2, v_v_956_);
lean_ctor_set(v_reuseFailAlloc_967_, 3, v___x_962_);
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
}
}
else
{
lean_object* v___x_978_; lean_object* v___x_980_; 
v___x_978_ = lean_unsigned_to_nat(2u);
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 4, v_r_949_);
lean_ctor_set(v___x_851_, 3, v_impl_854_);
lean_ctor_set(v___x_851_, 0, v___x_978_);
v___x_980_ = v___x_851_;
goto v_reusejp_979_;
}
else
{
lean_object* v_reuseFailAlloc_981_; 
v_reuseFailAlloc_981_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_981_, 0, v___x_978_);
lean_ctor_set(v_reuseFailAlloc_981_, 1, v_k_846_);
lean_ctor_set(v_reuseFailAlloc_981_, 2, v_v_847_);
lean_ctor_set(v_reuseFailAlloc_981_, 3, v_impl_854_);
lean_ctor_set(v_reuseFailAlloc_981_, 4, v_r_949_);
v___x_980_ = v_reuseFailAlloc_981_;
goto v_reusejp_979_;
}
v_reusejp_979_:
{
return v___x_980_;
}
}
}
}
}
case 1:
{
lean_object* v___x_983_; 
lean_dec(v_v_847_);
lean_dec(v_k_846_);
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 2, v_v_843_);
lean_ctor_set(v___x_851_, 1, v_k_842_);
v___x_983_ = v___x_851_;
goto v_reusejp_982_;
}
else
{
lean_object* v_reuseFailAlloc_984_; 
v_reuseFailAlloc_984_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_984_, 0, v_size_845_);
lean_ctor_set(v_reuseFailAlloc_984_, 1, v_k_842_);
lean_ctor_set(v_reuseFailAlloc_984_, 2, v_v_843_);
lean_ctor_set(v_reuseFailAlloc_984_, 3, v_l_848_);
lean_ctor_set(v_reuseFailAlloc_984_, 4, v_r_849_);
v___x_983_ = v_reuseFailAlloc_984_;
goto v_reusejp_982_;
}
v_reusejp_982_:
{
return v___x_983_;
}
}
case 2:
{
lean_object* v_impl_985_; lean_object* v___x_986_; 
lean_dec(v_size_845_);
v_impl_985_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_mkObj_spec__0___redArg(v_k_842_, v_v_843_, v_r_849_);
v___x_986_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_848_))
{
lean_object* v_size_987_; lean_object* v_size_988_; lean_object* v_k_989_; lean_object* v_v_990_; lean_object* v_l_991_; lean_object* v_r_992_; lean_object* v___x_993_; lean_object* v___x_994_; uint8_t v___x_995_; 
v_size_987_ = lean_ctor_get(v_l_848_, 0);
v_size_988_ = lean_ctor_get(v_impl_985_, 0);
v_k_989_ = lean_ctor_get(v_impl_985_, 1);
v_v_990_ = lean_ctor_get(v_impl_985_, 2);
v_l_991_ = lean_ctor_get(v_impl_985_, 3);
lean_inc(v_l_991_);
v_r_992_ = lean_ctor_get(v_impl_985_, 4);
v___x_993_ = lean_unsigned_to_nat(3u);
v___x_994_ = lean_nat_mul(v___x_993_, v_size_987_);
v___x_995_ = lean_nat_dec_lt(v___x_994_, v_size_988_);
lean_dec(v___x_994_);
if (v___x_995_ == 0)
{
lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_999_; 
lean_dec(v_l_991_);
v___x_996_ = lean_nat_add(v___x_986_, v_size_987_);
v___x_997_ = lean_nat_add(v___x_996_, v_size_988_);
lean_dec(v___x_996_);
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 4, v_impl_985_);
lean_ctor_set(v___x_851_, 0, v___x_997_);
v___x_999_ = v___x_851_;
goto v_reusejp_998_;
}
else
{
lean_object* v_reuseFailAlloc_1000_; 
v_reuseFailAlloc_1000_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1000_, 0, v___x_997_);
lean_ctor_set(v_reuseFailAlloc_1000_, 1, v_k_846_);
lean_ctor_set(v_reuseFailAlloc_1000_, 2, v_v_847_);
lean_ctor_set(v_reuseFailAlloc_1000_, 3, v_l_848_);
lean_ctor_set(v_reuseFailAlloc_1000_, 4, v_impl_985_);
v___x_999_ = v_reuseFailAlloc_1000_;
goto v_reusejp_998_;
}
v_reusejp_998_:
{
return v___x_999_;
}
}
else
{
lean_object* v___x_1002_; uint8_t v_isShared_1003_; uint8_t v_isSharedCheck_1055_; 
lean_inc(v_r_992_);
lean_inc(v_v_990_);
lean_inc(v_k_989_);
lean_inc(v_size_988_);
v_isSharedCheck_1055_ = !lean_is_exclusive(v_impl_985_);
if (v_isSharedCheck_1055_ == 0)
{
lean_object* v_unused_1056_; lean_object* v_unused_1057_; lean_object* v_unused_1058_; lean_object* v_unused_1059_; lean_object* v_unused_1060_; 
v_unused_1056_ = lean_ctor_get(v_impl_985_, 4);
lean_dec(v_unused_1056_);
v_unused_1057_ = lean_ctor_get(v_impl_985_, 3);
lean_dec(v_unused_1057_);
v_unused_1058_ = lean_ctor_get(v_impl_985_, 2);
lean_dec(v_unused_1058_);
v_unused_1059_ = lean_ctor_get(v_impl_985_, 1);
lean_dec(v_unused_1059_);
v_unused_1060_ = lean_ctor_get(v_impl_985_, 0);
lean_dec(v_unused_1060_);
v___x_1002_ = v_impl_985_;
v_isShared_1003_ = v_isSharedCheck_1055_;
goto v_resetjp_1001_;
}
else
{
lean_dec(v_impl_985_);
v___x_1002_ = lean_box(0);
v_isShared_1003_ = v_isSharedCheck_1055_;
goto v_resetjp_1001_;
}
v_resetjp_1001_:
{
lean_object* v_size_1004_; lean_object* v_k_1005_; lean_object* v_v_1006_; lean_object* v_l_1007_; lean_object* v_r_1008_; lean_object* v_size_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; uint8_t v___x_1012_; 
v_size_1004_ = lean_ctor_get(v_l_991_, 0);
v_k_1005_ = lean_ctor_get(v_l_991_, 1);
v_v_1006_ = lean_ctor_get(v_l_991_, 2);
v_l_1007_ = lean_ctor_get(v_l_991_, 3);
v_r_1008_ = lean_ctor_get(v_l_991_, 4);
v_size_1009_ = lean_ctor_get(v_r_992_, 0);
v___x_1010_ = lean_unsigned_to_nat(2u);
v___x_1011_ = lean_nat_mul(v___x_1010_, v_size_1009_);
v___x_1012_ = lean_nat_dec_lt(v_size_1004_, v___x_1011_);
lean_dec(v___x_1011_);
if (v___x_1012_ == 0)
{
lean_object* v___x_1014_; uint8_t v_isShared_1015_; uint8_t v_isSharedCheck_1040_; 
lean_inc(v_r_1008_);
lean_inc(v_l_1007_);
lean_inc(v_v_1006_);
lean_inc(v_k_1005_);
v_isSharedCheck_1040_ = !lean_is_exclusive(v_l_991_);
if (v_isSharedCheck_1040_ == 0)
{
lean_object* v_unused_1041_; lean_object* v_unused_1042_; lean_object* v_unused_1043_; lean_object* v_unused_1044_; lean_object* v_unused_1045_; 
v_unused_1041_ = lean_ctor_get(v_l_991_, 4);
lean_dec(v_unused_1041_);
v_unused_1042_ = lean_ctor_get(v_l_991_, 3);
lean_dec(v_unused_1042_);
v_unused_1043_ = lean_ctor_get(v_l_991_, 2);
lean_dec(v_unused_1043_);
v_unused_1044_ = lean_ctor_get(v_l_991_, 1);
lean_dec(v_unused_1044_);
v_unused_1045_ = lean_ctor_get(v_l_991_, 0);
lean_dec(v_unused_1045_);
v___x_1014_ = v_l_991_;
v_isShared_1015_ = v_isSharedCheck_1040_;
goto v_resetjp_1013_;
}
else
{
lean_dec(v_l_991_);
v___x_1014_ = lean_box(0);
v_isShared_1015_ = v_isSharedCheck_1040_;
goto v_resetjp_1013_;
}
v_resetjp_1013_:
{
lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___y_1019_; lean_object* v___y_1020_; lean_object* v___y_1021_; lean_object* v___y_1030_; 
v___x_1016_ = lean_nat_add(v___x_986_, v_size_987_);
v___x_1017_ = lean_nat_add(v___x_1016_, v_size_988_);
lean_dec(v_size_988_);
if (!lean_is_scalar(v_l_1007_))
{
lean_object* v_size_1038_; 
v_size_1038_ = lean_ctor_get(v_l_1007_, 0);
lean_inc(v_size_1038_);
v___y_1030_ = v_size_1038_;
goto v___jp_1029_;
}
else
{
lean_object* v___x_1039_; 
v___x_1039_ = lean_unsigned_to_nat(0u);
v___y_1030_ = v___x_1039_;
goto v___jp_1029_;
}
v___jp_1018_:
{
lean_object* v___x_1022_; lean_object* v___x_1024_; 
v___x_1022_ = lean_nat_add(v___y_1020_, v___y_1021_);
lean_dec(v___y_1021_);
lean_dec(v___y_1020_);
if (v_isShared_1015_ == 0)
{
lean_ctor_set(v___x_1014_, 4, v_r_992_);
lean_ctor_set(v___x_1014_, 3, v_r_1008_);
lean_ctor_set(v___x_1014_, 2, v_v_990_);
lean_ctor_set(v___x_1014_, 1, v_k_989_);
lean_ctor_set(v___x_1014_, 0, v___x_1022_);
v___x_1024_ = v___x_1014_;
goto v_reusejp_1023_;
}
else
{
lean_object* v_reuseFailAlloc_1028_; 
v_reuseFailAlloc_1028_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1028_, 0, v___x_1022_);
lean_ctor_set(v_reuseFailAlloc_1028_, 1, v_k_989_);
lean_ctor_set(v_reuseFailAlloc_1028_, 2, v_v_990_);
lean_ctor_set(v_reuseFailAlloc_1028_, 3, v_r_1008_);
lean_ctor_set(v_reuseFailAlloc_1028_, 4, v_r_992_);
v___x_1024_ = v_reuseFailAlloc_1028_;
goto v_reusejp_1023_;
}
v_reusejp_1023_:
{
lean_object* v___x_1026_; 
if (v_isShared_1003_ == 0)
{
lean_ctor_set(v___x_1002_, 4, v___x_1024_);
lean_ctor_set(v___x_1002_, 3, v___y_1019_);
lean_ctor_set(v___x_1002_, 2, v_v_1006_);
lean_ctor_set(v___x_1002_, 1, v_k_1005_);
lean_ctor_set(v___x_1002_, 0, v___x_1017_);
v___x_1026_ = v___x_1002_;
goto v_reusejp_1025_;
}
else
{
lean_object* v_reuseFailAlloc_1027_; 
v_reuseFailAlloc_1027_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1027_, 0, v___x_1017_);
lean_ctor_set(v_reuseFailAlloc_1027_, 1, v_k_1005_);
lean_ctor_set(v_reuseFailAlloc_1027_, 2, v_v_1006_);
lean_ctor_set(v_reuseFailAlloc_1027_, 3, v___y_1019_);
lean_ctor_set(v_reuseFailAlloc_1027_, 4, v___x_1024_);
v___x_1026_ = v_reuseFailAlloc_1027_;
goto v_reusejp_1025_;
}
v_reusejp_1025_:
{
return v___x_1026_;
}
}
}
v___jp_1029_:
{
lean_object* v___x_1031_; lean_object* v___x_1033_; 
v___x_1031_ = lean_nat_add(v___x_1016_, v___y_1030_);
lean_dec(v___y_1030_);
lean_dec(v___x_1016_);
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 4, v_l_1007_);
lean_ctor_set(v___x_851_, 0, v___x_1031_);
v___x_1033_ = v___x_851_;
goto v_reusejp_1032_;
}
else
{
lean_object* v_reuseFailAlloc_1037_; 
v_reuseFailAlloc_1037_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1037_, 0, v___x_1031_);
lean_ctor_set(v_reuseFailAlloc_1037_, 1, v_k_846_);
lean_ctor_set(v_reuseFailAlloc_1037_, 2, v_v_847_);
lean_ctor_set(v_reuseFailAlloc_1037_, 3, v_l_848_);
lean_ctor_set(v_reuseFailAlloc_1037_, 4, v_l_1007_);
v___x_1033_ = v_reuseFailAlloc_1037_;
goto v_reusejp_1032_;
}
v_reusejp_1032_:
{
lean_object* v___x_1034_; 
v___x_1034_ = lean_nat_add(v___x_986_, v_size_1009_);
if (!lean_is_scalar(v_r_1008_))
{
lean_object* v_size_1035_; 
v_size_1035_ = lean_ctor_get(v_r_1008_, 0);
lean_inc(v_size_1035_);
v___y_1019_ = v___x_1033_;
v___y_1020_ = v___x_1034_;
v___y_1021_ = v_size_1035_;
goto v___jp_1018_;
}
else
{
lean_object* v___x_1036_; 
v___x_1036_ = lean_unsigned_to_nat(0u);
v___y_1019_ = v___x_1033_;
v___y_1020_ = v___x_1034_;
v___y_1021_ = v___x_1036_;
goto v___jp_1018_;
}
}
}
}
}
else
{
lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1050_; 
v___x_1046_ = lean_nat_add(v___x_986_, v_size_987_);
v___x_1047_ = lean_nat_add(v___x_1046_, v_size_988_);
lean_dec(v_size_988_);
v___x_1048_ = lean_nat_add(v___x_1046_, v_size_1004_);
lean_dec(v___x_1046_);
if (v_isShared_1003_ == 0)
{
lean_ctor_set(v___x_1002_, 4, v_l_991_);
lean_ctor_set(v___x_1002_, 3, v_l_848_);
lean_ctor_set(v___x_1002_, 2, v_v_847_);
lean_ctor_set(v___x_1002_, 1, v_k_846_);
lean_ctor_set(v___x_1002_, 0, v___x_1048_);
v___x_1050_ = v___x_1002_;
goto v_reusejp_1049_;
}
else
{
lean_object* v_reuseFailAlloc_1054_; 
v_reuseFailAlloc_1054_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1054_, 0, v___x_1048_);
lean_ctor_set(v_reuseFailAlloc_1054_, 1, v_k_846_);
lean_ctor_set(v_reuseFailAlloc_1054_, 2, v_v_847_);
lean_ctor_set(v_reuseFailAlloc_1054_, 3, v_l_848_);
lean_ctor_set(v_reuseFailAlloc_1054_, 4, v_l_991_);
v___x_1050_ = v_reuseFailAlloc_1054_;
goto v_reusejp_1049_;
}
v_reusejp_1049_:
{
lean_object* v___x_1052_; 
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 4, v_r_992_);
lean_ctor_set(v___x_851_, 3, v___x_1050_);
lean_ctor_set(v___x_851_, 2, v_v_990_);
lean_ctor_set(v___x_851_, 1, v_k_989_);
lean_ctor_set(v___x_851_, 0, v___x_1047_);
v___x_1052_ = v___x_851_;
goto v_reusejp_1051_;
}
else
{
lean_object* v_reuseFailAlloc_1053_; 
v_reuseFailAlloc_1053_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1053_, 0, v___x_1047_);
lean_ctor_set(v_reuseFailAlloc_1053_, 1, v_k_989_);
lean_ctor_set(v_reuseFailAlloc_1053_, 2, v_v_990_);
lean_ctor_set(v_reuseFailAlloc_1053_, 3, v___x_1050_);
lean_ctor_set(v_reuseFailAlloc_1053_, 4, v_r_992_);
v___x_1052_ = v_reuseFailAlloc_1053_;
goto v_reusejp_1051_;
}
v_reusejp_1051_:
{
return v___x_1052_;
}
}
}
}
}
}
else
{
lean_object* v_l_1061_; 
v_l_1061_ = lean_ctor_get(v_impl_985_, 3);
lean_inc(v_l_1061_);
if (!lean_is_scalar(v_l_1061_))
{
lean_object* v_r_1062_; lean_object* v_k_1063_; lean_object* v_v_1064_; lean_object* v___x_1066_; uint8_t v_isShared_1067_; uint8_t v_isSharedCheck_1087_; 
v_r_1062_ = lean_ctor_get(v_impl_985_, 4);
v_k_1063_ = lean_ctor_get(v_impl_985_, 1);
v_v_1064_ = lean_ctor_get(v_impl_985_, 2);
v_isSharedCheck_1087_ = !lean_is_exclusive(v_impl_985_);
if (v_isSharedCheck_1087_ == 0)
{
lean_object* v_unused_1088_; lean_object* v_unused_1089_; 
v_unused_1088_ = lean_ctor_get(v_impl_985_, 3);
lean_dec(v_unused_1088_);
v_unused_1089_ = lean_ctor_get(v_impl_985_, 0);
lean_dec(v_unused_1089_);
v___x_1066_ = v_impl_985_;
v_isShared_1067_ = v_isSharedCheck_1087_;
goto v_resetjp_1065_;
}
else
{
lean_inc(v_r_1062_);
lean_inc(v_v_1064_);
lean_inc(v_k_1063_);
lean_dec(v_impl_985_);
v___x_1066_ = lean_box(0);
v_isShared_1067_ = v_isSharedCheck_1087_;
goto v_resetjp_1065_;
}
v_resetjp_1065_:
{
lean_object* v_k_1068_; lean_object* v_v_1069_; lean_object* v___x_1071_; uint8_t v_isShared_1072_; uint8_t v_isSharedCheck_1083_; 
v_k_1068_ = lean_ctor_get(v_l_1061_, 1);
v_v_1069_ = lean_ctor_get(v_l_1061_, 2);
v_isSharedCheck_1083_ = !lean_is_exclusive(v_l_1061_);
if (v_isSharedCheck_1083_ == 0)
{
lean_object* v_unused_1084_; lean_object* v_unused_1085_; lean_object* v_unused_1086_; 
v_unused_1084_ = lean_ctor_get(v_l_1061_, 4);
lean_dec(v_unused_1084_);
v_unused_1085_ = lean_ctor_get(v_l_1061_, 3);
lean_dec(v_unused_1085_);
v_unused_1086_ = lean_ctor_get(v_l_1061_, 0);
lean_dec(v_unused_1086_);
v___x_1071_ = v_l_1061_;
v_isShared_1072_ = v_isSharedCheck_1083_;
goto v_resetjp_1070_;
}
else
{
lean_inc(v_v_1069_);
lean_inc(v_k_1068_);
lean_dec(v_l_1061_);
v___x_1071_ = lean_box(0);
v_isShared_1072_ = v_isSharedCheck_1083_;
goto v_resetjp_1070_;
}
v_resetjp_1070_:
{
lean_object* v___x_1073_; lean_object* v___x_1075_; 
v___x_1073_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_1062_, 2);
if (v_isShared_1072_ == 0)
{
lean_ctor_set(v___x_1071_, 4, v_r_1062_);
lean_ctor_set(v___x_1071_, 3, v_r_1062_);
lean_ctor_set(v___x_1071_, 2, v_v_847_);
lean_ctor_set(v___x_1071_, 1, v_k_846_);
lean_ctor_set(v___x_1071_, 0, v___x_986_);
v___x_1075_ = v___x_1071_;
goto v_reusejp_1074_;
}
else
{
lean_object* v_reuseFailAlloc_1082_; 
v_reuseFailAlloc_1082_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1082_, 0, v___x_986_);
lean_ctor_set(v_reuseFailAlloc_1082_, 1, v_k_846_);
lean_ctor_set(v_reuseFailAlloc_1082_, 2, v_v_847_);
lean_ctor_set(v_reuseFailAlloc_1082_, 3, v_r_1062_);
lean_ctor_set(v_reuseFailAlloc_1082_, 4, v_r_1062_);
v___x_1075_ = v_reuseFailAlloc_1082_;
goto v_reusejp_1074_;
}
v_reusejp_1074_:
{
lean_object* v___x_1077_; 
lean_inc(v_r_1062_);
if (v_isShared_1067_ == 0)
{
lean_ctor_set(v___x_1066_, 3, v_r_1062_);
lean_ctor_set(v___x_1066_, 0, v___x_986_);
v___x_1077_ = v___x_1066_;
goto v_reusejp_1076_;
}
else
{
lean_object* v_reuseFailAlloc_1081_; 
v_reuseFailAlloc_1081_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1081_, 0, v___x_986_);
lean_ctor_set(v_reuseFailAlloc_1081_, 1, v_k_1063_);
lean_ctor_set(v_reuseFailAlloc_1081_, 2, v_v_1064_);
lean_ctor_set(v_reuseFailAlloc_1081_, 3, v_r_1062_);
lean_ctor_set(v_reuseFailAlloc_1081_, 4, v_r_1062_);
v___x_1077_ = v_reuseFailAlloc_1081_;
goto v_reusejp_1076_;
}
v_reusejp_1076_:
{
lean_object* v___x_1079_; 
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 4, v___x_1077_);
lean_ctor_set(v___x_851_, 3, v___x_1075_);
lean_ctor_set(v___x_851_, 2, v_v_1069_);
lean_ctor_set(v___x_851_, 1, v_k_1068_);
lean_ctor_set(v___x_851_, 0, v___x_1073_);
v___x_1079_ = v___x_851_;
goto v_reusejp_1078_;
}
else
{
lean_object* v_reuseFailAlloc_1080_; 
v_reuseFailAlloc_1080_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1080_, 0, v___x_1073_);
lean_ctor_set(v_reuseFailAlloc_1080_, 1, v_k_1068_);
lean_ctor_set(v_reuseFailAlloc_1080_, 2, v_v_1069_);
lean_ctor_set(v_reuseFailAlloc_1080_, 3, v___x_1075_);
lean_ctor_set(v_reuseFailAlloc_1080_, 4, v___x_1077_);
v___x_1079_ = v_reuseFailAlloc_1080_;
goto v_reusejp_1078_;
}
v_reusejp_1078_:
{
return v___x_1079_;
}
}
}
}
}
}
else
{
lean_object* v_r_1090_; 
v_r_1090_ = lean_ctor_get(v_impl_985_, 4);
lean_inc(v_r_1090_);
if (!lean_is_scalar(v_r_1090_))
{
lean_object* v_k_1091_; lean_object* v_v_1092_; lean_object* v___x_1094_; uint8_t v_isShared_1095_; uint8_t v_isSharedCheck_1103_; 
v_k_1091_ = lean_ctor_get(v_impl_985_, 1);
v_v_1092_ = lean_ctor_get(v_impl_985_, 2);
v_isSharedCheck_1103_ = !lean_is_exclusive(v_impl_985_);
if (v_isSharedCheck_1103_ == 0)
{
lean_object* v_unused_1104_; lean_object* v_unused_1105_; lean_object* v_unused_1106_; 
v_unused_1104_ = lean_ctor_get(v_impl_985_, 4);
lean_dec(v_unused_1104_);
v_unused_1105_ = lean_ctor_get(v_impl_985_, 3);
lean_dec(v_unused_1105_);
v_unused_1106_ = lean_ctor_get(v_impl_985_, 0);
lean_dec(v_unused_1106_);
v___x_1094_ = v_impl_985_;
v_isShared_1095_ = v_isSharedCheck_1103_;
goto v_resetjp_1093_;
}
else
{
lean_inc(v_v_1092_);
lean_inc(v_k_1091_);
lean_dec(v_impl_985_);
v___x_1094_ = lean_box(0);
v_isShared_1095_ = v_isSharedCheck_1103_;
goto v_resetjp_1093_;
}
v_resetjp_1093_:
{
lean_object* v___x_1096_; lean_object* v___x_1098_; 
v___x_1096_ = lean_unsigned_to_nat(3u);
if (v_isShared_1095_ == 0)
{
lean_ctor_set(v___x_1094_, 4, v_l_1061_);
lean_ctor_set(v___x_1094_, 2, v_v_847_);
lean_ctor_set(v___x_1094_, 1, v_k_846_);
lean_ctor_set(v___x_1094_, 0, v___x_986_);
v___x_1098_ = v___x_1094_;
goto v_reusejp_1097_;
}
else
{
lean_object* v_reuseFailAlloc_1102_; 
v_reuseFailAlloc_1102_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1102_, 0, v___x_986_);
lean_ctor_set(v_reuseFailAlloc_1102_, 1, v_k_846_);
lean_ctor_set(v_reuseFailAlloc_1102_, 2, v_v_847_);
lean_ctor_set(v_reuseFailAlloc_1102_, 3, v_l_1061_);
lean_ctor_set(v_reuseFailAlloc_1102_, 4, v_l_1061_);
v___x_1098_ = v_reuseFailAlloc_1102_;
goto v_reusejp_1097_;
}
v_reusejp_1097_:
{
lean_object* v___x_1100_; 
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 4, v_r_1090_);
lean_ctor_set(v___x_851_, 3, v___x_1098_);
lean_ctor_set(v___x_851_, 2, v_v_1092_);
lean_ctor_set(v___x_851_, 1, v_k_1091_);
lean_ctor_set(v___x_851_, 0, v___x_1096_);
v___x_1100_ = v___x_851_;
goto v_reusejp_1099_;
}
else
{
lean_object* v_reuseFailAlloc_1101_; 
v_reuseFailAlloc_1101_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1101_, 0, v___x_1096_);
lean_ctor_set(v_reuseFailAlloc_1101_, 1, v_k_1091_);
lean_ctor_set(v_reuseFailAlloc_1101_, 2, v_v_1092_);
lean_ctor_set(v_reuseFailAlloc_1101_, 3, v___x_1098_);
lean_ctor_set(v_reuseFailAlloc_1101_, 4, v_r_1090_);
v___x_1100_ = v_reuseFailAlloc_1101_;
goto v_reusejp_1099_;
}
v_reusejp_1099_:
{
return v___x_1100_;
}
}
}
}
else
{
lean_object* v___x_1107_; lean_object* v___x_1109_; 
v___x_1107_ = lean_unsigned_to_nat(2u);
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 4, v_impl_985_);
lean_ctor_set(v___x_851_, 3, v_r_1090_);
lean_ctor_set(v___x_851_, 0, v___x_1107_);
v___x_1109_ = v___x_851_;
goto v_reusejp_1108_;
}
else
{
lean_object* v_reuseFailAlloc_1110_; 
v_reuseFailAlloc_1110_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1110_, 0, v___x_1107_);
lean_ctor_set(v_reuseFailAlloc_1110_, 1, v_k_846_);
lean_ctor_set(v_reuseFailAlloc_1110_, 2, v_v_847_);
lean_ctor_set(v_reuseFailAlloc_1110_, 3, v_r_1090_);
lean_ctor_set(v_reuseFailAlloc_1110_, 4, v_impl_985_);
v___x_1109_ = v_reuseFailAlloc_1110_;
goto v_reusejp_1108_;
}
v_reusejp_1108_:
{
return v___x_1109_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_1112_; lean_object* v___x_1113_; 
v___x_1112_ = lean_unsigned_to_nat(1u);
v___x_1113_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1113_, 0, v___x_1112_);
lean_ctor_set(v___x_1113_, 1, v_k_842_);
lean_ctor_set(v___x_1113_, 2, v_v_843_);
lean_ctor_set(v___x_1113_, 3, v_t_844_);
lean_ctor_set(v___x_1113_, 4, v_t_844_);
return v___x_1113_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1___redArg(lean_object* v_as_x27_1114_, lean_object* v_b_1115_){
_start:
{
if (!lean_is_scalar(v_as_x27_1114_))
{
lean_object* v_head_1116_; lean_object* v_tail_1117_; lean_object* v_fst_1118_; lean_object* v_snd_1119_; lean_object* v_r_1120_; 
v_head_1116_ = lean_ctor_get(v_as_x27_1114_, 0);
v_tail_1117_ = lean_ctor_get(v_as_x27_1114_, 1);
v_fst_1118_ = lean_ctor_get(v_head_1116_, 0);
v_snd_1119_ = lean_ctor_get(v_head_1116_, 1);
lean_inc(v_snd_1119_);
lean_inc(v_fst_1118_);
v_r_1120_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_mkObj_spec__0___redArg(v_fst_1118_, v_snd_1119_, v_b_1115_);
v_as_x27_1114_ = v_tail_1117_;
v_b_1115_ = v_r_1120_;
goto _start;
}
else
{
return v_b_1115_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1___redArg___boxed(lean_object* v_as_x27_1122_, lean_object* v_b_1123_){
_start:
{
lean_object* v_res_1124_; 
v_res_1124_ = l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1___redArg(v_as_x27_1122_, v_b_1123_);
lean_dec(v_as_x27_1122_);
return v_res_1124_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_mkObj(lean_object* v_o_1125_){
_start:
{
lean_object* v_r_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; 
v_r_1126_ = lean_box(1);
v___x_1127_ = l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1___redArg(v_o_1125_, v_r_1126_);
v___x_1128_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_1128_, 0, v___x_1127_);
return v___x_1128_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_mkObj___boxed(lean_object* v_o_1129_){
_start:
{
lean_object* v_res_1130_; 
v_res_1130_ = l_Lean_Json_mkObj(v_o_1129_);
lean_dec(v_o_1129_);
return v_res_1130_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_mkObj_spec__0(lean_object* v_00_u03b2_1131_, lean_object* v_k_1132_, lean_object* v_v_1133_, lean_object* v_t_1134_, lean_object* v_hl_1135_){
_start:
{
lean_object* v___x_1136_; 
v___x_1136_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_mkObj_spec__0___redArg(v_k_1132_, v_v_1133_, v_t_1134_);
return v___x_1136_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1(lean_object* v_as_1137_, lean_object* v_as_x27_1138_, lean_object* v_b_1139_, lean_object* v_a_1140_){
_start:
{
lean_object* v___x_1141_; 
v___x_1141_ = l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1___redArg(v_as_x27_1138_, v_b_1139_);
return v___x_1141_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1___boxed(lean_object* v_as_1142_, lean_object* v_as_x27_1143_, lean_object* v_b_1144_, lean_object* v_a_1145_){
_start:
{
lean_object* v_res_1146_; 
v_res_1146_ = l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1(v_as_1142_, v_as_x27_1143_, v_b_1144_, v_a_1145_);
lean_dec(v_as_x27_1143_);
lean_dec(v_as_1142_);
return v_res_1146_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instCoeNat___lam__0(lean_object* v_n_1147_){
_start:
{
lean_object* v___x_1148_; lean_object* v___x_1149_; 
v___x_1148_ = l_Lean_JsonNumber_fromNat(v_n_1147_);
v___x_1149_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1149_, 0, v___x_1148_);
return v___x_1149_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instCoeInt___lam__0(lean_object* v_n_1152_){
_start:
{
lean_object* v___x_1153_; lean_object* v___x_1154_; 
v___x_1153_ = l_Lean_JsonNumber_fromInt(v_n_1152_);
v___x_1154_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1154_, 0, v___x_1153_);
return v___x_1154_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instCoeString___lam__0(lean_object* v_s_1157_){
_start:
{
lean_object* v___x_1158_; 
v___x_1158_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1158_, 0, v_s_1157_);
return v___x_1158_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instCoeBool___lam__0(uint8_t v_b_1161_){
_start:
{
lean_object* v___x_1162_; 
v___x_1162_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1162_, 0, v_b_1161_);
return v___x_1162_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instCoeBool___lam__0___boxed(lean_object* v_b_1163_){
_start:
{
uint8_t v_b_boxed_1164_; lean_object* v_res_1165_; 
v_b_boxed_1164_ = lean_unbox(v_b_1163_);
v_res_1165_ = l_Lean_Json_instCoeBool___lam__0(v_b_boxed_1164_);
return v_res_1165_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instOfNat(lean_object* v_n_1168_){
_start:
{
lean_object* v___x_1169_; lean_object* v___x_1170_; 
v___x_1169_ = l_Lean_JsonNumber_fromNat(v_n_1168_);
v___x_1170_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1170_, 0, v___x_1169_);
return v___x_1170_;
}
}
LEAN_EXPORT uint8_t l_Lean_Json_isNull(lean_object* v_x_1171_){
_start:
{
if (lean_obj_tag(v_x_1171_) == 0)
{
uint8_t v___x_1172_; 
v___x_1172_ = 1;
return v___x_1172_;
}
else
{
uint8_t v___x_1173_; 
v___x_1173_ = 0;
return v___x_1173_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_isNull___boxed(lean_object* v_x_1174_){
_start:
{
uint8_t v_res_1175_; lean_object* v_r_1176_; 
v_res_1175_ = l_Lean_Json_isNull(v_x_1174_);
lean_dec(v_x_1174_);
v_r_1176_ = lean_box(v_res_1175_);
return v_r_1176_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObj_x3f(lean_object* v_x_1180_){
_start:
{
if (lean_obj_tag(v_x_1180_) == 5)
{
lean_object* v_kvPairs_1181_; uint8_t v_tag_1182_; 
v_kvPairs_1181_ = lean_ctor_get(v_x_1180_, 0);
v_tag_1182_ = 1;
lean_inc(v_kvPairs_1181_);
struct lean_results_1 _res = {v_kvPairs_1181_, v_tag_1182_};
return _res;
}
else
{
lean_object* v___x_1183_; 
v___x_1183_ = ((lean_object*)(l_Lean_Json_getObj_x3f___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1183_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1183_);
lean_dec_ref(v___x_1183_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObj_x3f___boxed(lean_object* v_x_1184_){
_start:
{
lean_object* v_res_1185_; 
{
struct lean_results_1 _res = l_Lean_Json_getObj_x3f(v_x_1184_);
v_res_1185_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1185_, 0, _res.v0);
}
lean_dec(v_x_1184_);
return v_res_1185_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getArr_x3f(lean_object* v_x_1189_){
_start:
{
if (lean_obj_tag(v_x_1189_) == 4)
{
lean_object* v_elems_1190_; uint8_t v_tag_1191_; 
v_elems_1190_ = lean_ctor_get(v_x_1189_, 0);
v_tag_1191_ = 1;
lean_inc_ref(v_elems_1190_);
struct lean_results_1 _res = {v_elems_1190_, v_tag_1191_};
return _res;
}
else
{
lean_object* v___x_1192_; 
v___x_1192_ = ((lean_object*)(l_Lean_Json_getArr_x3f___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1192_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1192_);
lean_dec_ref(v___x_1192_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getArr_x3f___boxed(lean_object* v_x_1193_){
_start:
{
lean_object* v_res_1194_; 
{
struct lean_results_1 _res = l_Lean_Json_getArr_x3f(v_x_1193_);
v_res_1194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1194_, 0, _res.v0);
}
lean_dec(v_x_1193_);
return v_res_1194_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getStr_x3f(lean_object* v_x_1198_){
_start:
{
if (lean_obj_tag(v_x_1198_) == 3)
{
lean_object* v_s_1199_; uint8_t v_tag_1200_; 
v_s_1199_ = lean_ctor_get(v_x_1198_, 0);
v_tag_1200_ = 1;
lean_inc_ref(v_s_1199_);
struct lean_results_1 _res = {v_s_1199_, v_tag_1200_};
return _res;
}
else
{
lean_object* v___x_1201_; 
v___x_1201_ = ((lean_object*)(l_Lean_Json_getStr_x3f___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1201_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1201_);
lean_dec_ref(v___x_1201_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getStr_x3f___boxed(lean_object* v_x_1202_){
_start:
{
lean_object* v_res_1203_; 
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_x_1202_);
v_res_1203_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1203_, 0, _res.v0);
}
lean_dec(v_x_1202_);
return v_res_1203_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getNat_x3f(lean_object* v_x_1207_){
_start:
{
if (lean_obj_tag(v_x_1207_) == 2)
{
lean_object* v_n_1210_; lean_object* v_mantissa_1211_; lean_object* v_exponent_1212_; lean_object* v_natZero_1213_; lean_object* v_intZero_1214_; uint8_t v_isNeg_1215_; 
v_n_1210_ = lean_ctor_get(v_x_1207_, 0);
v_mantissa_1211_ = lean_ctor_get(v_n_1210_, 0);
v_exponent_1212_ = lean_ctor_get(v_n_1210_, 1);
v_natZero_1213_ = lean_unsigned_to_nat(0u);
v_intZero_1214_ = lean_obj_once(&l_Lean_instHashableJsonNumber_hash___closed__0, &l_Lean_instHashableJsonNumber_hash___closed__0_once, _init_l_Lean_instHashableJsonNumber_hash___closed__0);
v_isNeg_1215_ = lean_int_dec_lt(v_mantissa_1211_, v_intZero_1214_);
if (v_isNeg_1215_ == 0)
{
uint8_t v___x_1216_; 
v___x_1216_ = lean_nat_dec_eq(v_exponent_1212_, v_natZero_1213_);
if (v___x_1216_ == 0)
{
goto v___jp_1208_;
}
else
{
lean_object* v_a_1217_; uint8_t v_tag_1218_; 
v_a_1217_ = lean_nat_abs(v_mantissa_1211_);
v_tag_1218_ = 1;
struct lean_results_1 _res = {v_a_1217_, v_tag_1218_};
return _res;
}
}
else
{
goto v___jp_1208_;
}
}
else
{
goto v___jp_1208_;
}
v___jp_1208_:
{
lean_object* v___x_1209_; 
v___x_1209_ = ((lean_object*)(l_Lean_Json_getNat_x3f___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1209_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1209_);
lean_dec_ref(v___x_1209_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getNat_x3f___boxed(lean_object* v_x_1219_){
_start:
{
lean_object* v_res_1220_; 
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v_x_1219_);
v_res_1220_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1220_, 0, _res.v0);
}
lean_dec(v_x_1219_);
return v_res_1220_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getInt_x3f(lean_object* v_x_1224_){
_start:
{
if (lean_obj_tag(v_x_1224_) == 2)
{
lean_object* v_n_1227_; lean_object* v_mantissa_1228_; lean_object* v_exponent_1229_; lean_object* v___x_1230_; uint8_t v___x_1231_; 
v_n_1227_ = lean_ctor_get(v_x_1224_, 0);
v_mantissa_1228_ = lean_ctor_get(v_n_1227_, 0);
v_exponent_1229_ = lean_ctor_get(v_n_1227_, 1);
v___x_1230_ = lean_unsigned_to_nat(0u);
v___x_1231_ = lean_nat_dec_eq(v_exponent_1229_, v___x_1230_);
if (v___x_1231_ == 0)
{
goto v___jp_1225_;
}
else
{
uint8_t v_tag_1232_; 
v_tag_1232_ = 1;
lean_inc(v_mantissa_1228_);
struct lean_results_1 _res = {v_mantissa_1228_, v_tag_1232_};
return _res;
}
}
else
{
goto v___jp_1225_;
}
v___jp_1225_:
{
lean_object* v___x_1226_; 
v___x_1226_ = ((lean_object*)(l_Lean_Json_getInt_x3f___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1226_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1226_);
lean_dec_ref(v___x_1226_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getInt_x3f___boxed(lean_object* v_x_1233_){
_start:
{
lean_object* v_res_1234_; 
{
struct lean_results_1 _res = l_Lean_Json_getInt_x3f(v_x_1233_);
v_res_1234_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1234_, 0, _res.v0);
}
lean_dec(v_x_1233_);
return v_res_1234_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getBool_x3f(lean_object* v_x_1238_){
_start:
{
if (lean_obj_tag(v_x_1238_) == 1)
{
uint8_t v_b_1239_; uint8_t v_tag_1240_; lean_object* v___x_1241_; 
v_b_1239_ = lean_ctor_get_uint8(v_x_1238_, 0);
v_tag_1240_ = 1;
v___x_1241_ = lean_box(v_b_1239_);
struct lean_results_1 _res = {v___x_1241_, v_tag_1240_};
return _res;
}
else
{
lean_object* v___x_1242_; 
v___x_1242_ = ((lean_object*)(l_Lean_Json_getBool_x3f___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1242_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1242_);
lean_dec_ref(v___x_1242_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getBool_x3f___boxed(lean_object* v_x_1243_){
_start:
{
lean_object* v_res_1244_; 
{
struct lean_results_1 _res = l_Lean_Json_getBool_x3f(v_x_1243_);
v_res_1244_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1244_, 0, _res.v0);
}
lean_dec(v_x_1243_);
return v_res_1244_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getNum_x3f(lean_object* v_x_1248_){
_start:
{
if (lean_obj_tag(v_x_1248_) == 2)
{
lean_object* v_n_1249_; uint8_t v_tag_1250_; 
v_n_1249_ = lean_ctor_get(v_x_1248_, 0);
v_tag_1250_ = 1;
lean_inc_ref(v_n_1249_);
struct lean_results_1 _res = {v_n_1249_, v_tag_1250_};
return _res;
}
else
{
lean_object* v___x_1251_; 
v___x_1251_ = ((lean_object*)(l_Lean_Json_getNum_x3f___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1251_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1251_);
lean_dec_ref(v___x_1251_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getNum_x3f___boxed(lean_object* v_x_1252_){
_start:
{
lean_object* v_res_1253_; 
{
struct lean_results_1 _res = l_Lean_Json_getNum_x3f(v_x_1252_);
v_res_1253_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1253_, 0, _res.v0);
}
lean_dec(v_x_1252_);
return v_res_1253_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjVal_x3f(lean_object* v_x_1257_, lean_object* v_x_1258_){
_start:
{
if (lean_obj_tag(v_x_1257_) == 5)
{
lean_object* v_kvPairs_1259_; lean_object* v___x_1260_; 
v_kvPairs_1259_ = lean_ctor_get(v_x_1257_, 0);
v___x_1260_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__2___redArg(v_kvPairs_1259_, v_x_1258_);
if (!lean_is_scalar(v___x_1260_))
{
lean_object* v_val_1264_; uint8_t v_tag_1265_; 
v_val_1264_ = lean_ctor_get(v___x_1260_, 0);
lean_inc(v_val_1264_);
lean_dec_ref_known(v___x_1260_, 1);
v_tag_1265_ = 1;
struct lean_results_1 _res = {v_val_1264_, v_tag_1265_};
return _res;
}
else
{
lean_object* v___x_1261_; lean_object* v___x_1262_; uint8_t v_tag_1263_; 
v___x_1261_ = ((lean_object*)(l_Lean_Json_getObjVal_x3f___closed__0));
v___x_1262_ = lean_string_append(v___x_1261_, v_x_1258_);
v_tag_1263_ = 0;
struct lean_results_1 _res = {v___x_1262_, v_tag_1263_};
return _res;
}
}
else
{
lean_object* v___x_1266_; 
v___x_1266_ = ((lean_object*)(l_Lean_Json_getObjVal_x3f___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1266_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1266_);
lean_dec_ref(v___x_1266_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjVal_x3f___boxed(lean_object* v_x_1267_, lean_object* v_x_1268_){
_start:
{
lean_object* v_res_1269_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v_x_1267_, v_x_1268_);
v_res_1269_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1269_, 0, _res.v0);
}
lean_dec_ref(v_x_1268_);
lean_dec(v_x_1267_);
return v_res_1269_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getArrVal_x3f(lean_object* v_x_1273_, lean_object* v_x_1274_){
_start:
{
if (lean_obj_tag(v_x_1273_) == 4)
{
lean_object* v_elems_1275_; lean_object* v___x_1276_; uint8_t v___x_1277_; 
v_elems_1275_ = lean_ctor_get(v_x_1273_, 0);
v___x_1276_ = lean_array_get_size(v_elems_1275_);
v___x_1277_ = lean_nat_dec_lt(v_x_1274_, v___x_1276_);
if (v___x_1277_ == 0)
{
lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; uint8_t v_tag_1281_; 
v___x_1278_ = ((lean_object*)(l_Lean_Json_getArrVal_x3f___closed__0));
v___x_1279_ = l_Nat_reprFast(v_x_1274_);
v___x_1280_ = lean_string_append(v___x_1278_, v___x_1279_);
lean_dec_ref(v___x_1279_);
v_tag_1281_ = 0;
struct lean_results_1 _res = {v___x_1280_, v_tag_1281_};
return _res;
}
else
{
lean_object* v___x_1282_; uint8_t v_tag_1283_; 
v___x_1282_ = lean_array_fget_borrowed(v_elems_1275_, v_x_1274_);
v_tag_1283_ = 1;
lean_inc(v___x_1282_);
struct lean_results_1 _res = {v___x_1282_, v_tag_1283_};
return _res;
}
}
else
{
lean_object* v___x_1284_; 
v___x_1284_ = ((lean_object*)(l_Lean_Json_getArrVal_x3f___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1284_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1284_);
lean_dec_ref(v___x_1284_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getArrVal_x3f___boxed(lean_object* v_x_1285_, lean_object* v_x_1286_){
_start:
{
lean_object* v_res_1287_; 
{
struct lean_results_1 _res = l_Lean_Json_getArrVal_x3f(v_x_1285_, v_x_1286_);
v_res_1287_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1287_, 0, _res.v0);
}
lean_dec(v_x_1286_);
lean_dec(v_x_1285_);
return v_res_1287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValD(lean_object* v_j_1288_, lean_object* v_k_1289_){
_start:
{
lean_object* v___y_1290_; uint8_t v___y_1291_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v_j_1288_, v_k_1289_);
v___y_1290_ = _res.v0;
v___y_1291_ = _res.v1;
}
if (v___y_1291_ == 0)
{
lean_object* v___x_1292_; 
lean_dec(v___y_1290_);
v___x_1292_ = lean_box(0);
return v___x_1292_;
}
else
{
return v___y_1290_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValD___boxed(lean_object* v_j_1293_, lean_object* v_k_1294_){
_start:
{
lean_object* v_res_1295_; 
v_res_1295_ = l_Lean_Json_getObjValD(v_j_1293_, v_k_1294_);
lean_dec_ref(v_k_1294_);
lean_dec(v_j_1293_);
return v_res_1295_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Json_setObjVal_x21_spec__1(lean_object* v_msg_1296_){
_start:
{
lean_object* v___x_1297_; lean_object* v___x_1298_; 
v___x_1297_ = lean_box(0);
v___x_1298_ = lean_panic_fn_borrowed(v___x_1297_, v_msg_1296_);
return v___x_1298_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0_spec__0___redArg(lean_object* v_msg_1299_){
_start:
{
lean_object* v___x_1300_; lean_object* v___x_1301_; 
v___x_1300_ = lean_box(1);
v___x_1301_ = lean_panic_fn_borrowed(v___x_1300_, v_msg_1299_);
return v___x_1301_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; 
v___x_1305_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__2));
v___x_1306_ = lean_unsigned_to_nat(35u);
v___x_1307_ = lean_unsigned_to_nat(182u);
v___x_1308_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__1));
v___x_1309_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__0));
v___x_1310_ = l_mkPanicMessageWithDecl(v___x_1309_, v___x_1308_, v___x_1307_, v___x_1306_, v___x_1305_);
return v___x_1310_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; 
v___x_1311_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__2));
v___x_1312_ = lean_unsigned_to_nat(21u);
v___x_1313_ = lean_unsigned_to_nat(183u);
v___x_1314_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__1));
v___x_1315_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__0));
v___x_1316_ = l_mkPanicMessageWithDecl(v___x_1315_, v___x_1314_, v___x_1313_, v___x_1312_, v___x_1311_);
return v___x_1316_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__7(void){
_start:
{
lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; 
v___x_1319_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__6));
v___x_1320_ = lean_unsigned_to_nat(35u);
v___x_1321_ = lean_unsigned_to_nat(276u);
v___x_1322_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__5));
v___x_1323_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__0));
v___x_1324_ = l_mkPanicMessageWithDecl(v___x_1323_, v___x_1322_, v___x_1321_, v___x_1320_, v___x_1319_);
return v___x_1324_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__8(void){
_start:
{
lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; 
v___x_1325_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__6));
v___x_1326_ = lean_unsigned_to_nat(21u);
v___x_1327_ = lean_unsigned_to_nat(277u);
v___x_1328_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__5));
v___x_1329_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__0));
v___x_1330_ = l_mkPanicMessageWithDecl(v___x_1329_, v___x_1328_, v___x_1327_, v___x_1326_, v___x_1325_);
return v___x_1330_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg(lean_object* v_k_1331_, lean_object* v_v_1332_, lean_object* v_t_1333_){
_start:
{
if (!lean_is_scalar(v_t_1333_))
{
lean_object* v_size_1334_; lean_object* v_k_1335_; lean_object* v_v_1336_; lean_object* v_l_1337_; lean_object* v_r_1338_; lean_object* v___x_1340_; uint8_t v_isShared_1341_; uint8_t v_isSharedCheck_1676_; 
v_size_1334_ = lean_ctor_get(v_t_1333_, 0);
v_k_1335_ = lean_ctor_get(v_t_1333_, 1);
v_v_1336_ = lean_ctor_get(v_t_1333_, 2);
v_l_1337_ = lean_ctor_get(v_t_1333_, 3);
v_r_1338_ = lean_ctor_get(v_t_1333_, 4);
v_isSharedCheck_1676_ = !lean_is_exclusive(v_t_1333_);
if (v_isSharedCheck_1676_ == 0)
{
v___x_1340_ = v_t_1333_;
v_isShared_1341_ = v_isSharedCheck_1676_;
goto v_resetjp_1339_;
}
else
{
lean_inc(v_r_1338_);
lean_inc(v_l_1337_);
lean_inc(v_v_1336_);
lean_inc(v_k_1335_);
lean_inc(v_size_1334_);
lean_dec(v_t_1333_);
v___x_1340_ = lean_box(0);
v_isShared_1341_ = v_isSharedCheck_1676_;
goto v_resetjp_1339_;
}
v_resetjp_1339_:
{
uint8_t v___x_1342_; 
v___x_1342_ = lean_string_compare(v_k_1331_, v_k_1335_);
switch(v___x_1342_)
{
case 0:
{
lean_object* v___x_1343_; 
lean_dec(v_size_1334_);
v___x_1343_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg(v_k_1331_, v_v_1332_, v_l_1337_);
if (!lean_is_scalar(v_r_1338_))
{
if (!lean_is_scalar(v___x_1343_))
{
lean_object* v_size_1344_; lean_object* v_size_1345_; lean_object* v_k_1346_; lean_object* v_v_1347_; lean_object* v_l_1348_; lean_object* v_r_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; uint8_t v___x_1352_; 
v_size_1344_ = lean_ctor_get(v_r_1338_, 0);
v_size_1345_ = lean_ctor_get(v___x_1343_, 0);
v_k_1346_ = lean_ctor_get(v___x_1343_, 1);
v_v_1347_ = lean_ctor_get(v___x_1343_, 2);
v_l_1348_ = lean_ctor_get(v___x_1343_, 3);
v_r_1349_ = lean_ctor_get(v___x_1343_, 4);
lean_inc(v_r_1349_);
v___x_1350_ = lean_unsigned_to_nat(3u);
v___x_1351_ = lean_nat_mul(v___x_1350_, v_size_1344_);
v___x_1352_ = lean_nat_dec_lt(v___x_1351_, v_size_1345_);
lean_dec(v___x_1351_);
if (v___x_1352_ == 0)
{
lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1357_; 
lean_dec(v_r_1349_);
v___x_1353_ = lean_unsigned_to_nat(1u);
v___x_1354_ = lean_nat_add(v___x_1353_, v_size_1345_);
v___x_1355_ = lean_nat_add(v___x_1354_, v_size_1344_);
lean_dec(v___x_1354_);
if (v_isShared_1341_ == 0)
{
lean_ctor_set(v___x_1340_, 3, v___x_1343_);
lean_ctor_set(v___x_1340_, 0, v___x_1355_);
v___x_1357_ = v___x_1340_;
goto v_reusejp_1356_;
}
else
{
lean_object* v_reuseFailAlloc_1358_; 
v_reuseFailAlloc_1358_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1358_, 0, v___x_1355_);
lean_ctor_set(v_reuseFailAlloc_1358_, 1, v_k_1335_);
lean_ctor_set(v_reuseFailAlloc_1358_, 2, v_v_1336_);
lean_ctor_set(v_reuseFailAlloc_1358_, 3, v___x_1343_);
lean_ctor_set(v_reuseFailAlloc_1358_, 4, v_r_1338_);
v___x_1357_ = v_reuseFailAlloc_1358_;
goto v_reusejp_1356_;
}
v_reusejp_1356_:
{
return v___x_1357_;
}
}
else
{
lean_object* v___x_1360_; uint8_t v_isShared_1361_; uint8_t v_isSharedCheck_1421_; 
lean_inc(v_l_1348_);
lean_inc(v_v_1347_);
lean_inc(v_k_1346_);
lean_inc(v_size_1345_);
v_isSharedCheck_1421_ = !lean_is_exclusive(v___x_1343_);
if (v_isSharedCheck_1421_ == 0)
{
lean_object* v_unused_1422_; lean_object* v_unused_1423_; lean_object* v_unused_1424_; lean_object* v_unused_1425_; lean_object* v_unused_1426_; 
v_unused_1422_ = lean_ctor_get(v___x_1343_, 4);
lean_dec(v_unused_1422_);
v_unused_1423_ = lean_ctor_get(v___x_1343_, 3);
lean_dec(v_unused_1423_);
v_unused_1424_ = lean_ctor_get(v___x_1343_, 2);
lean_dec(v_unused_1424_);
v_unused_1425_ = lean_ctor_get(v___x_1343_, 1);
lean_dec(v_unused_1425_);
v_unused_1426_ = lean_ctor_get(v___x_1343_, 0);
lean_dec(v_unused_1426_);
v___x_1360_ = v___x_1343_;
v_isShared_1361_ = v_isSharedCheck_1421_;
goto v_resetjp_1359_;
}
else
{
lean_dec(v___x_1343_);
v___x_1360_ = lean_box(0);
v_isShared_1361_ = v_isSharedCheck_1421_;
goto v_resetjp_1359_;
}
v_resetjp_1359_:
{
if (!lean_is_scalar(v_l_1348_))
{
if (!lean_is_scalar(v_r_1349_))
{
lean_object* v_size_1362_; lean_object* v_size_1363_; lean_object* v_k_1364_; lean_object* v_v_1365_; lean_object* v_l_1366_; lean_object* v_r_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; uint8_t v___x_1370_; 
v_size_1362_ = lean_ctor_get(v_l_1348_, 0);
v_size_1363_ = lean_ctor_get(v_r_1349_, 0);
v_k_1364_ = lean_ctor_get(v_r_1349_, 1);
v_v_1365_ = lean_ctor_get(v_r_1349_, 2);
v_l_1366_ = lean_ctor_get(v_r_1349_, 3);
v_r_1367_ = lean_ctor_get(v_r_1349_, 4);
v___x_1368_ = lean_unsigned_to_nat(2u);
v___x_1369_ = lean_nat_mul(v___x_1368_, v_size_1362_);
v___x_1370_ = lean_nat_dec_lt(v_size_1363_, v___x_1369_);
lean_dec(v___x_1369_);
if (v___x_1370_ == 0)
{
lean_object* v___x_1372_; uint8_t v_isShared_1373_; uint8_t v_isSharedCheck_1400_; 
lean_inc(v_r_1367_);
lean_inc(v_l_1366_);
lean_inc(v_v_1365_);
lean_inc(v_k_1364_);
v_isSharedCheck_1400_ = !lean_is_exclusive(v_r_1349_);
if (v_isSharedCheck_1400_ == 0)
{
lean_object* v_unused_1401_; lean_object* v_unused_1402_; lean_object* v_unused_1403_; lean_object* v_unused_1404_; lean_object* v_unused_1405_; 
v_unused_1401_ = lean_ctor_get(v_r_1349_, 4);
lean_dec(v_unused_1401_);
v_unused_1402_ = lean_ctor_get(v_r_1349_, 3);
lean_dec(v_unused_1402_);
v_unused_1403_ = lean_ctor_get(v_r_1349_, 2);
lean_dec(v_unused_1403_);
v_unused_1404_ = lean_ctor_get(v_r_1349_, 1);
lean_dec(v_unused_1404_);
v_unused_1405_ = lean_ctor_get(v_r_1349_, 0);
lean_dec(v_unused_1405_);
v___x_1372_ = v_r_1349_;
v_isShared_1373_ = v_isSharedCheck_1400_;
goto v_resetjp_1371_;
}
else
{
lean_dec(v_r_1349_);
v___x_1372_ = lean_box(0);
v_isShared_1373_ = v_isSharedCheck_1400_;
goto v_resetjp_1371_;
}
v_resetjp_1371_:
{
lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___y_1378_; lean_object* v___y_1379_; lean_object* v___y_1380_; lean_object* v___x_1388_; lean_object* v___y_1390_; 
v___x_1374_ = lean_unsigned_to_nat(1u);
v___x_1375_ = lean_nat_add(v___x_1374_, v_size_1345_);
lean_dec(v_size_1345_);
v___x_1376_ = lean_nat_add(v___x_1375_, v_size_1344_);
lean_dec(v___x_1375_);
v___x_1388_ = lean_nat_add(v___x_1374_, v_size_1362_);
if (!lean_is_scalar(v_l_1366_))
{
lean_object* v_size_1398_; 
v_size_1398_ = lean_ctor_get(v_l_1366_, 0);
lean_inc(v_size_1398_);
v___y_1390_ = v_size_1398_;
goto v___jp_1389_;
}
else
{
lean_object* v___x_1399_; 
v___x_1399_ = lean_unsigned_to_nat(0u);
v___y_1390_ = v___x_1399_;
goto v___jp_1389_;
}
v___jp_1377_:
{
lean_object* v___x_1381_; lean_object* v___x_1383_; 
v___x_1381_ = lean_nat_add(v___y_1379_, v___y_1380_);
lean_dec(v___y_1380_);
lean_dec(v___y_1379_);
if (v_isShared_1373_ == 0)
{
lean_ctor_set(v___x_1372_, 4, v_r_1338_);
lean_ctor_set(v___x_1372_, 3, v_r_1367_);
lean_ctor_set(v___x_1372_, 2, v_v_1336_);
lean_ctor_set(v___x_1372_, 1, v_k_1335_);
lean_ctor_set(v___x_1372_, 0, v___x_1381_);
v___x_1383_ = v___x_1372_;
goto v_reusejp_1382_;
}
else
{
lean_object* v_reuseFailAlloc_1387_; 
v_reuseFailAlloc_1387_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1387_, 0, v___x_1381_);
lean_ctor_set(v_reuseFailAlloc_1387_, 1, v_k_1335_);
lean_ctor_set(v_reuseFailAlloc_1387_, 2, v_v_1336_);
lean_ctor_set(v_reuseFailAlloc_1387_, 3, v_r_1367_);
lean_ctor_set(v_reuseFailAlloc_1387_, 4, v_r_1338_);
v___x_1383_ = v_reuseFailAlloc_1387_;
goto v_reusejp_1382_;
}
v_reusejp_1382_:
{
lean_object* v___x_1385_; 
if (v_isShared_1361_ == 0)
{
lean_ctor_set(v___x_1360_, 4, v___x_1383_);
lean_ctor_set(v___x_1360_, 3, v___y_1378_);
lean_ctor_set(v___x_1360_, 2, v_v_1365_);
lean_ctor_set(v___x_1360_, 1, v_k_1364_);
lean_ctor_set(v___x_1360_, 0, v___x_1376_);
v___x_1385_ = v___x_1360_;
goto v_reusejp_1384_;
}
else
{
lean_object* v_reuseFailAlloc_1386_; 
v_reuseFailAlloc_1386_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1386_, 0, v___x_1376_);
lean_ctor_set(v_reuseFailAlloc_1386_, 1, v_k_1364_);
lean_ctor_set(v_reuseFailAlloc_1386_, 2, v_v_1365_);
lean_ctor_set(v_reuseFailAlloc_1386_, 3, v___y_1378_);
lean_ctor_set(v_reuseFailAlloc_1386_, 4, v___x_1383_);
v___x_1385_ = v_reuseFailAlloc_1386_;
goto v_reusejp_1384_;
}
v_reusejp_1384_:
{
return v___x_1385_;
}
}
}
v___jp_1389_:
{
lean_object* v___x_1391_; lean_object* v___x_1393_; 
v___x_1391_ = lean_nat_add(v___x_1388_, v___y_1390_);
lean_dec(v___y_1390_);
lean_dec(v___x_1388_);
if (v_isShared_1341_ == 0)
{
lean_ctor_set(v___x_1340_, 4, v_l_1366_);
lean_ctor_set(v___x_1340_, 3, v_l_1348_);
lean_ctor_set(v___x_1340_, 2, v_v_1347_);
lean_ctor_set(v___x_1340_, 1, v_k_1346_);
lean_ctor_set(v___x_1340_, 0, v___x_1391_);
v___x_1393_ = v___x_1340_;
goto v_reusejp_1392_;
}
else
{
lean_object* v_reuseFailAlloc_1397_; 
v_reuseFailAlloc_1397_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1397_, 0, v___x_1391_);
lean_ctor_set(v_reuseFailAlloc_1397_, 1, v_k_1346_);
lean_ctor_set(v_reuseFailAlloc_1397_, 2, v_v_1347_);
lean_ctor_set(v_reuseFailAlloc_1397_, 3, v_l_1348_);
lean_ctor_set(v_reuseFailAlloc_1397_, 4, v_l_1366_);
v___x_1393_ = v_reuseFailAlloc_1397_;
goto v_reusejp_1392_;
}
v_reusejp_1392_:
{
lean_object* v___x_1394_; 
v___x_1394_ = lean_nat_add(v___x_1374_, v_size_1344_);
if (!lean_is_scalar(v_r_1367_))
{
lean_object* v_size_1395_; 
v_size_1395_ = lean_ctor_get(v_r_1367_, 0);
lean_inc(v_size_1395_);
v___y_1378_ = v___x_1393_;
v___y_1379_ = v___x_1394_;
v___y_1380_ = v_size_1395_;
goto v___jp_1377_;
}
else
{
lean_object* v___x_1396_; 
v___x_1396_ = lean_unsigned_to_nat(0u);
v___y_1378_ = v___x_1393_;
v___y_1379_ = v___x_1394_;
v___y_1380_ = v___x_1396_;
goto v___jp_1377_;
}
}
}
}
}
else
{
lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1412_; 
v___x_1406_ = lean_unsigned_to_nat(1u);
v___x_1407_ = lean_nat_add(v___x_1406_, v_size_1345_);
lean_dec(v_size_1345_);
v___x_1408_ = lean_nat_add(v___x_1407_, v_size_1344_);
lean_dec(v___x_1407_);
v___x_1409_ = lean_nat_add(v___x_1406_, v_size_1344_);
v___x_1410_ = lean_nat_add(v___x_1409_, v_size_1363_);
lean_dec(v___x_1409_);
if (v_isShared_1361_ == 0)
{
lean_ctor_set(v___x_1360_, 4, v_r_1338_);
lean_ctor_set(v___x_1360_, 3, v_r_1349_);
lean_ctor_set(v___x_1360_, 2, v_v_1336_);
lean_ctor_set(v___x_1360_, 1, v_k_1335_);
lean_ctor_set(v___x_1360_, 0, v___x_1410_);
v___x_1412_ = v___x_1360_;
goto v_reusejp_1411_;
}
else
{
lean_object* v_reuseFailAlloc_1416_; 
v_reuseFailAlloc_1416_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1416_, 0, v___x_1410_);
lean_ctor_set(v_reuseFailAlloc_1416_, 1, v_k_1335_);
lean_ctor_set(v_reuseFailAlloc_1416_, 2, v_v_1336_);
lean_ctor_set(v_reuseFailAlloc_1416_, 3, v_r_1349_);
lean_ctor_set(v_reuseFailAlloc_1416_, 4, v_r_1338_);
v___x_1412_ = v_reuseFailAlloc_1416_;
goto v_reusejp_1411_;
}
v_reusejp_1411_:
{
lean_object* v___x_1414_; 
if (v_isShared_1341_ == 0)
{
lean_ctor_set(v___x_1340_, 4, v___x_1412_);
lean_ctor_set(v___x_1340_, 3, v_l_1348_);
lean_ctor_set(v___x_1340_, 2, v_v_1347_);
lean_ctor_set(v___x_1340_, 1, v_k_1346_);
lean_ctor_set(v___x_1340_, 0, v___x_1408_);
v___x_1414_ = v___x_1340_;
goto v_reusejp_1413_;
}
else
{
lean_object* v_reuseFailAlloc_1415_; 
v_reuseFailAlloc_1415_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1415_, 0, v___x_1408_);
lean_ctor_set(v_reuseFailAlloc_1415_, 1, v_k_1346_);
lean_ctor_set(v_reuseFailAlloc_1415_, 2, v_v_1347_);
lean_ctor_set(v_reuseFailAlloc_1415_, 3, v_l_1348_);
lean_ctor_set(v_reuseFailAlloc_1415_, 4, v___x_1412_);
v___x_1414_ = v_reuseFailAlloc_1415_;
goto v_reusejp_1413_;
}
v_reusejp_1413_:
{
return v___x_1414_;
}
}
}
}
else
{
lean_object* v___x_1417_; lean_object* v___x_1418_; 
lean_dec_ref_known(v_l_1348_, 5);
lean_del_object(v___x_1360_);
lean_dec(v_v_1347_);
lean_dec(v_k_1346_);
lean_dec(v_size_1345_);
lean_dec_ref_known(v_r_1338_, 5);
lean_del_object(v___x_1340_);
lean_dec(v_v_1336_);
lean_dec(v_k_1335_);
v___x_1417_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__3);
v___x_1418_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0_spec__0___redArg(v___x_1417_);
return v___x_1418_;
}
}
else
{
lean_object* v___x_1419_; lean_object* v___x_1420_; 
lean_del_object(v___x_1360_);
lean_dec(v_r_1349_);
lean_dec(v_v_1347_);
lean_dec(v_k_1346_);
lean_dec(v_size_1345_);
lean_dec_ref_known(v_r_1338_, 5);
lean_del_object(v___x_1340_);
lean_dec(v_v_1336_);
lean_dec(v_k_1335_);
v___x_1419_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__4, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__4_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__4);
v___x_1420_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0_spec__0___redArg(v___x_1419_);
return v___x_1420_;
}
}
}
}
else
{
lean_object* v_size_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1431_; 
v_size_1427_ = lean_ctor_get(v_r_1338_, 0);
v___x_1428_ = lean_unsigned_to_nat(1u);
v___x_1429_ = lean_nat_add(v___x_1428_, v_size_1427_);
if (v_isShared_1341_ == 0)
{
lean_ctor_set(v___x_1340_, 3, v___x_1343_);
lean_ctor_set(v___x_1340_, 0, v___x_1429_);
v___x_1431_ = v___x_1340_;
goto v_reusejp_1430_;
}
else
{
lean_object* v_reuseFailAlloc_1432_; 
v_reuseFailAlloc_1432_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1432_, 0, v___x_1429_);
lean_ctor_set(v_reuseFailAlloc_1432_, 1, v_k_1335_);
lean_ctor_set(v_reuseFailAlloc_1432_, 2, v_v_1336_);
lean_ctor_set(v_reuseFailAlloc_1432_, 3, v___x_1343_);
lean_ctor_set(v_reuseFailAlloc_1432_, 4, v_r_1338_);
v___x_1431_ = v_reuseFailAlloc_1432_;
goto v_reusejp_1430_;
}
v_reusejp_1430_:
{
return v___x_1431_;
}
}
}
else
{
if (!lean_is_scalar(v___x_1343_))
{
lean_object* v_l_1433_; 
v_l_1433_ = lean_ctor_get(v___x_1343_, 3);
if (!lean_is_scalar(v_l_1433_))
{
lean_object* v_r_1434_; 
lean_inc_ref(v_l_1433_);
v_r_1434_ = lean_ctor_get(v___x_1343_, 4);
lean_inc(v_r_1434_);
if (!lean_is_scalar(v_r_1434_))
{
lean_object* v_size_1435_; lean_object* v_k_1436_; lean_object* v_v_1437_; lean_object* v___x_1439_; uint8_t v_isShared_1440_; uint8_t v_isSharedCheck_1451_; 
v_size_1435_ = lean_ctor_get(v___x_1343_, 0);
v_k_1436_ = lean_ctor_get(v___x_1343_, 1);
v_v_1437_ = lean_ctor_get(v___x_1343_, 2);
v_isSharedCheck_1451_ = !lean_is_exclusive(v___x_1343_);
if (v_isSharedCheck_1451_ == 0)
{
lean_object* v_unused_1452_; lean_object* v_unused_1453_; 
v_unused_1452_ = lean_ctor_get(v___x_1343_, 4);
lean_dec(v_unused_1452_);
v_unused_1453_ = lean_ctor_get(v___x_1343_, 3);
lean_dec(v_unused_1453_);
v___x_1439_ = v___x_1343_;
v_isShared_1440_ = v_isSharedCheck_1451_;
goto v_resetjp_1438_;
}
else
{
lean_inc(v_v_1437_);
lean_inc(v_k_1436_);
lean_inc(v_size_1435_);
lean_dec(v___x_1343_);
v___x_1439_ = lean_box(0);
v_isShared_1440_ = v_isSharedCheck_1451_;
goto v_resetjp_1438_;
}
v_resetjp_1438_:
{
lean_object* v_size_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1446_; 
v_size_1441_ = lean_ctor_get(v_r_1434_, 0);
v___x_1442_ = lean_unsigned_to_nat(1u);
v___x_1443_ = lean_nat_add(v___x_1442_, v_size_1435_);
lean_dec(v_size_1435_);
v___x_1444_ = lean_nat_add(v___x_1442_, v_size_1441_);
if (v_isShared_1440_ == 0)
{
lean_ctor_set(v___x_1439_, 4, v_r_1338_);
lean_ctor_set(v___x_1439_, 3, v_r_1434_);
lean_ctor_set(v___x_1439_, 2, v_v_1336_);
lean_ctor_set(v___x_1439_, 1, v_k_1335_);
lean_ctor_set(v___x_1439_, 0, v___x_1444_);
v___x_1446_ = v___x_1439_;
goto v_reusejp_1445_;
}
else
{
lean_object* v_reuseFailAlloc_1450_; 
v_reuseFailAlloc_1450_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1450_, 0, v___x_1444_);
lean_ctor_set(v_reuseFailAlloc_1450_, 1, v_k_1335_);
lean_ctor_set(v_reuseFailAlloc_1450_, 2, v_v_1336_);
lean_ctor_set(v_reuseFailAlloc_1450_, 3, v_r_1434_);
lean_ctor_set(v_reuseFailAlloc_1450_, 4, v_r_1338_);
v___x_1446_ = v_reuseFailAlloc_1450_;
goto v_reusejp_1445_;
}
v_reusejp_1445_:
{
lean_object* v___x_1448_; 
if (v_isShared_1341_ == 0)
{
lean_ctor_set(v___x_1340_, 4, v___x_1446_);
lean_ctor_set(v___x_1340_, 3, v_l_1433_);
lean_ctor_set(v___x_1340_, 2, v_v_1437_);
lean_ctor_set(v___x_1340_, 1, v_k_1436_);
lean_ctor_set(v___x_1340_, 0, v___x_1443_);
v___x_1448_ = v___x_1340_;
goto v_reusejp_1447_;
}
else
{
lean_object* v_reuseFailAlloc_1449_; 
v_reuseFailAlloc_1449_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1449_, 0, v___x_1443_);
lean_ctor_set(v_reuseFailAlloc_1449_, 1, v_k_1436_);
lean_ctor_set(v_reuseFailAlloc_1449_, 2, v_v_1437_);
lean_ctor_set(v_reuseFailAlloc_1449_, 3, v_l_1433_);
lean_ctor_set(v_reuseFailAlloc_1449_, 4, v___x_1446_);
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
else
{
lean_object* v_k_1454_; lean_object* v_v_1455_; lean_object* v___x_1457_; uint8_t v_isShared_1458_; uint8_t v_isSharedCheck_1467_; 
v_k_1454_ = lean_ctor_get(v___x_1343_, 1);
v_v_1455_ = lean_ctor_get(v___x_1343_, 2);
v_isSharedCheck_1467_ = !lean_is_exclusive(v___x_1343_);
if (v_isSharedCheck_1467_ == 0)
{
lean_object* v_unused_1468_; lean_object* v_unused_1469_; lean_object* v_unused_1470_; 
v_unused_1468_ = lean_ctor_get(v___x_1343_, 4);
lean_dec(v_unused_1468_);
v_unused_1469_ = lean_ctor_get(v___x_1343_, 3);
lean_dec(v_unused_1469_);
v_unused_1470_ = lean_ctor_get(v___x_1343_, 0);
lean_dec(v_unused_1470_);
v___x_1457_ = v___x_1343_;
v_isShared_1458_ = v_isSharedCheck_1467_;
goto v_resetjp_1456_;
}
else
{
lean_inc(v_v_1455_);
lean_inc(v_k_1454_);
lean_dec(v___x_1343_);
v___x_1457_ = lean_box(0);
v_isShared_1458_ = v_isSharedCheck_1467_;
goto v_resetjp_1456_;
}
v_resetjp_1456_:
{
lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1462_; 
v___x_1459_ = lean_unsigned_to_nat(3u);
v___x_1460_ = lean_unsigned_to_nat(1u);
if (v_isShared_1458_ == 0)
{
lean_ctor_set(v___x_1457_, 3, v_r_1434_);
lean_ctor_set(v___x_1457_, 2, v_v_1336_);
lean_ctor_set(v___x_1457_, 1, v_k_1335_);
lean_ctor_set(v___x_1457_, 0, v___x_1460_);
v___x_1462_ = v___x_1457_;
goto v_reusejp_1461_;
}
else
{
lean_object* v_reuseFailAlloc_1466_; 
v_reuseFailAlloc_1466_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1466_, 0, v___x_1460_);
lean_ctor_set(v_reuseFailAlloc_1466_, 1, v_k_1335_);
lean_ctor_set(v_reuseFailAlloc_1466_, 2, v_v_1336_);
lean_ctor_set(v_reuseFailAlloc_1466_, 3, v_r_1434_);
lean_ctor_set(v_reuseFailAlloc_1466_, 4, v_r_1434_);
v___x_1462_ = v_reuseFailAlloc_1466_;
goto v_reusejp_1461_;
}
v_reusejp_1461_:
{
lean_object* v___x_1464_; 
if (v_isShared_1341_ == 0)
{
lean_ctor_set(v___x_1340_, 4, v___x_1462_);
lean_ctor_set(v___x_1340_, 3, v_l_1433_);
lean_ctor_set(v___x_1340_, 2, v_v_1455_);
lean_ctor_set(v___x_1340_, 1, v_k_1454_);
lean_ctor_set(v___x_1340_, 0, v___x_1459_);
v___x_1464_ = v___x_1340_;
goto v_reusejp_1463_;
}
else
{
lean_object* v_reuseFailAlloc_1465_; 
v_reuseFailAlloc_1465_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1465_, 0, v___x_1459_);
lean_ctor_set(v_reuseFailAlloc_1465_, 1, v_k_1454_);
lean_ctor_set(v_reuseFailAlloc_1465_, 2, v_v_1455_);
lean_ctor_set(v_reuseFailAlloc_1465_, 3, v_l_1433_);
lean_ctor_set(v_reuseFailAlloc_1465_, 4, v___x_1462_);
v___x_1464_ = v_reuseFailAlloc_1465_;
goto v_reusejp_1463_;
}
v_reusejp_1463_:
{
return v___x_1464_;
}
}
}
}
}
else
{
lean_object* v_r_1471_; 
v_r_1471_ = lean_ctor_get(v___x_1343_, 4);
lean_inc(v_r_1471_);
if (!lean_is_scalar(v_r_1471_))
{
lean_object* v_k_1472_; lean_object* v_v_1473_; lean_object* v___x_1475_; uint8_t v_isShared_1476_; uint8_t v_isSharedCheck_1497_; 
lean_inc(v_l_1433_);
v_k_1472_ = lean_ctor_get(v___x_1343_, 1);
v_v_1473_ = lean_ctor_get(v___x_1343_, 2);
v_isSharedCheck_1497_ = !lean_is_exclusive(v___x_1343_);
if (v_isSharedCheck_1497_ == 0)
{
lean_object* v_unused_1498_; lean_object* v_unused_1499_; lean_object* v_unused_1500_; 
v_unused_1498_ = lean_ctor_get(v___x_1343_, 4);
lean_dec(v_unused_1498_);
v_unused_1499_ = lean_ctor_get(v___x_1343_, 3);
lean_dec(v_unused_1499_);
v_unused_1500_ = lean_ctor_get(v___x_1343_, 0);
lean_dec(v_unused_1500_);
v___x_1475_ = v___x_1343_;
v_isShared_1476_ = v_isSharedCheck_1497_;
goto v_resetjp_1474_;
}
else
{
lean_inc(v_v_1473_);
lean_inc(v_k_1472_);
lean_dec(v___x_1343_);
v___x_1475_ = lean_box(0);
v_isShared_1476_ = v_isSharedCheck_1497_;
goto v_resetjp_1474_;
}
v_resetjp_1474_:
{
lean_object* v_k_1477_; lean_object* v_v_1478_; lean_object* v___x_1480_; uint8_t v_isShared_1481_; uint8_t v_isSharedCheck_1493_; 
v_k_1477_ = lean_ctor_get(v_r_1471_, 1);
v_v_1478_ = lean_ctor_get(v_r_1471_, 2);
v_isSharedCheck_1493_ = !lean_is_exclusive(v_r_1471_);
if (v_isSharedCheck_1493_ == 0)
{
lean_object* v_unused_1494_; lean_object* v_unused_1495_; lean_object* v_unused_1496_; 
v_unused_1494_ = lean_ctor_get(v_r_1471_, 4);
lean_dec(v_unused_1494_);
v_unused_1495_ = lean_ctor_get(v_r_1471_, 3);
lean_dec(v_unused_1495_);
v_unused_1496_ = lean_ctor_get(v_r_1471_, 0);
lean_dec(v_unused_1496_);
v___x_1480_ = v_r_1471_;
v_isShared_1481_ = v_isSharedCheck_1493_;
goto v_resetjp_1479_;
}
else
{
lean_inc(v_v_1478_);
lean_inc(v_k_1477_);
lean_dec(v_r_1471_);
v___x_1480_ = lean_box(0);
v_isShared_1481_ = v_isSharedCheck_1493_;
goto v_resetjp_1479_;
}
v_resetjp_1479_:
{
lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1485_; 
v___x_1482_ = lean_unsigned_to_nat(3u);
v___x_1483_ = lean_unsigned_to_nat(1u);
if (v_isShared_1481_ == 0)
{
lean_ctor_set(v___x_1480_, 4, v_l_1433_);
lean_ctor_set(v___x_1480_, 3, v_l_1433_);
lean_ctor_set(v___x_1480_, 2, v_v_1473_);
lean_ctor_set(v___x_1480_, 1, v_k_1472_);
lean_ctor_set(v___x_1480_, 0, v___x_1483_);
v___x_1485_ = v___x_1480_;
goto v_reusejp_1484_;
}
else
{
lean_object* v_reuseFailAlloc_1492_; 
v_reuseFailAlloc_1492_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1492_, 0, v___x_1483_);
lean_ctor_set(v_reuseFailAlloc_1492_, 1, v_k_1472_);
lean_ctor_set(v_reuseFailAlloc_1492_, 2, v_v_1473_);
lean_ctor_set(v_reuseFailAlloc_1492_, 3, v_l_1433_);
lean_ctor_set(v_reuseFailAlloc_1492_, 4, v_l_1433_);
v___x_1485_ = v_reuseFailAlloc_1492_;
goto v_reusejp_1484_;
}
v_reusejp_1484_:
{
lean_object* v___x_1487_; 
if (v_isShared_1476_ == 0)
{
lean_ctor_set(v___x_1475_, 4, v_l_1433_);
lean_ctor_set(v___x_1475_, 2, v_v_1336_);
lean_ctor_set(v___x_1475_, 1, v_k_1335_);
lean_ctor_set(v___x_1475_, 0, v___x_1483_);
v___x_1487_ = v___x_1475_;
goto v_reusejp_1486_;
}
else
{
lean_object* v_reuseFailAlloc_1491_; 
v_reuseFailAlloc_1491_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1491_, 0, v___x_1483_);
lean_ctor_set(v_reuseFailAlloc_1491_, 1, v_k_1335_);
lean_ctor_set(v_reuseFailAlloc_1491_, 2, v_v_1336_);
lean_ctor_set(v_reuseFailAlloc_1491_, 3, v_l_1433_);
lean_ctor_set(v_reuseFailAlloc_1491_, 4, v_l_1433_);
v___x_1487_ = v_reuseFailAlloc_1491_;
goto v_reusejp_1486_;
}
v_reusejp_1486_:
{
lean_object* v___x_1489_; 
if (v_isShared_1341_ == 0)
{
lean_ctor_set(v___x_1340_, 4, v___x_1487_);
lean_ctor_set(v___x_1340_, 3, v___x_1485_);
lean_ctor_set(v___x_1340_, 2, v_v_1478_);
lean_ctor_set(v___x_1340_, 1, v_k_1477_);
lean_ctor_set(v___x_1340_, 0, v___x_1482_);
v___x_1489_ = v___x_1340_;
goto v_reusejp_1488_;
}
else
{
lean_object* v_reuseFailAlloc_1490_; 
v_reuseFailAlloc_1490_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1490_, 0, v___x_1482_);
lean_ctor_set(v_reuseFailAlloc_1490_, 1, v_k_1477_);
lean_ctor_set(v_reuseFailAlloc_1490_, 2, v_v_1478_);
lean_ctor_set(v_reuseFailAlloc_1490_, 3, v___x_1485_);
lean_ctor_set(v_reuseFailAlloc_1490_, 4, v___x_1487_);
v___x_1489_ = v_reuseFailAlloc_1490_;
goto v_reusejp_1488_;
}
v_reusejp_1488_:
{
return v___x_1489_;
}
}
}
}
}
}
else
{
lean_object* v___x_1501_; lean_object* v___x_1503_; 
v___x_1501_ = lean_unsigned_to_nat(2u);
if (v_isShared_1341_ == 0)
{
lean_ctor_set(v___x_1340_, 4, v_r_1471_);
lean_ctor_set(v___x_1340_, 3, v___x_1343_);
lean_ctor_set(v___x_1340_, 0, v___x_1501_);
v___x_1503_ = v___x_1340_;
goto v_reusejp_1502_;
}
else
{
lean_object* v_reuseFailAlloc_1504_; 
v_reuseFailAlloc_1504_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1504_, 0, v___x_1501_);
lean_ctor_set(v_reuseFailAlloc_1504_, 1, v_k_1335_);
lean_ctor_set(v_reuseFailAlloc_1504_, 2, v_v_1336_);
lean_ctor_set(v_reuseFailAlloc_1504_, 3, v___x_1343_);
lean_ctor_set(v_reuseFailAlloc_1504_, 4, v_r_1471_);
v___x_1503_ = v_reuseFailAlloc_1504_;
goto v_reusejp_1502_;
}
v_reusejp_1502_:
{
return v___x_1503_;
}
}
}
}
else
{
lean_object* v___x_1505_; lean_object* v___x_1507_; 
v___x_1505_ = lean_unsigned_to_nat(1u);
if (v_isShared_1341_ == 0)
{
lean_ctor_set(v___x_1340_, 4, v___x_1343_);
lean_ctor_set(v___x_1340_, 3, v___x_1343_);
lean_ctor_set(v___x_1340_, 0, v___x_1505_);
v___x_1507_ = v___x_1340_;
goto v_reusejp_1506_;
}
else
{
lean_object* v_reuseFailAlloc_1508_; 
v_reuseFailAlloc_1508_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1508_, 0, v___x_1505_);
lean_ctor_set(v_reuseFailAlloc_1508_, 1, v_k_1335_);
lean_ctor_set(v_reuseFailAlloc_1508_, 2, v_v_1336_);
lean_ctor_set(v_reuseFailAlloc_1508_, 3, v___x_1343_);
lean_ctor_set(v_reuseFailAlloc_1508_, 4, v___x_1343_);
v___x_1507_ = v_reuseFailAlloc_1508_;
goto v_reusejp_1506_;
}
v_reusejp_1506_:
{
return v___x_1507_;
}
}
}
}
case 1:
{
lean_object* v___x_1510_; 
lean_dec(v_v_1336_);
lean_dec(v_k_1335_);
if (v_isShared_1341_ == 0)
{
lean_ctor_set(v___x_1340_, 2, v_v_1332_);
lean_ctor_set(v___x_1340_, 1, v_k_1331_);
v___x_1510_ = v___x_1340_;
goto v_reusejp_1509_;
}
else
{
lean_object* v_reuseFailAlloc_1511_; 
v_reuseFailAlloc_1511_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1511_, 0, v_size_1334_);
lean_ctor_set(v_reuseFailAlloc_1511_, 1, v_k_1331_);
lean_ctor_set(v_reuseFailAlloc_1511_, 2, v_v_1332_);
lean_ctor_set(v_reuseFailAlloc_1511_, 3, v_l_1337_);
lean_ctor_set(v_reuseFailAlloc_1511_, 4, v_r_1338_);
v___x_1510_ = v_reuseFailAlloc_1511_;
goto v_reusejp_1509_;
}
v_reusejp_1509_:
{
return v___x_1510_;
}
}
case 2:
{
lean_object* v___x_1512_; 
lean_dec(v_size_1334_);
v___x_1512_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg(v_k_1331_, v_v_1332_, v_r_1338_);
if (!lean_is_scalar(v_l_1337_))
{
if (!lean_is_scalar(v___x_1512_))
{
lean_object* v_size_1513_; lean_object* v_size_1514_; lean_object* v_k_1515_; lean_object* v_v_1516_; lean_object* v_l_1517_; lean_object* v_r_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; uint8_t v___x_1521_; 
v_size_1513_ = lean_ctor_get(v_l_1337_, 0);
v_size_1514_ = lean_ctor_get(v___x_1512_, 0);
v_k_1515_ = lean_ctor_get(v___x_1512_, 1);
v_v_1516_ = lean_ctor_get(v___x_1512_, 2);
v_l_1517_ = lean_ctor_get(v___x_1512_, 3);
lean_inc(v_l_1517_);
v_r_1518_ = lean_ctor_get(v___x_1512_, 4);
v___x_1519_ = lean_unsigned_to_nat(3u);
v___x_1520_ = lean_nat_mul(v___x_1519_, v_size_1513_);
v___x_1521_ = lean_nat_dec_lt(v___x_1520_, v_size_1514_);
lean_dec(v___x_1520_);
if (v___x_1521_ == 0)
{
lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1526_; 
lean_dec(v_l_1517_);
v___x_1522_ = lean_unsigned_to_nat(1u);
v___x_1523_ = lean_nat_add(v___x_1522_, v_size_1513_);
v___x_1524_ = lean_nat_add(v___x_1523_, v_size_1514_);
lean_dec(v___x_1523_);
if (v_isShared_1341_ == 0)
{
lean_ctor_set(v___x_1340_, 4, v___x_1512_);
lean_ctor_set(v___x_1340_, 0, v___x_1524_);
v___x_1526_ = v___x_1340_;
goto v_reusejp_1525_;
}
else
{
lean_object* v_reuseFailAlloc_1527_; 
v_reuseFailAlloc_1527_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1527_, 0, v___x_1524_);
lean_ctor_set(v_reuseFailAlloc_1527_, 1, v_k_1335_);
lean_ctor_set(v_reuseFailAlloc_1527_, 2, v_v_1336_);
lean_ctor_set(v_reuseFailAlloc_1527_, 3, v_l_1337_);
lean_ctor_set(v_reuseFailAlloc_1527_, 4, v___x_1512_);
v___x_1526_ = v_reuseFailAlloc_1527_;
goto v_reusejp_1525_;
}
v_reusejp_1525_:
{
return v___x_1526_;
}
}
else
{
lean_object* v___x_1529_; uint8_t v_isShared_1530_; uint8_t v_isSharedCheck_1588_; 
lean_inc(v_r_1518_);
lean_inc(v_v_1516_);
lean_inc(v_k_1515_);
lean_inc(v_size_1514_);
v_isSharedCheck_1588_ = !lean_is_exclusive(v___x_1512_);
if (v_isSharedCheck_1588_ == 0)
{
lean_object* v_unused_1589_; lean_object* v_unused_1590_; lean_object* v_unused_1591_; lean_object* v_unused_1592_; lean_object* v_unused_1593_; 
v_unused_1589_ = lean_ctor_get(v___x_1512_, 4);
lean_dec(v_unused_1589_);
v_unused_1590_ = lean_ctor_get(v___x_1512_, 3);
lean_dec(v_unused_1590_);
v_unused_1591_ = lean_ctor_get(v___x_1512_, 2);
lean_dec(v_unused_1591_);
v_unused_1592_ = lean_ctor_get(v___x_1512_, 1);
lean_dec(v_unused_1592_);
v_unused_1593_ = lean_ctor_get(v___x_1512_, 0);
lean_dec(v_unused_1593_);
v___x_1529_ = v___x_1512_;
v_isShared_1530_ = v_isSharedCheck_1588_;
goto v_resetjp_1528_;
}
else
{
lean_dec(v___x_1512_);
v___x_1529_ = lean_box(0);
v_isShared_1530_ = v_isSharedCheck_1588_;
goto v_resetjp_1528_;
}
v_resetjp_1528_:
{
if (!lean_is_scalar(v_l_1517_))
{
if (!lean_is_scalar(v_r_1518_))
{
lean_object* v_size_1531_; lean_object* v_k_1532_; lean_object* v_v_1533_; lean_object* v_l_1534_; lean_object* v_r_1535_; lean_object* v_size_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; uint8_t v___x_1539_; 
v_size_1531_ = lean_ctor_get(v_l_1517_, 0);
v_k_1532_ = lean_ctor_get(v_l_1517_, 1);
v_v_1533_ = lean_ctor_get(v_l_1517_, 2);
v_l_1534_ = lean_ctor_get(v_l_1517_, 3);
v_r_1535_ = lean_ctor_get(v_l_1517_, 4);
v_size_1536_ = lean_ctor_get(v_r_1518_, 0);
v___x_1537_ = lean_unsigned_to_nat(2u);
v___x_1538_ = lean_nat_mul(v___x_1537_, v_size_1536_);
v___x_1539_ = lean_nat_dec_lt(v_size_1531_, v___x_1538_);
lean_dec(v___x_1538_);
if (v___x_1539_ == 0)
{
lean_object* v___x_1541_; uint8_t v_isShared_1542_; uint8_t v_isSharedCheck_1568_; 
lean_inc(v_r_1535_);
lean_inc(v_l_1534_);
lean_inc(v_v_1533_);
lean_inc(v_k_1532_);
v_isSharedCheck_1568_ = !lean_is_exclusive(v_l_1517_);
if (v_isSharedCheck_1568_ == 0)
{
lean_object* v_unused_1569_; lean_object* v_unused_1570_; lean_object* v_unused_1571_; lean_object* v_unused_1572_; lean_object* v_unused_1573_; 
v_unused_1569_ = lean_ctor_get(v_l_1517_, 4);
lean_dec(v_unused_1569_);
v_unused_1570_ = lean_ctor_get(v_l_1517_, 3);
lean_dec(v_unused_1570_);
v_unused_1571_ = lean_ctor_get(v_l_1517_, 2);
lean_dec(v_unused_1571_);
v_unused_1572_ = lean_ctor_get(v_l_1517_, 1);
lean_dec(v_unused_1572_);
v_unused_1573_ = lean_ctor_get(v_l_1517_, 0);
lean_dec(v_unused_1573_);
v___x_1541_ = v_l_1517_;
v_isShared_1542_ = v_isSharedCheck_1568_;
goto v_resetjp_1540_;
}
else
{
lean_dec(v_l_1517_);
v___x_1541_ = lean_box(0);
v_isShared_1542_ = v_isSharedCheck_1568_;
goto v_resetjp_1540_;
}
v_resetjp_1540_:
{
lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___y_1547_; lean_object* v___y_1548_; lean_object* v___y_1549_; lean_object* v___y_1558_; 
v___x_1543_ = lean_unsigned_to_nat(1u);
v___x_1544_ = lean_nat_add(v___x_1543_, v_size_1513_);
v___x_1545_ = lean_nat_add(v___x_1544_, v_size_1514_);
lean_dec(v_size_1514_);
if (!lean_is_scalar(v_l_1534_))
{
lean_object* v_size_1566_; 
v_size_1566_ = lean_ctor_get(v_l_1534_, 0);
lean_inc(v_size_1566_);
v___y_1558_ = v_size_1566_;
goto v___jp_1557_;
}
else
{
lean_object* v___x_1567_; 
v___x_1567_ = lean_unsigned_to_nat(0u);
v___y_1558_ = v___x_1567_;
goto v___jp_1557_;
}
v___jp_1546_:
{
lean_object* v___x_1550_; lean_object* v___x_1552_; 
v___x_1550_ = lean_nat_add(v___y_1547_, v___y_1549_);
lean_dec(v___y_1549_);
lean_dec(v___y_1547_);
if (v_isShared_1542_ == 0)
{
lean_ctor_set(v___x_1541_, 4, v_r_1518_);
lean_ctor_set(v___x_1541_, 3, v_r_1535_);
lean_ctor_set(v___x_1541_, 2, v_v_1516_);
lean_ctor_set(v___x_1541_, 1, v_k_1515_);
lean_ctor_set(v___x_1541_, 0, v___x_1550_);
v___x_1552_ = v___x_1541_;
goto v_reusejp_1551_;
}
else
{
lean_object* v_reuseFailAlloc_1556_; 
v_reuseFailAlloc_1556_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1556_, 0, v___x_1550_);
lean_ctor_set(v_reuseFailAlloc_1556_, 1, v_k_1515_);
lean_ctor_set(v_reuseFailAlloc_1556_, 2, v_v_1516_);
lean_ctor_set(v_reuseFailAlloc_1556_, 3, v_r_1535_);
lean_ctor_set(v_reuseFailAlloc_1556_, 4, v_r_1518_);
v___x_1552_ = v_reuseFailAlloc_1556_;
goto v_reusejp_1551_;
}
v_reusejp_1551_:
{
lean_object* v___x_1554_; 
if (v_isShared_1530_ == 0)
{
lean_ctor_set(v___x_1529_, 4, v___x_1552_);
lean_ctor_set(v___x_1529_, 3, v___y_1548_);
lean_ctor_set(v___x_1529_, 2, v_v_1533_);
lean_ctor_set(v___x_1529_, 1, v_k_1532_);
lean_ctor_set(v___x_1529_, 0, v___x_1545_);
v___x_1554_ = v___x_1529_;
goto v_reusejp_1553_;
}
else
{
lean_object* v_reuseFailAlloc_1555_; 
v_reuseFailAlloc_1555_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1555_, 0, v___x_1545_);
lean_ctor_set(v_reuseFailAlloc_1555_, 1, v_k_1532_);
lean_ctor_set(v_reuseFailAlloc_1555_, 2, v_v_1533_);
lean_ctor_set(v_reuseFailAlloc_1555_, 3, v___y_1548_);
lean_ctor_set(v_reuseFailAlloc_1555_, 4, v___x_1552_);
v___x_1554_ = v_reuseFailAlloc_1555_;
goto v_reusejp_1553_;
}
v_reusejp_1553_:
{
return v___x_1554_;
}
}
}
v___jp_1557_:
{
lean_object* v___x_1559_; lean_object* v___x_1561_; 
v___x_1559_ = lean_nat_add(v___x_1544_, v___y_1558_);
lean_dec(v___y_1558_);
lean_dec(v___x_1544_);
if (v_isShared_1341_ == 0)
{
lean_ctor_set(v___x_1340_, 4, v_l_1534_);
lean_ctor_set(v___x_1340_, 0, v___x_1559_);
v___x_1561_ = v___x_1340_;
goto v_reusejp_1560_;
}
else
{
lean_object* v_reuseFailAlloc_1565_; 
v_reuseFailAlloc_1565_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1565_, 0, v___x_1559_);
lean_ctor_set(v_reuseFailAlloc_1565_, 1, v_k_1335_);
lean_ctor_set(v_reuseFailAlloc_1565_, 2, v_v_1336_);
lean_ctor_set(v_reuseFailAlloc_1565_, 3, v_l_1337_);
lean_ctor_set(v_reuseFailAlloc_1565_, 4, v_l_1534_);
v___x_1561_ = v_reuseFailAlloc_1565_;
goto v_reusejp_1560_;
}
v_reusejp_1560_:
{
lean_object* v___x_1562_; 
v___x_1562_ = lean_nat_add(v___x_1543_, v_size_1536_);
if (!lean_is_scalar(v_r_1535_))
{
lean_object* v_size_1563_; 
v_size_1563_ = lean_ctor_get(v_r_1535_, 0);
lean_inc(v_size_1563_);
v___y_1547_ = v___x_1562_;
v___y_1548_ = v___x_1561_;
v___y_1549_ = v_size_1563_;
goto v___jp_1546_;
}
else
{
lean_object* v___x_1564_; 
v___x_1564_ = lean_unsigned_to_nat(0u);
v___y_1547_ = v___x_1562_;
v___y_1548_ = v___x_1561_;
v___y_1549_ = v___x_1564_;
goto v___jp_1546_;
}
}
}
}
}
else
{
lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1579_; 
v___x_1574_ = lean_unsigned_to_nat(1u);
v___x_1575_ = lean_nat_add(v___x_1574_, v_size_1513_);
v___x_1576_ = lean_nat_add(v___x_1575_, v_size_1514_);
lean_dec(v_size_1514_);
v___x_1577_ = lean_nat_add(v___x_1575_, v_size_1531_);
lean_dec(v___x_1575_);
if (v_isShared_1530_ == 0)
{
lean_ctor_set(v___x_1529_, 4, v_l_1517_);
lean_ctor_set(v___x_1529_, 3, v_l_1337_);
lean_ctor_set(v___x_1529_, 2, v_v_1336_);
lean_ctor_set(v___x_1529_, 1, v_k_1335_);
lean_ctor_set(v___x_1529_, 0, v___x_1577_);
v___x_1579_ = v___x_1529_;
goto v_reusejp_1578_;
}
else
{
lean_object* v_reuseFailAlloc_1583_; 
v_reuseFailAlloc_1583_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1583_, 0, v___x_1577_);
lean_ctor_set(v_reuseFailAlloc_1583_, 1, v_k_1335_);
lean_ctor_set(v_reuseFailAlloc_1583_, 2, v_v_1336_);
lean_ctor_set(v_reuseFailAlloc_1583_, 3, v_l_1337_);
lean_ctor_set(v_reuseFailAlloc_1583_, 4, v_l_1517_);
v___x_1579_ = v_reuseFailAlloc_1583_;
goto v_reusejp_1578_;
}
v_reusejp_1578_:
{
lean_object* v___x_1581_; 
if (v_isShared_1341_ == 0)
{
lean_ctor_set(v___x_1340_, 4, v_r_1518_);
lean_ctor_set(v___x_1340_, 3, v___x_1579_);
lean_ctor_set(v___x_1340_, 2, v_v_1516_);
lean_ctor_set(v___x_1340_, 1, v_k_1515_);
lean_ctor_set(v___x_1340_, 0, v___x_1576_);
v___x_1581_ = v___x_1340_;
goto v_reusejp_1580_;
}
else
{
lean_object* v_reuseFailAlloc_1582_; 
v_reuseFailAlloc_1582_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1582_, 0, v___x_1576_);
lean_ctor_set(v_reuseFailAlloc_1582_, 1, v_k_1515_);
lean_ctor_set(v_reuseFailAlloc_1582_, 2, v_v_1516_);
lean_ctor_set(v_reuseFailAlloc_1582_, 3, v___x_1579_);
lean_ctor_set(v_reuseFailAlloc_1582_, 4, v_r_1518_);
v___x_1581_ = v_reuseFailAlloc_1582_;
goto v_reusejp_1580_;
}
v_reusejp_1580_:
{
return v___x_1581_;
}
}
}
}
else
{
lean_object* v___x_1584_; lean_object* v___x_1585_; 
lean_dec_ref_known(v_l_1517_, 5);
lean_del_object(v___x_1529_);
lean_dec(v_v_1516_);
lean_dec(v_k_1515_);
lean_dec(v_size_1514_);
lean_dec_ref_known(v_l_1337_, 5);
lean_del_object(v___x_1340_);
lean_dec(v_v_1336_);
lean_dec(v_k_1335_);
v___x_1584_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__7, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__7_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__7);
v___x_1585_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0_spec__0___redArg(v___x_1584_);
return v___x_1585_;
}
}
else
{
lean_object* v___x_1586_; lean_object* v___x_1587_; 
lean_del_object(v___x_1529_);
lean_dec(v_r_1518_);
lean_dec(v_v_1516_);
lean_dec(v_k_1515_);
lean_dec(v_size_1514_);
lean_dec_ref_known(v_l_1337_, 5);
lean_del_object(v___x_1340_);
lean_dec(v_v_1336_);
lean_dec(v_k_1335_);
v___x_1586_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__8, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__8);
v___x_1587_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0_spec__0___redArg(v___x_1586_);
return v___x_1587_;
}
}
}
}
else
{
lean_object* v_size_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1598_; 
v_size_1594_ = lean_ctor_get(v_l_1337_, 0);
v___x_1595_ = lean_unsigned_to_nat(1u);
v___x_1596_ = lean_nat_add(v___x_1595_, v_size_1594_);
if (v_isShared_1341_ == 0)
{
lean_ctor_set(v___x_1340_, 4, v___x_1512_);
lean_ctor_set(v___x_1340_, 0, v___x_1596_);
v___x_1598_ = v___x_1340_;
goto v_reusejp_1597_;
}
else
{
lean_object* v_reuseFailAlloc_1599_; 
v_reuseFailAlloc_1599_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1599_, 0, v___x_1596_);
lean_ctor_set(v_reuseFailAlloc_1599_, 1, v_k_1335_);
lean_ctor_set(v_reuseFailAlloc_1599_, 2, v_v_1336_);
lean_ctor_set(v_reuseFailAlloc_1599_, 3, v_l_1337_);
lean_ctor_set(v_reuseFailAlloc_1599_, 4, v___x_1512_);
v___x_1598_ = v_reuseFailAlloc_1599_;
goto v_reusejp_1597_;
}
v_reusejp_1597_:
{
return v___x_1598_;
}
}
}
else
{
if (!lean_is_scalar(v___x_1512_))
{
lean_object* v_l_1600_; 
v_l_1600_ = lean_ctor_get(v___x_1512_, 3);
lean_inc(v_l_1600_);
if (!lean_is_scalar(v_l_1600_))
{
lean_object* v_r_1601_; 
v_r_1601_ = lean_ctor_get(v___x_1512_, 4);
lean_inc(v_r_1601_);
if (!lean_is_scalar(v_r_1601_))
{
lean_object* v_size_1602_; lean_object* v_k_1603_; lean_object* v_v_1604_; lean_object* v___x_1606_; uint8_t v_isShared_1607_; uint8_t v_isSharedCheck_1618_; 
v_size_1602_ = lean_ctor_get(v___x_1512_, 0);
v_k_1603_ = lean_ctor_get(v___x_1512_, 1);
v_v_1604_ = lean_ctor_get(v___x_1512_, 2);
v_isSharedCheck_1618_ = !lean_is_exclusive(v___x_1512_);
if (v_isSharedCheck_1618_ == 0)
{
lean_object* v_unused_1619_; lean_object* v_unused_1620_; 
v_unused_1619_ = lean_ctor_get(v___x_1512_, 4);
lean_dec(v_unused_1619_);
v_unused_1620_ = lean_ctor_get(v___x_1512_, 3);
lean_dec(v_unused_1620_);
v___x_1606_ = v___x_1512_;
v_isShared_1607_ = v_isSharedCheck_1618_;
goto v_resetjp_1605_;
}
else
{
lean_inc(v_v_1604_);
lean_inc(v_k_1603_);
lean_inc(v_size_1602_);
lean_dec(v___x_1512_);
v___x_1606_ = lean_box(0);
v_isShared_1607_ = v_isSharedCheck_1618_;
goto v_resetjp_1605_;
}
v_resetjp_1605_:
{
lean_object* v_size_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1613_; 
v_size_1608_ = lean_ctor_get(v_l_1600_, 0);
v___x_1609_ = lean_unsigned_to_nat(1u);
v___x_1610_ = lean_nat_add(v___x_1609_, v_size_1602_);
lean_dec(v_size_1602_);
v___x_1611_ = lean_nat_add(v___x_1609_, v_size_1608_);
if (v_isShared_1607_ == 0)
{
lean_ctor_set(v___x_1606_, 4, v_l_1600_);
lean_ctor_set(v___x_1606_, 3, v_l_1337_);
lean_ctor_set(v___x_1606_, 2, v_v_1336_);
lean_ctor_set(v___x_1606_, 1, v_k_1335_);
lean_ctor_set(v___x_1606_, 0, v___x_1611_);
v___x_1613_ = v___x_1606_;
goto v_reusejp_1612_;
}
else
{
lean_object* v_reuseFailAlloc_1617_; 
v_reuseFailAlloc_1617_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1617_, 0, v___x_1611_);
lean_ctor_set(v_reuseFailAlloc_1617_, 1, v_k_1335_);
lean_ctor_set(v_reuseFailAlloc_1617_, 2, v_v_1336_);
lean_ctor_set(v_reuseFailAlloc_1617_, 3, v_l_1337_);
lean_ctor_set(v_reuseFailAlloc_1617_, 4, v_l_1600_);
v___x_1613_ = v_reuseFailAlloc_1617_;
goto v_reusejp_1612_;
}
v_reusejp_1612_:
{
lean_object* v___x_1615_; 
if (v_isShared_1341_ == 0)
{
lean_ctor_set(v___x_1340_, 4, v_r_1601_);
lean_ctor_set(v___x_1340_, 3, v___x_1613_);
lean_ctor_set(v___x_1340_, 2, v_v_1604_);
lean_ctor_set(v___x_1340_, 1, v_k_1603_);
lean_ctor_set(v___x_1340_, 0, v___x_1610_);
v___x_1615_ = v___x_1340_;
goto v_reusejp_1614_;
}
else
{
lean_object* v_reuseFailAlloc_1616_; 
v_reuseFailAlloc_1616_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1616_, 0, v___x_1610_);
lean_ctor_set(v_reuseFailAlloc_1616_, 1, v_k_1603_);
lean_ctor_set(v_reuseFailAlloc_1616_, 2, v_v_1604_);
lean_ctor_set(v_reuseFailAlloc_1616_, 3, v___x_1613_);
lean_ctor_set(v_reuseFailAlloc_1616_, 4, v_r_1601_);
v___x_1615_ = v_reuseFailAlloc_1616_;
goto v_reusejp_1614_;
}
v_reusejp_1614_:
{
return v___x_1615_;
}
}
}
}
else
{
lean_object* v_k_1621_; lean_object* v_v_1622_; lean_object* v___x_1624_; uint8_t v_isShared_1625_; uint8_t v_isSharedCheck_1646_; 
v_k_1621_ = lean_ctor_get(v___x_1512_, 1);
v_v_1622_ = lean_ctor_get(v___x_1512_, 2);
v_isSharedCheck_1646_ = !lean_is_exclusive(v___x_1512_);
if (v_isSharedCheck_1646_ == 0)
{
lean_object* v_unused_1647_; lean_object* v_unused_1648_; lean_object* v_unused_1649_; 
v_unused_1647_ = lean_ctor_get(v___x_1512_, 4);
lean_dec(v_unused_1647_);
v_unused_1648_ = lean_ctor_get(v___x_1512_, 3);
lean_dec(v_unused_1648_);
v_unused_1649_ = lean_ctor_get(v___x_1512_, 0);
lean_dec(v_unused_1649_);
v___x_1624_ = v___x_1512_;
v_isShared_1625_ = v_isSharedCheck_1646_;
goto v_resetjp_1623_;
}
else
{
lean_inc(v_v_1622_);
lean_inc(v_k_1621_);
lean_dec(v___x_1512_);
v___x_1624_ = lean_box(0);
v_isShared_1625_ = v_isSharedCheck_1646_;
goto v_resetjp_1623_;
}
v_resetjp_1623_:
{
lean_object* v_k_1626_; lean_object* v_v_1627_; lean_object* v___x_1629_; uint8_t v_isShared_1630_; uint8_t v_isSharedCheck_1642_; 
v_k_1626_ = lean_ctor_get(v_l_1600_, 1);
v_v_1627_ = lean_ctor_get(v_l_1600_, 2);
v_isSharedCheck_1642_ = !lean_is_exclusive(v_l_1600_);
if (v_isSharedCheck_1642_ == 0)
{
lean_object* v_unused_1643_; lean_object* v_unused_1644_; lean_object* v_unused_1645_; 
v_unused_1643_ = lean_ctor_get(v_l_1600_, 4);
lean_dec(v_unused_1643_);
v_unused_1644_ = lean_ctor_get(v_l_1600_, 3);
lean_dec(v_unused_1644_);
v_unused_1645_ = lean_ctor_get(v_l_1600_, 0);
lean_dec(v_unused_1645_);
v___x_1629_ = v_l_1600_;
v_isShared_1630_ = v_isSharedCheck_1642_;
goto v_resetjp_1628_;
}
else
{
lean_inc(v_v_1627_);
lean_inc(v_k_1626_);
lean_dec(v_l_1600_);
v___x_1629_ = lean_box(0);
v_isShared_1630_ = v_isSharedCheck_1642_;
goto v_resetjp_1628_;
}
v_resetjp_1628_:
{
lean_object* v___x_1631_; lean_object* v___x_1632_; lean_object* v___x_1634_; 
v___x_1631_ = lean_unsigned_to_nat(3u);
v___x_1632_ = lean_unsigned_to_nat(1u);
if (v_isShared_1630_ == 0)
{
lean_ctor_set(v___x_1629_, 4, v_r_1601_);
lean_ctor_set(v___x_1629_, 3, v_r_1601_);
lean_ctor_set(v___x_1629_, 2, v_v_1336_);
lean_ctor_set(v___x_1629_, 1, v_k_1335_);
lean_ctor_set(v___x_1629_, 0, v___x_1632_);
v___x_1634_ = v___x_1629_;
goto v_reusejp_1633_;
}
else
{
lean_object* v_reuseFailAlloc_1641_; 
v_reuseFailAlloc_1641_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1641_, 0, v___x_1632_);
lean_ctor_set(v_reuseFailAlloc_1641_, 1, v_k_1335_);
lean_ctor_set(v_reuseFailAlloc_1641_, 2, v_v_1336_);
lean_ctor_set(v_reuseFailAlloc_1641_, 3, v_r_1601_);
lean_ctor_set(v_reuseFailAlloc_1641_, 4, v_r_1601_);
v___x_1634_ = v_reuseFailAlloc_1641_;
goto v_reusejp_1633_;
}
v_reusejp_1633_:
{
lean_object* v___x_1636_; 
if (v_isShared_1625_ == 0)
{
lean_ctor_set(v___x_1624_, 3, v_r_1601_);
lean_ctor_set(v___x_1624_, 0, v___x_1632_);
v___x_1636_ = v___x_1624_;
goto v_reusejp_1635_;
}
else
{
lean_object* v_reuseFailAlloc_1640_; 
v_reuseFailAlloc_1640_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1640_, 0, v___x_1632_);
lean_ctor_set(v_reuseFailAlloc_1640_, 1, v_k_1621_);
lean_ctor_set(v_reuseFailAlloc_1640_, 2, v_v_1622_);
lean_ctor_set(v_reuseFailAlloc_1640_, 3, v_r_1601_);
lean_ctor_set(v_reuseFailAlloc_1640_, 4, v_r_1601_);
v___x_1636_ = v_reuseFailAlloc_1640_;
goto v_reusejp_1635_;
}
v_reusejp_1635_:
{
lean_object* v___x_1638_; 
if (v_isShared_1341_ == 0)
{
lean_ctor_set(v___x_1340_, 4, v___x_1636_);
lean_ctor_set(v___x_1340_, 3, v___x_1634_);
lean_ctor_set(v___x_1340_, 2, v_v_1627_);
lean_ctor_set(v___x_1340_, 1, v_k_1626_);
lean_ctor_set(v___x_1340_, 0, v___x_1631_);
v___x_1638_ = v___x_1340_;
goto v_reusejp_1637_;
}
else
{
lean_object* v_reuseFailAlloc_1639_; 
v_reuseFailAlloc_1639_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1639_, 0, v___x_1631_);
lean_ctor_set(v_reuseFailAlloc_1639_, 1, v_k_1626_);
lean_ctor_set(v_reuseFailAlloc_1639_, 2, v_v_1627_);
lean_ctor_set(v_reuseFailAlloc_1639_, 3, v___x_1634_);
lean_ctor_set(v_reuseFailAlloc_1639_, 4, v___x_1636_);
v___x_1638_ = v_reuseFailAlloc_1639_;
goto v_reusejp_1637_;
}
v_reusejp_1637_:
{
return v___x_1638_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_1650_; 
v_r_1650_ = lean_ctor_get(v___x_1512_, 4);
lean_inc(v_r_1650_);
if (!lean_is_scalar(v_r_1650_))
{
lean_object* v_k_1651_; lean_object* v_v_1652_; lean_object* v___x_1654_; uint8_t v_isShared_1655_; uint8_t v_isSharedCheck_1664_; 
v_k_1651_ = lean_ctor_get(v___x_1512_, 1);
v_v_1652_ = lean_ctor_get(v___x_1512_, 2);
v_isSharedCheck_1664_ = !lean_is_exclusive(v___x_1512_);
if (v_isSharedCheck_1664_ == 0)
{
lean_object* v_unused_1665_; lean_object* v_unused_1666_; lean_object* v_unused_1667_; 
v_unused_1665_ = lean_ctor_get(v___x_1512_, 4);
lean_dec(v_unused_1665_);
v_unused_1666_ = lean_ctor_get(v___x_1512_, 3);
lean_dec(v_unused_1666_);
v_unused_1667_ = lean_ctor_get(v___x_1512_, 0);
lean_dec(v_unused_1667_);
v___x_1654_ = v___x_1512_;
v_isShared_1655_ = v_isSharedCheck_1664_;
goto v_resetjp_1653_;
}
else
{
lean_inc(v_v_1652_);
lean_inc(v_k_1651_);
lean_dec(v___x_1512_);
v___x_1654_ = lean_box(0);
v_isShared_1655_ = v_isSharedCheck_1664_;
goto v_resetjp_1653_;
}
v_resetjp_1653_:
{
lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1659_; 
v___x_1656_ = lean_unsigned_to_nat(3u);
v___x_1657_ = lean_unsigned_to_nat(1u);
if (v_isShared_1655_ == 0)
{
lean_ctor_set(v___x_1654_, 4, v_l_1600_);
lean_ctor_set(v___x_1654_, 2, v_v_1336_);
lean_ctor_set(v___x_1654_, 1, v_k_1335_);
lean_ctor_set(v___x_1654_, 0, v___x_1657_);
v___x_1659_ = v___x_1654_;
goto v_reusejp_1658_;
}
else
{
lean_object* v_reuseFailAlloc_1663_; 
v_reuseFailAlloc_1663_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1663_, 0, v___x_1657_);
lean_ctor_set(v_reuseFailAlloc_1663_, 1, v_k_1335_);
lean_ctor_set(v_reuseFailAlloc_1663_, 2, v_v_1336_);
lean_ctor_set(v_reuseFailAlloc_1663_, 3, v_l_1600_);
lean_ctor_set(v_reuseFailAlloc_1663_, 4, v_l_1600_);
v___x_1659_ = v_reuseFailAlloc_1663_;
goto v_reusejp_1658_;
}
v_reusejp_1658_:
{
lean_object* v___x_1661_; 
if (v_isShared_1341_ == 0)
{
lean_ctor_set(v___x_1340_, 4, v_r_1650_);
lean_ctor_set(v___x_1340_, 3, v___x_1659_);
lean_ctor_set(v___x_1340_, 2, v_v_1652_);
lean_ctor_set(v___x_1340_, 1, v_k_1651_);
lean_ctor_set(v___x_1340_, 0, v___x_1656_);
v___x_1661_ = v___x_1340_;
goto v_reusejp_1660_;
}
else
{
lean_object* v_reuseFailAlloc_1662_; 
v_reuseFailAlloc_1662_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1662_, 0, v___x_1656_);
lean_ctor_set(v_reuseFailAlloc_1662_, 1, v_k_1651_);
lean_ctor_set(v_reuseFailAlloc_1662_, 2, v_v_1652_);
lean_ctor_set(v_reuseFailAlloc_1662_, 3, v___x_1659_);
lean_ctor_set(v_reuseFailAlloc_1662_, 4, v_r_1650_);
v___x_1661_ = v_reuseFailAlloc_1662_;
goto v_reusejp_1660_;
}
v_reusejp_1660_:
{
return v___x_1661_;
}
}
}
}
else
{
lean_object* v___x_1668_; lean_object* v___x_1670_; 
v___x_1668_ = lean_unsigned_to_nat(2u);
if (v_isShared_1341_ == 0)
{
lean_ctor_set(v___x_1340_, 4, v___x_1512_);
lean_ctor_set(v___x_1340_, 3, v_r_1650_);
lean_ctor_set(v___x_1340_, 0, v___x_1668_);
v___x_1670_ = v___x_1340_;
goto v_reusejp_1669_;
}
else
{
lean_object* v_reuseFailAlloc_1671_; 
v_reuseFailAlloc_1671_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1671_, 0, v___x_1668_);
lean_ctor_set(v_reuseFailAlloc_1671_, 1, v_k_1335_);
lean_ctor_set(v_reuseFailAlloc_1671_, 2, v_v_1336_);
lean_ctor_set(v_reuseFailAlloc_1671_, 3, v_r_1650_);
lean_ctor_set(v_reuseFailAlloc_1671_, 4, v___x_1512_);
v___x_1670_ = v_reuseFailAlloc_1671_;
goto v_reusejp_1669_;
}
v_reusejp_1669_:
{
return v___x_1670_;
}
}
}
}
else
{
lean_object* v___x_1672_; lean_object* v___x_1674_; 
v___x_1672_ = lean_unsigned_to_nat(1u);
if (v_isShared_1341_ == 0)
{
lean_ctor_set(v___x_1340_, 4, v___x_1512_);
lean_ctor_set(v___x_1340_, 3, v___x_1512_);
lean_ctor_set(v___x_1340_, 0, v___x_1672_);
v___x_1674_ = v___x_1340_;
goto v_reusejp_1673_;
}
else
{
lean_object* v_reuseFailAlloc_1675_; 
v_reuseFailAlloc_1675_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1675_, 0, v___x_1672_);
lean_ctor_set(v_reuseFailAlloc_1675_, 1, v_k_1335_);
lean_ctor_set(v_reuseFailAlloc_1675_, 2, v_v_1336_);
lean_ctor_set(v_reuseFailAlloc_1675_, 3, v___x_1512_);
lean_ctor_set(v_reuseFailAlloc_1675_, 4, v___x_1512_);
v___x_1674_ = v_reuseFailAlloc_1675_;
goto v_reusejp_1673_;
}
v_reusejp_1673_:
{
return v___x_1674_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_1677_; lean_object* v___x_1678_; 
v___x_1677_ = lean_unsigned_to_nat(1u);
v___x_1678_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1678_, 0, v___x_1677_);
lean_ctor_set(v___x_1678_, 1, v_k_1331_);
lean_ctor_set(v___x_1678_, 2, v_v_1332_);
lean_ctor_set(v___x_1678_, 3, v_t_1333_);
lean_ctor_set(v___x_1678_, 4, v_t_1333_);
return v___x_1678_;
}
}
}
static lean_object* _init_l_Lean_Json_setObjVal_x21___closed__2(void){
_start:
{
lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; 
v___x_1681_ = ((lean_object*)(l_Lean_Json_setObjVal_x21___closed__1));
v___x_1682_ = lean_unsigned_to_nat(21u);
v___x_1683_ = lean_unsigned_to_nat(292u);
v___x_1684_ = ((lean_object*)(l_Lean_Json_setObjVal_x21___closed__0));
v___x_1685_ = ((lean_object*)(l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21___closed__0));
v___x_1686_ = l_mkPanicMessageWithDecl(v___x_1685_, v___x_1684_, v___x_1683_, v___x_1682_, v___x_1681_);
return v___x_1686_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_setObjVal_x21(lean_object* v_x_1687_, lean_object* v_x_1688_, lean_object* v_x_1689_){
_start:
{
if (lean_obj_tag(v_x_1687_) == 5)
{
lean_object* v_kvPairs_1690_; lean_object* v___x_1692_; uint8_t v_isShared_1693_; uint8_t v_isSharedCheck_1698_; 
v_kvPairs_1690_ = lean_ctor_get(v_x_1687_, 0);
v_isSharedCheck_1698_ = !lean_is_exclusive(v_x_1687_);
if (v_isSharedCheck_1698_ == 0)
{
v___x_1692_ = v_x_1687_;
v_isShared_1693_ = v_isSharedCheck_1698_;
goto v_resetjp_1691_;
}
else
{
lean_inc(v_kvPairs_1690_);
lean_dec(v_x_1687_);
v___x_1692_ = lean_box(0);
v_isShared_1693_ = v_isSharedCheck_1698_;
goto v_resetjp_1691_;
}
v_resetjp_1691_:
{
lean_object* v___x_1694_; lean_object* v___x_1696_; 
v___x_1694_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg(v_x_1688_, v_x_1689_, v_kvPairs_1690_);
if (v_isShared_1693_ == 0)
{
lean_ctor_set(v___x_1692_, 0, v___x_1694_);
v___x_1696_ = v___x_1692_;
goto v_reusejp_1695_;
}
else
{
lean_object* v_reuseFailAlloc_1697_; 
v_reuseFailAlloc_1697_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1697_, 0, v___x_1694_);
v___x_1696_ = v_reuseFailAlloc_1697_;
goto v_reusejp_1695_;
}
v_reusejp_1695_:
{
return v___x_1696_;
}
}
}
else
{
lean_object* v___x_1699_; lean_object* v___x_1700_; 
lean_dec(v_x_1689_);
lean_dec_ref(v_x_1688_);
lean_dec(v_x_1687_);
v___x_1699_ = lean_obj_once(&l_Lean_Json_setObjVal_x21___closed__2, &l_Lean_Json_setObjVal_x21___closed__2_once, _init_l_Lean_Json_setObjVal_x21___closed__2);
v___x_1700_ = l_panic___at___00Lean_Json_setObjVal_x21_spec__1(v___x_1699_);
return v___x_1700_;
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0_spec__0(lean_object* v_00_u03b2_1701_, lean_object* v_msg_1702_){
_start:
{
lean_object* v___x_1703_; 
v___x_1703_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0_spec__0___redArg(v_msg_1702_);
return v___x_1703_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0(lean_object* v_00_u03b2_1704_, lean_object* v_k_1705_, lean_object* v_v_1706_, lean_object* v_t_1707_){
_start:
{
lean_object* v___x_1708_; 
v___x_1708_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg(v_k_1705_, v_v_1706_, v_t_1707_);
return v___x_1708_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Json_mergeObj_spec__0_spec__0(lean_object* v_init_1709_, lean_object* v_x_1710_){
_start:
{
if (!lean_is_scalar(v_x_1710_))
{
lean_object* v_k_1711_; lean_object* v_v_1712_; lean_object* v_l_1713_; lean_object* v_r_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; 
v_k_1711_ = lean_ctor_get(v_x_1710_, 1);
lean_inc(v_k_1711_);
v_v_1712_ = lean_ctor_get(v_x_1710_, 2);
lean_inc(v_v_1712_);
v_l_1713_ = lean_ctor_get(v_x_1710_, 3);
lean_inc(v_l_1713_);
v_r_1714_ = lean_ctor_get(v_x_1710_, 4);
lean_inc(v_r_1714_);
lean_dec_ref_known(v_x_1710_, 5);
v___x_1715_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Json_mergeObj_spec__0_spec__0(v_init_1709_, v_l_1713_);
v___x_1716_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg(v_k_1711_, v_v_1712_, v___x_1715_);
v_init_1709_ = v___x_1716_;
v_x_1710_ = v_r_1714_;
goto _start;
}
else
{
return v_init_1709_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_mergeObj(lean_object* v_x_1718_, lean_object* v_x_1719_){
_start:
{
if (lean_obj_tag(v_x_1718_) == 5)
{
if (lean_obj_tag(v_x_1719_) == 5)
{
lean_object* v_kvPairs_1720_; lean_object* v_kvPairs_1721_; lean_object* v___x_1723_; uint8_t v_isShared_1724_; uint8_t v_isSharedCheck_1729_; 
v_kvPairs_1720_ = lean_ctor_get(v_x_1718_, 0);
lean_inc(v_kvPairs_1720_);
lean_dec_ref_known(v_x_1718_, 1);
v_kvPairs_1721_ = lean_ctor_get(v_x_1719_, 0);
v_isSharedCheck_1729_ = !lean_is_exclusive(v_x_1719_);
if (v_isSharedCheck_1729_ == 0)
{
v___x_1723_ = v_x_1719_;
v_isShared_1724_ = v_isSharedCheck_1729_;
goto v_resetjp_1722_;
}
else
{
lean_inc(v_kvPairs_1721_);
lean_dec(v_x_1719_);
v___x_1723_ = lean_box(0);
v_isShared_1724_ = v_isSharedCheck_1729_;
goto v_resetjp_1722_;
}
v_resetjp_1722_:
{
lean_object* v___x_1725_; lean_object* v___x_1727_; 
v___x_1725_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Json_mergeObj_spec__0_spec__0(v_kvPairs_1720_, v_kvPairs_1721_);
if (v_isShared_1724_ == 0)
{
lean_ctor_set(v___x_1723_, 0, v___x_1725_);
v___x_1727_ = v___x_1723_;
goto v_reusejp_1726_;
}
else
{
lean_object* v_reuseFailAlloc_1728_; 
v_reuseFailAlloc_1728_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1728_, 0, v___x_1725_);
v___x_1727_ = v_reuseFailAlloc_1728_;
goto v_reusejp_1726_;
}
v_reusejp_1726_:
{
return v___x_1727_;
}
}
}
else
{
lean_dec_ref_known(v_x_1718_, 1);
return v_x_1719_;
}
}
else
{
lean_dec(v_x_1718_);
return v_x_1719_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Json_mergeObj_spec__0(lean_object* v_init_1730_, lean_object* v_t_1731_){
_start:
{
lean_object* v___x_1732_; 
v___x_1732_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Json_mergeObj_spec__0_spec__0(v_init_1730_, v_t_1731_);
return v___x_1732_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_ctorIdx___impl(lean_object* v_x_1733_){
_start:
{
lean_object* v___x_1734_; 
v___x_1734_ = lean_obj_tag_nat(v_x_1733_);
return v___x_1734_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_ctorIdx___impl___boxed(lean_object* v_x_1735_){
_start:
{
lean_object* v_res_1736_; 
v_res_1736_ = l_Lean_Json_Structured_ctorIdx___impl(v_x_1735_);
lean_dec_ref(v_x_1735_);
return v_res_1736_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_ctorElim___redArg(lean_object* v_t_1737_, lean_object* v_k_1738_){
_start:
{
if (lean_ptr_tag(v_t_1737_) == 0)
{
lean_object* v_elems_1739_; lean_object* v___x_1740_; 
v_elems_1739_ = lean_ctor_get(v_t_1737_, 0);
lean_inc_ref(v_elems_1739_);
lean_dec_ref_known(v_t_1737_, 1);
v___x_1740_ = lean_apply_1(v_k_1738_, v_elems_1739_);
return v___x_1740_;
}
else
{
lean_object* v_kvPairs_1741_; lean_object* v___x_1742_; 
v_kvPairs_1741_ = lean_ctor_get(v_t_1737_, 0);
lean_inc(v_kvPairs_1741_);
lean_dec_ref_known(v_t_1737_, 1);
v___x_1742_ = lean_apply_1(v_k_1738_, v_kvPairs_1741_);
return v___x_1742_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_ctorElim(lean_object* v_motive_1743_, lean_object* v_ctorIdx_1744_, lean_object* v_t_1745_, lean_object* v_h_1746_, lean_object* v_k_1747_){
_start:
{
lean_object* v___x_1748_; 
v___x_1748_ = l_Lean_Json_Structured_ctorElim___redArg(v_t_1745_, v_k_1747_);
return v___x_1748_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_ctorElim___boxed(lean_object* v_motive_1749_, lean_object* v_ctorIdx_1750_, lean_object* v_t_1751_, lean_object* v_h_1752_, lean_object* v_k_1753_){
_start:
{
lean_object* v_res_1754_; 
v_res_1754_ = l_Lean_Json_Structured_ctorElim(v_motive_1749_, v_ctorIdx_1750_, v_t_1751_, v_h_1752_, v_k_1753_);
lean_dec(v_ctorIdx_1750_);
return v_res_1754_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_arr_elim___redArg(lean_object* v_t_1755_, lean_object* v_arr_1756_){
_start:
{
lean_object* v___x_1757_; 
v___x_1757_ = l_Lean_Json_Structured_ctorElim___redArg(v_t_1755_, v_arr_1756_);
return v___x_1757_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_arr_elim(lean_object* v_motive_1758_, lean_object* v_t_1759_, lean_object* v_h_1760_, lean_object* v_arr_1761_){
_start:
{
lean_object* v___x_1762_; 
v___x_1762_ = l_Lean_Json_Structured_ctorElim___redArg(v_t_1759_, v_arr_1761_);
return v___x_1762_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_obj_elim___redArg(lean_object* v_t_1763_, lean_object* v_obj_1764_){
_start:
{
lean_object* v___x_1765_; 
v___x_1765_ = l_Lean_Json_Structured_ctorElim___redArg(v_t_1763_, v_obj_1764_);
return v___x_1765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_obj_elim(lean_object* v_motive_1766_, lean_object* v_t_1767_, lean_object* v_h_1768_, lean_object* v_obj_1769_){
_start:
{
lean_object* v___x_1770_; 
v___x_1770_ = l_Lean_Json_Structured_ctorElim___redArg(v_t_1767_, v_obj_1769_);
return v___x_1770_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instCoeArrayStructured___lam__0(lean_object* v_elems_1771_){
_start:
{
lean_object* v___x_1772_; 
v___x_1772_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1772_, 0, v_elems_1771_);
return v___x_1772_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instCoeRawStringStructured___lam__0(lean_object* v_kvPairs_1775_){
_start:
{
lean_object* v___x_1776_; 
v___x_1776_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1776_, 0, v_kvPairs_1775_);
return v___x_1776_;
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
