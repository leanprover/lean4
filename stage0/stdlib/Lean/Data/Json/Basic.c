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
lean_object* v_size_845_; lean_object* v_k_846_; lean_object* v_v_847_; lean_object* v_l_848_; lean_object* v_r_849_; lean_object* v___x_851_; uint8_t v_isShared_852_; uint8_t v_isSharedCheck_1129_; 
v_size_845_ = lean_ctor_get(v_t_844_, 0);
v_k_846_ = lean_ctor_get(v_t_844_, 1);
v_v_847_ = lean_ctor_get(v_t_844_, 2);
v_l_848_ = lean_ctor_get(v_t_844_, 3);
v_r_849_ = lean_ctor_get(v_t_844_, 4);
v_isSharedCheck_1129_ = !lean_is_exclusive(v_t_844_);
if (v_isSharedCheck_1129_ == 0)
{
v___x_851_ = v_t_844_;
v_isShared_852_ = v_isSharedCheck_1129_;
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
v_isShared_852_ = v_isSharedCheck_1129_;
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
lean_object* v___x_871_; uint8_t v_isShared_872_; uint8_t v_isSharedCheck_935_; 
lean_inc(v_l_860_);
lean_inc(v_v_859_);
lean_inc(v_k_858_);
lean_inc(v_size_857_);
v_isSharedCheck_935_ = !lean_is_exclusive(v_impl_854_);
if (v_isSharedCheck_935_ == 0)
{
lean_object* v_unused_936_; lean_object* v_unused_937_; lean_object* v_unused_938_; lean_object* v_unused_939_; lean_object* v_unused_940_; 
v_unused_936_ = lean_ctor_get(v_impl_854_, 4);
lean_dec(v_unused_936_);
v_unused_937_ = lean_ctor_get(v_impl_854_, 3);
lean_dec(v_unused_937_);
v_unused_938_ = lean_ctor_get(v_impl_854_, 2);
lean_dec(v_unused_938_);
v_unused_939_ = lean_ctor_get(v_impl_854_, 1);
lean_dec(v_unused_939_);
v_unused_940_ = lean_ctor_get(v_impl_854_, 0);
lean_dec(v_unused_940_);
v___x_871_ = v_impl_854_;
v_isShared_872_ = v_isSharedCheck_935_;
goto v_resetjp_870_;
}
else
{
lean_dec(v_impl_854_);
v___x_871_ = lean_box(0);
v_isShared_872_ = v_isSharedCheck_935_;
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
lean_del_object(v___x_851_);
v___x_916_ = lean_nat_add(v___x_855_, v_size_857_);
lean_dec(v_size_857_);
v___x_917_ = lean_nat_add(v___x_916_, v_size_856_);
lean_dec(v___x_916_);
v___x_918_ = lean_nat_add(v___x_855_, v_size_856_);
v___x_919_ = lean_nat_add(v___x_918_, v_size_874_);
lean_dec(v___x_918_);
lean_inc_ref(v_r_849_);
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
lean_object* v_reuseFailAlloc_934_; 
v_reuseFailAlloc_934_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_934_, 0, v___x_919_);
lean_ctor_set(v_reuseFailAlloc_934_, 1, v_k_846_);
lean_ctor_set(v_reuseFailAlloc_934_, 2, v_v_847_);
lean_ctor_set(v_reuseFailAlloc_934_, 3, v_r_861_);
lean_ctor_set(v_reuseFailAlloc_934_, 4, v_r_849_);
v___x_921_ = v_reuseFailAlloc_934_;
goto v_reusejp_920_;
}
v_reusejp_920_:
{
lean_object* v___x_923_; uint8_t v_isShared_924_; uint8_t v_isSharedCheck_928_; 
v_isSharedCheck_928_ = !lean_is_exclusive(v_r_849_);
if (v_isSharedCheck_928_ == 0)
{
lean_object* v_unused_929_; lean_object* v_unused_930_; lean_object* v_unused_931_; lean_object* v_unused_932_; lean_object* v_unused_933_; 
v_unused_929_ = lean_ctor_get(v_r_849_, 4);
lean_dec(v_unused_929_);
v_unused_930_ = lean_ctor_get(v_r_849_, 3);
lean_dec(v_unused_930_);
v_unused_931_ = lean_ctor_get(v_r_849_, 2);
lean_dec(v_unused_931_);
v_unused_932_ = lean_ctor_get(v_r_849_, 1);
lean_dec(v_unused_932_);
v_unused_933_ = lean_ctor_get(v_r_849_, 0);
lean_dec(v_unused_933_);
v___x_923_ = v_r_849_;
v_isShared_924_ = v_isSharedCheck_928_;
goto v_resetjp_922_;
}
else
{
lean_dec(v_r_849_);
v___x_923_ = lean_box(0);
v_isShared_924_ = v_isSharedCheck_928_;
goto v_resetjp_922_;
}
v_resetjp_922_:
{
lean_object* v___x_926_; 
if (v_isShared_924_ == 0)
{
lean_ctor_set(v___x_923_, 4, v___x_921_);
lean_ctor_set(v___x_923_, 3, v_l_860_);
lean_ctor_set(v___x_923_, 2, v_v_859_);
lean_ctor_set(v___x_923_, 1, v_k_858_);
lean_ctor_set(v___x_923_, 0, v___x_917_);
v___x_926_ = v___x_923_;
goto v_reusejp_925_;
}
else
{
lean_object* v_reuseFailAlloc_927_; 
v_reuseFailAlloc_927_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_927_, 0, v___x_917_);
lean_ctor_set(v_reuseFailAlloc_927_, 1, v_k_858_);
lean_ctor_set(v_reuseFailAlloc_927_, 2, v_v_859_);
lean_ctor_set(v_reuseFailAlloc_927_, 3, v_l_860_);
lean_ctor_set(v_reuseFailAlloc_927_, 4, v___x_921_);
v___x_926_ = v_reuseFailAlloc_927_;
goto v_reusejp_925_;
}
v_reusejp_925_:
{
return v___x_926_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_941_; 
v_l_941_ = lean_ctor_get(v_impl_854_, 3);
if (!lean_is_scalar(v_l_941_))
{
lean_object* v_r_942_; lean_object* v_k_943_; lean_object* v_v_944_; lean_object* v___x_946_; uint8_t v_isShared_947_; uint8_t v_isSharedCheck_955_; 
lean_inc_ref(v_l_941_);
v_r_942_ = lean_ctor_get(v_impl_854_, 4);
v_k_943_ = lean_ctor_get(v_impl_854_, 1);
v_v_944_ = lean_ctor_get(v_impl_854_, 2);
v_isSharedCheck_955_ = !lean_is_exclusive(v_impl_854_);
if (v_isSharedCheck_955_ == 0)
{
lean_object* v_unused_956_; lean_object* v_unused_957_; 
v_unused_956_ = lean_ctor_get(v_impl_854_, 3);
lean_dec(v_unused_956_);
v_unused_957_ = lean_ctor_get(v_impl_854_, 0);
lean_dec(v_unused_957_);
v___x_946_ = v_impl_854_;
v_isShared_947_ = v_isSharedCheck_955_;
goto v_resetjp_945_;
}
else
{
lean_inc(v_r_942_);
lean_inc(v_v_944_);
lean_inc(v_k_943_);
lean_dec(v_impl_854_);
v___x_946_ = lean_box(0);
v_isShared_947_ = v_isSharedCheck_955_;
goto v_resetjp_945_;
}
v_resetjp_945_:
{
lean_object* v___x_948_; lean_object* v___x_950_; 
v___x_948_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_942_);
if (v_isShared_947_ == 0)
{
lean_ctor_set(v___x_946_, 3, v_r_942_);
lean_ctor_set(v___x_946_, 2, v_v_847_);
lean_ctor_set(v___x_946_, 1, v_k_846_);
lean_ctor_set(v___x_946_, 0, v___x_855_);
v___x_950_ = v___x_946_;
goto v_reusejp_949_;
}
else
{
lean_object* v_reuseFailAlloc_954_; 
v_reuseFailAlloc_954_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_954_, 0, v___x_855_);
lean_ctor_set(v_reuseFailAlloc_954_, 1, v_k_846_);
lean_ctor_set(v_reuseFailAlloc_954_, 2, v_v_847_);
lean_ctor_set(v_reuseFailAlloc_954_, 3, v_r_942_);
lean_ctor_set(v_reuseFailAlloc_954_, 4, v_r_942_);
v___x_950_ = v_reuseFailAlloc_954_;
goto v_reusejp_949_;
}
v_reusejp_949_:
{
lean_object* v___x_952_; 
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 4, v___x_950_);
lean_ctor_set(v___x_851_, 3, v_l_941_);
lean_ctor_set(v___x_851_, 2, v_v_944_);
lean_ctor_set(v___x_851_, 1, v_k_943_);
lean_ctor_set(v___x_851_, 0, v___x_948_);
v___x_952_ = v___x_851_;
goto v_reusejp_951_;
}
else
{
lean_object* v_reuseFailAlloc_953_; 
v_reuseFailAlloc_953_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_953_, 0, v___x_948_);
lean_ctor_set(v_reuseFailAlloc_953_, 1, v_k_943_);
lean_ctor_set(v_reuseFailAlloc_953_, 2, v_v_944_);
lean_ctor_set(v_reuseFailAlloc_953_, 3, v_l_941_);
lean_ctor_set(v_reuseFailAlloc_953_, 4, v___x_950_);
v___x_952_ = v_reuseFailAlloc_953_;
goto v_reusejp_951_;
}
v_reusejp_951_:
{
return v___x_952_;
}
}
}
}
else
{
lean_object* v_r_958_; 
v_r_958_ = lean_ctor_get(v_impl_854_, 4);
lean_inc(v_r_958_);
if (!lean_is_scalar(v_r_958_))
{
lean_object* v_k_959_; lean_object* v_v_960_; lean_object* v___x_962_; uint8_t v_isShared_963_; uint8_t v_isSharedCheck_983_; 
lean_inc(v_l_941_);
v_k_959_ = lean_ctor_get(v_impl_854_, 1);
v_v_960_ = lean_ctor_get(v_impl_854_, 2);
v_isSharedCheck_983_ = !lean_is_exclusive(v_impl_854_);
if (v_isSharedCheck_983_ == 0)
{
lean_object* v_unused_984_; lean_object* v_unused_985_; lean_object* v_unused_986_; 
v_unused_984_ = lean_ctor_get(v_impl_854_, 4);
lean_dec(v_unused_984_);
v_unused_985_ = lean_ctor_get(v_impl_854_, 3);
lean_dec(v_unused_985_);
v_unused_986_ = lean_ctor_get(v_impl_854_, 0);
lean_dec(v_unused_986_);
v___x_962_ = v_impl_854_;
v_isShared_963_ = v_isSharedCheck_983_;
goto v_resetjp_961_;
}
else
{
lean_inc(v_v_960_);
lean_inc(v_k_959_);
lean_dec(v_impl_854_);
v___x_962_ = lean_box(0);
v_isShared_963_ = v_isSharedCheck_983_;
goto v_resetjp_961_;
}
v_resetjp_961_:
{
lean_object* v_k_964_; lean_object* v_v_965_; lean_object* v___x_967_; uint8_t v_isShared_968_; uint8_t v_isSharedCheck_979_; 
v_k_964_ = lean_ctor_get(v_r_958_, 1);
v_v_965_ = lean_ctor_get(v_r_958_, 2);
v_isSharedCheck_979_ = !lean_is_exclusive(v_r_958_);
if (v_isSharedCheck_979_ == 0)
{
lean_object* v_unused_980_; lean_object* v_unused_981_; lean_object* v_unused_982_; 
v_unused_980_ = lean_ctor_get(v_r_958_, 4);
lean_dec(v_unused_980_);
v_unused_981_ = lean_ctor_get(v_r_958_, 3);
lean_dec(v_unused_981_);
v_unused_982_ = lean_ctor_get(v_r_958_, 0);
lean_dec(v_unused_982_);
v___x_967_ = v_r_958_;
v_isShared_968_ = v_isSharedCheck_979_;
goto v_resetjp_966_;
}
else
{
lean_inc(v_v_965_);
lean_inc(v_k_964_);
lean_dec(v_r_958_);
v___x_967_ = lean_box(0);
v_isShared_968_ = v_isSharedCheck_979_;
goto v_resetjp_966_;
}
v_resetjp_966_:
{
lean_object* v___x_969_; lean_object* v___x_971_; 
v___x_969_ = lean_unsigned_to_nat(3u);
if (v_isShared_968_ == 0)
{
lean_ctor_set(v___x_967_, 4, v_l_941_);
lean_ctor_set(v___x_967_, 3, v_l_941_);
lean_ctor_set(v___x_967_, 2, v_v_960_);
lean_ctor_set(v___x_967_, 1, v_k_959_);
lean_ctor_set(v___x_967_, 0, v___x_855_);
v___x_971_ = v___x_967_;
goto v_reusejp_970_;
}
else
{
lean_object* v_reuseFailAlloc_978_; 
v_reuseFailAlloc_978_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_978_, 0, v___x_855_);
lean_ctor_set(v_reuseFailAlloc_978_, 1, v_k_959_);
lean_ctor_set(v_reuseFailAlloc_978_, 2, v_v_960_);
lean_ctor_set(v_reuseFailAlloc_978_, 3, v_l_941_);
lean_ctor_set(v_reuseFailAlloc_978_, 4, v_l_941_);
v___x_971_ = v_reuseFailAlloc_978_;
goto v_reusejp_970_;
}
v_reusejp_970_:
{
lean_object* v___x_973_; 
if (v_isShared_963_ == 0)
{
lean_ctor_set(v___x_962_, 4, v_l_941_);
lean_ctor_set(v___x_962_, 2, v_v_847_);
lean_ctor_set(v___x_962_, 1, v_k_846_);
lean_ctor_set(v___x_962_, 0, v___x_855_);
v___x_973_ = v___x_962_;
goto v_reusejp_972_;
}
else
{
lean_object* v_reuseFailAlloc_977_; 
v_reuseFailAlloc_977_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_977_, 0, v___x_855_);
lean_ctor_set(v_reuseFailAlloc_977_, 1, v_k_846_);
lean_ctor_set(v_reuseFailAlloc_977_, 2, v_v_847_);
lean_ctor_set(v_reuseFailAlloc_977_, 3, v_l_941_);
lean_ctor_set(v_reuseFailAlloc_977_, 4, v_l_941_);
v___x_973_ = v_reuseFailAlloc_977_;
goto v_reusejp_972_;
}
v_reusejp_972_:
{
lean_object* v___x_975_; 
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 4, v___x_973_);
lean_ctor_set(v___x_851_, 3, v___x_971_);
lean_ctor_set(v___x_851_, 2, v_v_965_);
lean_ctor_set(v___x_851_, 1, v_k_964_);
lean_ctor_set(v___x_851_, 0, v___x_969_);
v___x_975_ = v___x_851_;
goto v_reusejp_974_;
}
else
{
lean_object* v_reuseFailAlloc_976_; 
v_reuseFailAlloc_976_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_976_, 0, v___x_969_);
lean_ctor_set(v_reuseFailAlloc_976_, 1, v_k_964_);
lean_ctor_set(v_reuseFailAlloc_976_, 2, v_v_965_);
lean_ctor_set(v_reuseFailAlloc_976_, 3, v___x_971_);
lean_ctor_set(v_reuseFailAlloc_976_, 4, v___x_973_);
v___x_975_ = v_reuseFailAlloc_976_;
goto v_reusejp_974_;
}
v_reusejp_974_:
{
return v___x_975_;
}
}
}
}
}
}
else
{
lean_object* v___x_987_; lean_object* v___x_989_; 
v___x_987_ = lean_unsigned_to_nat(2u);
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 4, v_r_958_);
lean_ctor_set(v___x_851_, 3, v_impl_854_);
lean_ctor_set(v___x_851_, 0, v___x_987_);
v___x_989_ = v___x_851_;
goto v_reusejp_988_;
}
else
{
lean_object* v_reuseFailAlloc_990_; 
v_reuseFailAlloc_990_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_990_, 0, v___x_987_);
lean_ctor_set(v_reuseFailAlloc_990_, 1, v_k_846_);
lean_ctor_set(v_reuseFailAlloc_990_, 2, v_v_847_);
lean_ctor_set(v_reuseFailAlloc_990_, 3, v_impl_854_);
lean_ctor_set(v_reuseFailAlloc_990_, 4, v_r_958_);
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
case 1:
{
lean_object* v___x_992_; 
lean_dec(v_v_847_);
lean_dec(v_k_846_);
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 2, v_v_843_);
lean_ctor_set(v___x_851_, 1, v_k_842_);
v___x_992_ = v___x_851_;
goto v_reusejp_991_;
}
else
{
lean_object* v_reuseFailAlloc_993_; 
v_reuseFailAlloc_993_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_993_, 0, v_size_845_);
lean_ctor_set(v_reuseFailAlloc_993_, 1, v_k_842_);
lean_ctor_set(v_reuseFailAlloc_993_, 2, v_v_843_);
lean_ctor_set(v_reuseFailAlloc_993_, 3, v_l_848_);
lean_ctor_set(v_reuseFailAlloc_993_, 4, v_r_849_);
v___x_992_ = v_reuseFailAlloc_993_;
goto v_reusejp_991_;
}
v_reusejp_991_:
{
return v___x_992_;
}
}
case 2:
{
lean_object* v_impl_994_; lean_object* v___x_995_; 
lean_dec(v_size_845_);
v_impl_994_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_mkObj_spec__0___redArg(v_k_842_, v_v_843_, v_r_849_);
v___x_995_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_848_))
{
lean_object* v_size_996_; lean_object* v_size_997_; lean_object* v_k_998_; lean_object* v_v_999_; lean_object* v_l_1000_; lean_object* v_r_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; uint8_t v___x_1004_; 
v_size_996_ = lean_ctor_get(v_l_848_, 0);
v_size_997_ = lean_ctor_get(v_impl_994_, 0);
v_k_998_ = lean_ctor_get(v_impl_994_, 1);
v_v_999_ = lean_ctor_get(v_impl_994_, 2);
v_l_1000_ = lean_ctor_get(v_impl_994_, 3);
lean_inc(v_l_1000_);
v_r_1001_ = lean_ctor_get(v_impl_994_, 4);
v___x_1002_ = lean_unsigned_to_nat(3u);
v___x_1003_ = lean_nat_mul(v___x_1002_, v_size_996_);
v___x_1004_ = lean_nat_dec_lt(v___x_1003_, v_size_997_);
lean_dec(v___x_1003_);
if (v___x_1004_ == 0)
{
lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1008_; 
lean_dec(v_l_1000_);
v___x_1005_ = lean_nat_add(v___x_995_, v_size_996_);
v___x_1006_ = lean_nat_add(v___x_1005_, v_size_997_);
lean_dec(v___x_1005_);
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 4, v_impl_994_);
lean_ctor_set(v___x_851_, 0, v___x_1006_);
v___x_1008_ = v___x_851_;
goto v_reusejp_1007_;
}
else
{
lean_object* v_reuseFailAlloc_1009_; 
v_reuseFailAlloc_1009_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1009_, 0, v___x_1006_);
lean_ctor_set(v_reuseFailAlloc_1009_, 1, v_k_846_);
lean_ctor_set(v_reuseFailAlloc_1009_, 2, v_v_847_);
lean_ctor_set(v_reuseFailAlloc_1009_, 3, v_l_848_);
lean_ctor_set(v_reuseFailAlloc_1009_, 4, v_impl_994_);
v___x_1008_ = v_reuseFailAlloc_1009_;
goto v_reusejp_1007_;
}
v_reusejp_1007_:
{
return v___x_1008_;
}
}
else
{
lean_object* v___x_1011_; uint8_t v_isShared_1012_; uint8_t v_isSharedCheck_1073_; 
lean_inc(v_r_1001_);
lean_inc(v_v_999_);
lean_inc(v_k_998_);
lean_inc(v_size_997_);
v_isSharedCheck_1073_ = !lean_is_exclusive(v_impl_994_);
if (v_isSharedCheck_1073_ == 0)
{
lean_object* v_unused_1074_; lean_object* v_unused_1075_; lean_object* v_unused_1076_; lean_object* v_unused_1077_; lean_object* v_unused_1078_; 
v_unused_1074_ = lean_ctor_get(v_impl_994_, 4);
lean_dec(v_unused_1074_);
v_unused_1075_ = lean_ctor_get(v_impl_994_, 3);
lean_dec(v_unused_1075_);
v_unused_1076_ = lean_ctor_get(v_impl_994_, 2);
lean_dec(v_unused_1076_);
v_unused_1077_ = lean_ctor_get(v_impl_994_, 1);
lean_dec(v_unused_1077_);
v_unused_1078_ = lean_ctor_get(v_impl_994_, 0);
lean_dec(v_unused_1078_);
v___x_1011_ = v_impl_994_;
v_isShared_1012_ = v_isSharedCheck_1073_;
goto v_resetjp_1010_;
}
else
{
lean_dec(v_impl_994_);
v___x_1011_ = lean_box(0);
v_isShared_1012_ = v_isSharedCheck_1073_;
goto v_resetjp_1010_;
}
v_resetjp_1010_:
{
lean_object* v_size_1013_; lean_object* v_k_1014_; lean_object* v_v_1015_; lean_object* v_l_1016_; lean_object* v_r_1017_; lean_object* v_size_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; uint8_t v___x_1021_; 
v_size_1013_ = lean_ctor_get(v_l_1000_, 0);
v_k_1014_ = lean_ctor_get(v_l_1000_, 1);
v_v_1015_ = lean_ctor_get(v_l_1000_, 2);
v_l_1016_ = lean_ctor_get(v_l_1000_, 3);
v_r_1017_ = lean_ctor_get(v_l_1000_, 4);
v_size_1018_ = lean_ctor_get(v_r_1001_, 0);
v___x_1019_ = lean_unsigned_to_nat(2u);
v___x_1020_ = lean_nat_mul(v___x_1019_, v_size_1018_);
v___x_1021_ = lean_nat_dec_lt(v_size_1013_, v___x_1020_);
lean_dec(v___x_1020_);
if (v___x_1021_ == 0)
{
lean_object* v___x_1023_; uint8_t v_isShared_1024_; uint8_t v_isSharedCheck_1049_; 
lean_inc(v_r_1017_);
lean_inc(v_l_1016_);
lean_inc(v_v_1015_);
lean_inc(v_k_1014_);
v_isSharedCheck_1049_ = !lean_is_exclusive(v_l_1000_);
if (v_isSharedCheck_1049_ == 0)
{
lean_object* v_unused_1050_; lean_object* v_unused_1051_; lean_object* v_unused_1052_; lean_object* v_unused_1053_; lean_object* v_unused_1054_; 
v_unused_1050_ = lean_ctor_get(v_l_1000_, 4);
lean_dec(v_unused_1050_);
v_unused_1051_ = lean_ctor_get(v_l_1000_, 3);
lean_dec(v_unused_1051_);
v_unused_1052_ = lean_ctor_get(v_l_1000_, 2);
lean_dec(v_unused_1052_);
v_unused_1053_ = lean_ctor_get(v_l_1000_, 1);
lean_dec(v_unused_1053_);
v_unused_1054_ = lean_ctor_get(v_l_1000_, 0);
lean_dec(v_unused_1054_);
v___x_1023_ = v_l_1000_;
v_isShared_1024_ = v_isSharedCheck_1049_;
goto v_resetjp_1022_;
}
else
{
lean_dec(v_l_1000_);
v___x_1023_ = lean_box(0);
v_isShared_1024_ = v_isSharedCheck_1049_;
goto v_resetjp_1022_;
}
v_resetjp_1022_:
{
lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___y_1028_; lean_object* v___y_1029_; lean_object* v___y_1030_; lean_object* v___y_1039_; 
v___x_1025_ = lean_nat_add(v___x_995_, v_size_996_);
v___x_1026_ = lean_nat_add(v___x_1025_, v_size_997_);
lean_dec(v_size_997_);
if (!lean_is_scalar(v_l_1016_))
{
lean_object* v_size_1047_; 
v_size_1047_ = lean_ctor_get(v_l_1016_, 0);
lean_inc(v_size_1047_);
v___y_1039_ = v_size_1047_;
goto v___jp_1038_;
}
else
{
lean_object* v___x_1048_; 
v___x_1048_ = lean_unsigned_to_nat(0u);
v___y_1039_ = v___x_1048_;
goto v___jp_1038_;
}
v___jp_1027_:
{
lean_object* v___x_1031_; lean_object* v___x_1033_; 
v___x_1031_ = lean_nat_add(v___y_1029_, v___y_1030_);
lean_dec(v___y_1030_);
lean_dec(v___y_1029_);
if (v_isShared_1024_ == 0)
{
lean_ctor_set(v___x_1023_, 4, v_r_1001_);
lean_ctor_set(v___x_1023_, 3, v_r_1017_);
lean_ctor_set(v___x_1023_, 2, v_v_999_);
lean_ctor_set(v___x_1023_, 1, v_k_998_);
lean_ctor_set(v___x_1023_, 0, v___x_1031_);
v___x_1033_ = v___x_1023_;
goto v_reusejp_1032_;
}
else
{
lean_object* v_reuseFailAlloc_1037_; 
v_reuseFailAlloc_1037_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1037_, 0, v___x_1031_);
lean_ctor_set(v_reuseFailAlloc_1037_, 1, v_k_998_);
lean_ctor_set(v_reuseFailAlloc_1037_, 2, v_v_999_);
lean_ctor_set(v_reuseFailAlloc_1037_, 3, v_r_1017_);
lean_ctor_set(v_reuseFailAlloc_1037_, 4, v_r_1001_);
v___x_1033_ = v_reuseFailAlloc_1037_;
goto v_reusejp_1032_;
}
v_reusejp_1032_:
{
lean_object* v___x_1035_; 
if (v_isShared_1012_ == 0)
{
lean_ctor_set(v___x_1011_, 4, v___x_1033_);
lean_ctor_set(v___x_1011_, 3, v___y_1028_);
lean_ctor_set(v___x_1011_, 2, v_v_1015_);
lean_ctor_set(v___x_1011_, 1, v_k_1014_);
lean_ctor_set(v___x_1011_, 0, v___x_1026_);
v___x_1035_ = v___x_1011_;
goto v_reusejp_1034_;
}
else
{
lean_object* v_reuseFailAlloc_1036_; 
v_reuseFailAlloc_1036_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1036_, 0, v___x_1026_);
lean_ctor_set(v_reuseFailAlloc_1036_, 1, v_k_1014_);
lean_ctor_set(v_reuseFailAlloc_1036_, 2, v_v_1015_);
lean_ctor_set(v_reuseFailAlloc_1036_, 3, v___y_1028_);
lean_ctor_set(v_reuseFailAlloc_1036_, 4, v___x_1033_);
v___x_1035_ = v_reuseFailAlloc_1036_;
goto v_reusejp_1034_;
}
v_reusejp_1034_:
{
return v___x_1035_;
}
}
}
v___jp_1038_:
{
lean_object* v___x_1040_; lean_object* v___x_1042_; 
v___x_1040_ = lean_nat_add(v___x_1025_, v___y_1039_);
lean_dec(v___y_1039_);
lean_dec(v___x_1025_);
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 4, v_l_1016_);
lean_ctor_set(v___x_851_, 0, v___x_1040_);
v___x_1042_ = v___x_851_;
goto v_reusejp_1041_;
}
else
{
lean_object* v_reuseFailAlloc_1046_; 
v_reuseFailAlloc_1046_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1046_, 0, v___x_1040_);
lean_ctor_set(v_reuseFailAlloc_1046_, 1, v_k_846_);
lean_ctor_set(v_reuseFailAlloc_1046_, 2, v_v_847_);
lean_ctor_set(v_reuseFailAlloc_1046_, 3, v_l_848_);
lean_ctor_set(v_reuseFailAlloc_1046_, 4, v_l_1016_);
v___x_1042_ = v_reuseFailAlloc_1046_;
goto v_reusejp_1041_;
}
v_reusejp_1041_:
{
lean_object* v___x_1043_; 
v___x_1043_ = lean_nat_add(v___x_995_, v_size_1018_);
if (!lean_is_scalar(v_r_1017_))
{
lean_object* v_size_1044_; 
v_size_1044_ = lean_ctor_get(v_r_1017_, 0);
lean_inc(v_size_1044_);
v___y_1028_ = v___x_1042_;
v___y_1029_ = v___x_1043_;
v___y_1030_ = v_size_1044_;
goto v___jp_1027_;
}
else
{
lean_object* v___x_1045_; 
v___x_1045_ = lean_unsigned_to_nat(0u);
v___y_1028_ = v___x_1042_;
v___y_1029_ = v___x_1043_;
v___y_1030_ = v___x_1045_;
goto v___jp_1027_;
}
}
}
}
}
else
{
lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1059_; 
lean_del_object(v___x_851_);
v___x_1055_ = lean_nat_add(v___x_995_, v_size_996_);
v___x_1056_ = lean_nat_add(v___x_1055_, v_size_997_);
lean_dec(v_size_997_);
v___x_1057_ = lean_nat_add(v___x_1055_, v_size_1013_);
lean_dec(v___x_1055_);
lean_inc_ref(v_l_848_);
if (v_isShared_1012_ == 0)
{
lean_ctor_set(v___x_1011_, 4, v_l_1000_);
lean_ctor_set(v___x_1011_, 3, v_l_848_);
lean_ctor_set(v___x_1011_, 2, v_v_847_);
lean_ctor_set(v___x_1011_, 1, v_k_846_);
lean_ctor_set(v___x_1011_, 0, v___x_1057_);
v___x_1059_ = v___x_1011_;
goto v_reusejp_1058_;
}
else
{
lean_object* v_reuseFailAlloc_1072_; 
v_reuseFailAlloc_1072_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1072_, 0, v___x_1057_);
lean_ctor_set(v_reuseFailAlloc_1072_, 1, v_k_846_);
lean_ctor_set(v_reuseFailAlloc_1072_, 2, v_v_847_);
lean_ctor_set(v_reuseFailAlloc_1072_, 3, v_l_848_);
lean_ctor_set(v_reuseFailAlloc_1072_, 4, v_l_1000_);
v___x_1059_ = v_reuseFailAlloc_1072_;
goto v_reusejp_1058_;
}
v_reusejp_1058_:
{
lean_object* v___x_1061_; uint8_t v_isShared_1062_; uint8_t v_isSharedCheck_1066_; 
v_isSharedCheck_1066_ = !lean_is_exclusive(v_l_848_);
if (v_isSharedCheck_1066_ == 0)
{
lean_object* v_unused_1067_; lean_object* v_unused_1068_; lean_object* v_unused_1069_; lean_object* v_unused_1070_; lean_object* v_unused_1071_; 
v_unused_1067_ = lean_ctor_get(v_l_848_, 4);
lean_dec(v_unused_1067_);
v_unused_1068_ = lean_ctor_get(v_l_848_, 3);
lean_dec(v_unused_1068_);
v_unused_1069_ = lean_ctor_get(v_l_848_, 2);
lean_dec(v_unused_1069_);
v_unused_1070_ = lean_ctor_get(v_l_848_, 1);
lean_dec(v_unused_1070_);
v_unused_1071_ = lean_ctor_get(v_l_848_, 0);
lean_dec(v_unused_1071_);
v___x_1061_ = v_l_848_;
v_isShared_1062_ = v_isSharedCheck_1066_;
goto v_resetjp_1060_;
}
else
{
lean_dec(v_l_848_);
v___x_1061_ = lean_box(0);
v_isShared_1062_ = v_isSharedCheck_1066_;
goto v_resetjp_1060_;
}
v_resetjp_1060_:
{
lean_object* v___x_1064_; 
if (v_isShared_1062_ == 0)
{
lean_ctor_set(v___x_1061_, 4, v_r_1001_);
lean_ctor_set(v___x_1061_, 3, v___x_1059_);
lean_ctor_set(v___x_1061_, 2, v_v_999_);
lean_ctor_set(v___x_1061_, 1, v_k_998_);
lean_ctor_set(v___x_1061_, 0, v___x_1056_);
v___x_1064_ = v___x_1061_;
goto v_reusejp_1063_;
}
else
{
lean_object* v_reuseFailAlloc_1065_; 
v_reuseFailAlloc_1065_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1065_, 0, v___x_1056_);
lean_ctor_set(v_reuseFailAlloc_1065_, 1, v_k_998_);
lean_ctor_set(v_reuseFailAlloc_1065_, 2, v_v_999_);
lean_ctor_set(v_reuseFailAlloc_1065_, 3, v___x_1059_);
lean_ctor_set(v_reuseFailAlloc_1065_, 4, v_r_1001_);
v___x_1064_ = v_reuseFailAlloc_1065_;
goto v_reusejp_1063_;
}
v_reusejp_1063_:
{
return v___x_1064_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_1079_; 
v_l_1079_ = lean_ctor_get(v_impl_994_, 3);
lean_inc(v_l_1079_);
if (!lean_is_scalar(v_l_1079_))
{
lean_object* v_r_1080_; lean_object* v_k_1081_; lean_object* v_v_1082_; lean_object* v___x_1084_; uint8_t v_isShared_1085_; uint8_t v_isSharedCheck_1105_; 
v_r_1080_ = lean_ctor_get(v_impl_994_, 4);
v_k_1081_ = lean_ctor_get(v_impl_994_, 1);
v_v_1082_ = lean_ctor_get(v_impl_994_, 2);
v_isSharedCheck_1105_ = !lean_is_exclusive(v_impl_994_);
if (v_isSharedCheck_1105_ == 0)
{
lean_object* v_unused_1106_; lean_object* v_unused_1107_; 
v_unused_1106_ = lean_ctor_get(v_impl_994_, 3);
lean_dec(v_unused_1106_);
v_unused_1107_ = lean_ctor_get(v_impl_994_, 0);
lean_dec(v_unused_1107_);
v___x_1084_ = v_impl_994_;
v_isShared_1085_ = v_isSharedCheck_1105_;
goto v_resetjp_1083_;
}
else
{
lean_inc(v_r_1080_);
lean_inc(v_v_1082_);
lean_inc(v_k_1081_);
lean_dec(v_impl_994_);
v___x_1084_ = lean_box(0);
v_isShared_1085_ = v_isSharedCheck_1105_;
goto v_resetjp_1083_;
}
v_resetjp_1083_:
{
lean_object* v_k_1086_; lean_object* v_v_1087_; lean_object* v___x_1089_; uint8_t v_isShared_1090_; uint8_t v_isSharedCheck_1101_; 
v_k_1086_ = lean_ctor_get(v_l_1079_, 1);
v_v_1087_ = lean_ctor_get(v_l_1079_, 2);
v_isSharedCheck_1101_ = !lean_is_exclusive(v_l_1079_);
if (v_isSharedCheck_1101_ == 0)
{
lean_object* v_unused_1102_; lean_object* v_unused_1103_; lean_object* v_unused_1104_; 
v_unused_1102_ = lean_ctor_get(v_l_1079_, 4);
lean_dec(v_unused_1102_);
v_unused_1103_ = lean_ctor_get(v_l_1079_, 3);
lean_dec(v_unused_1103_);
v_unused_1104_ = lean_ctor_get(v_l_1079_, 0);
lean_dec(v_unused_1104_);
v___x_1089_ = v_l_1079_;
v_isShared_1090_ = v_isSharedCheck_1101_;
goto v_resetjp_1088_;
}
else
{
lean_inc(v_v_1087_);
lean_inc(v_k_1086_);
lean_dec(v_l_1079_);
v___x_1089_ = lean_box(0);
v_isShared_1090_ = v_isSharedCheck_1101_;
goto v_resetjp_1088_;
}
v_resetjp_1088_:
{
lean_object* v___x_1091_; lean_object* v___x_1093_; 
v___x_1091_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_1080_, 2);
if (v_isShared_1090_ == 0)
{
lean_ctor_set(v___x_1089_, 4, v_r_1080_);
lean_ctor_set(v___x_1089_, 3, v_r_1080_);
lean_ctor_set(v___x_1089_, 2, v_v_847_);
lean_ctor_set(v___x_1089_, 1, v_k_846_);
lean_ctor_set(v___x_1089_, 0, v___x_995_);
v___x_1093_ = v___x_1089_;
goto v_reusejp_1092_;
}
else
{
lean_object* v_reuseFailAlloc_1100_; 
v_reuseFailAlloc_1100_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1100_, 0, v___x_995_);
lean_ctor_set(v_reuseFailAlloc_1100_, 1, v_k_846_);
lean_ctor_set(v_reuseFailAlloc_1100_, 2, v_v_847_);
lean_ctor_set(v_reuseFailAlloc_1100_, 3, v_r_1080_);
lean_ctor_set(v_reuseFailAlloc_1100_, 4, v_r_1080_);
v___x_1093_ = v_reuseFailAlloc_1100_;
goto v_reusejp_1092_;
}
v_reusejp_1092_:
{
lean_object* v___x_1095_; 
lean_inc(v_r_1080_);
if (v_isShared_1085_ == 0)
{
lean_ctor_set(v___x_1084_, 3, v_r_1080_);
lean_ctor_set(v___x_1084_, 0, v___x_995_);
v___x_1095_ = v___x_1084_;
goto v_reusejp_1094_;
}
else
{
lean_object* v_reuseFailAlloc_1099_; 
v_reuseFailAlloc_1099_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1099_, 0, v___x_995_);
lean_ctor_set(v_reuseFailAlloc_1099_, 1, v_k_1081_);
lean_ctor_set(v_reuseFailAlloc_1099_, 2, v_v_1082_);
lean_ctor_set(v_reuseFailAlloc_1099_, 3, v_r_1080_);
lean_ctor_set(v_reuseFailAlloc_1099_, 4, v_r_1080_);
v___x_1095_ = v_reuseFailAlloc_1099_;
goto v_reusejp_1094_;
}
v_reusejp_1094_:
{
lean_object* v___x_1097_; 
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 4, v___x_1095_);
lean_ctor_set(v___x_851_, 3, v___x_1093_);
lean_ctor_set(v___x_851_, 2, v_v_1087_);
lean_ctor_set(v___x_851_, 1, v_k_1086_);
lean_ctor_set(v___x_851_, 0, v___x_1091_);
v___x_1097_ = v___x_851_;
goto v_reusejp_1096_;
}
else
{
lean_object* v_reuseFailAlloc_1098_; 
v_reuseFailAlloc_1098_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1098_, 0, v___x_1091_);
lean_ctor_set(v_reuseFailAlloc_1098_, 1, v_k_1086_);
lean_ctor_set(v_reuseFailAlloc_1098_, 2, v_v_1087_);
lean_ctor_set(v_reuseFailAlloc_1098_, 3, v___x_1093_);
lean_ctor_set(v_reuseFailAlloc_1098_, 4, v___x_1095_);
v___x_1097_ = v_reuseFailAlloc_1098_;
goto v_reusejp_1096_;
}
v_reusejp_1096_:
{
return v___x_1097_;
}
}
}
}
}
}
else
{
lean_object* v_r_1108_; 
v_r_1108_ = lean_ctor_get(v_impl_994_, 4);
lean_inc(v_r_1108_);
if (!lean_is_scalar(v_r_1108_))
{
lean_object* v_k_1109_; lean_object* v_v_1110_; lean_object* v___x_1112_; uint8_t v_isShared_1113_; uint8_t v_isSharedCheck_1121_; 
v_k_1109_ = lean_ctor_get(v_impl_994_, 1);
v_v_1110_ = lean_ctor_get(v_impl_994_, 2);
v_isSharedCheck_1121_ = !lean_is_exclusive(v_impl_994_);
if (v_isSharedCheck_1121_ == 0)
{
lean_object* v_unused_1122_; lean_object* v_unused_1123_; lean_object* v_unused_1124_; 
v_unused_1122_ = lean_ctor_get(v_impl_994_, 4);
lean_dec(v_unused_1122_);
v_unused_1123_ = lean_ctor_get(v_impl_994_, 3);
lean_dec(v_unused_1123_);
v_unused_1124_ = lean_ctor_get(v_impl_994_, 0);
lean_dec(v_unused_1124_);
v___x_1112_ = v_impl_994_;
v_isShared_1113_ = v_isSharedCheck_1121_;
goto v_resetjp_1111_;
}
else
{
lean_inc(v_v_1110_);
lean_inc(v_k_1109_);
lean_dec(v_impl_994_);
v___x_1112_ = lean_box(0);
v_isShared_1113_ = v_isSharedCheck_1121_;
goto v_resetjp_1111_;
}
v_resetjp_1111_:
{
lean_object* v___x_1114_; lean_object* v___x_1116_; 
v___x_1114_ = lean_unsigned_to_nat(3u);
if (v_isShared_1113_ == 0)
{
lean_ctor_set(v___x_1112_, 4, v_l_1079_);
lean_ctor_set(v___x_1112_, 2, v_v_847_);
lean_ctor_set(v___x_1112_, 1, v_k_846_);
lean_ctor_set(v___x_1112_, 0, v___x_995_);
v___x_1116_ = v___x_1112_;
goto v_reusejp_1115_;
}
else
{
lean_object* v_reuseFailAlloc_1120_; 
v_reuseFailAlloc_1120_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1120_, 0, v___x_995_);
lean_ctor_set(v_reuseFailAlloc_1120_, 1, v_k_846_);
lean_ctor_set(v_reuseFailAlloc_1120_, 2, v_v_847_);
lean_ctor_set(v_reuseFailAlloc_1120_, 3, v_l_1079_);
lean_ctor_set(v_reuseFailAlloc_1120_, 4, v_l_1079_);
v___x_1116_ = v_reuseFailAlloc_1120_;
goto v_reusejp_1115_;
}
v_reusejp_1115_:
{
lean_object* v___x_1118_; 
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 4, v_r_1108_);
lean_ctor_set(v___x_851_, 3, v___x_1116_);
lean_ctor_set(v___x_851_, 2, v_v_1110_);
lean_ctor_set(v___x_851_, 1, v_k_1109_);
lean_ctor_set(v___x_851_, 0, v___x_1114_);
v___x_1118_ = v___x_851_;
goto v_reusejp_1117_;
}
else
{
lean_object* v_reuseFailAlloc_1119_; 
v_reuseFailAlloc_1119_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1119_, 0, v___x_1114_);
lean_ctor_set(v_reuseFailAlloc_1119_, 1, v_k_1109_);
lean_ctor_set(v_reuseFailAlloc_1119_, 2, v_v_1110_);
lean_ctor_set(v_reuseFailAlloc_1119_, 3, v___x_1116_);
lean_ctor_set(v_reuseFailAlloc_1119_, 4, v_r_1108_);
v___x_1118_ = v_reuseFailAlloc_1119_;
goto v_reusejp_1117_;
}
v_reusejp_1117_:
{
return v___x_1118_;
}
}
}
}
else
{
lean_object* v___x_1125_; lean_object* v___x_1127_; 
v___x_1125_ = lean_unsigned_to_nat(2u);
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 4, v_impl_994_);
lean_ctor_set(v___x_851_, 3, v_r_1108_);
lean_ctor_set(v___x_851_, 0, v___x_1125_);
v___x_1127_ = v___x_851_;
goto v_reusejp_1126_;
}
else
{
lean_object* v_reuseFailAlloc_1128_; 
v_reuseFailAlloc_1128_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1128_, 0, v___x_1125_);
lean_ctor_set(v_reuseFailAlloc_1128_, 1, v_k_846_);
lean_ctor_set(v_reuseFailAlloc_1128_, 2, v_v_847_);
lean_ctor_set(v_reuseFailAlloc_1128_, 3, v_r_1108_);
lean_ctor_set(v_reuseFailAlloc_1128_, 4, v_impl_994_);
v___x_1127_ = v_reuseFailAlloc_1128_;
goto v_reusejp_1126_;
}
v_reusejp_1126_:
{
return v___x_1127_;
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
lean_object* v___x_1130_; lean_object* v___x_1131_; 
v___x_1130_ = lean_unsigned_to_nat(1u);
v___x_1131_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1131_, 0, v___x_1130_);
lean_ctor_set(v___x_1131_, 1, v_k_842_);
lean_ctor_set(v___x_1131_, 2, v_v_843_);
lean_ctor_set(v___x_1131_, 3, v_t_844_);
lean_ctor_set(v___x_1131_, 4, v_t_844_);
return v___x_1131_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1___redArg(lean_object* v_as_x27_1132_, lean_object* v_b_1133_){
_start:
{
if (!lean_is_scalar(v_as_x27_1132_))
{
lean_object* v_head_1134_; lean_object* v_tail_1135_; lean_object* v_fst_1136_; lean_object* v_snd_1137_; lean_object* v_r_1138_; 
v_head_1134_ = lean_ctor_get(v_as_x27_1132_, 0);
v_tail_1135_ = lean_ctor_get(v_as_x27_1132_, 1);
v_fst_1136_ = lean_ctor_get(v_head_1134_, 0);
v_snd_1137_ = lean_ctor_get(v_head_1134_, 1);
lean_inc(v_snd_1137_);
lean_inc(v_fst_1136_);
v_r_1138_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_mkObj_spec__0___redArg(v_fst_1136_, v_snd_1137_, v_b_1133_);
v_as_x27_1132_ = v_tail_1135_;
v_b_1133_ = v_r_1138_;
goto _start;
}
else
{
return v_b_1133_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1___redArg___boxed(lean_object* v_as_x27_1140_, lean_object* v_b_1141_){
_start:
{
lean_object* v_res_1142_; 
v_res_1142_ = l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1___redArg(v_as_x27_1140_, v_b_1141_);
lean_dec(v_as_x27_1140_);
return v_res_1142_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_mkObj(lean_object* v_o_1143_){
_start:
{
lean_object* v_r_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; 
v_r_1144_ = lean_box(1);
v___x_1145_ = l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1___redArg(v_o_1143_, v_r_1144_);
v___x_1146_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_1146_, 0, v___x_1145_);
return v___x_1146_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_mkObj___boxed(lean_object* v_o_1147_){
_start:
{
lean_object* v_res_1148_; 
v_res_1148_ = l_Lean_Json_mkObj(v_o_1147_);
lean_dec(v_o_1147_);
return v_res_1148_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_mkObj_spec__0(lean_object* v_00_u03b2_1149_, lean_object* v_k_1150_, lean_object* v_v_1151_, lean_object* v_t_1152_, lean_object* v_hl_1153_){
_start:
{
lean_object* v___x_1154_; 
v___x_1154_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_mkObj_spec__0___redArg(v_k_1150_, v_v_1151_, v_t_1152_);
return v___x_1154_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1(lean_object* v_as_1155_, lean_object* v_as_x27_1156_, lean_object* v_b_1157_, lean_object* v_a_1158_){
_start:
{
lean_object* v___x_1159_; 
v___x_1159_ = l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1___redArg(v_as_x27_1156_, v_b_1157_);
return v___x_1159_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1___boxed(lean_object* v_as_1160_, lean_object* v_as_x27_1161_, lean_object* v_b_1162_, lean_object* v_a_1163_){
_start:
{
lean_object* v_res_1164_; 
v_res_1164_ = l_List_forIn_x27_loop___at___00Lean_Json_mkObj_spec__1(v_as_1160_, v_as_x27_1161_, v_b_1162_, v_a_1163_);
lean_dec(v_as_x27_1161_);
lean_dec(v_as_1160_);
return v_res_1164_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instCoeNat___lam__0(lean_object* v_n_1165_){
_start:
{
lean_object* v___x_1166_; lean_object* v___x_1167_; 
v___x_1166_ = l_Lean_JsonNumber_fromNat(v_n_1165_);
v___x_1167_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1167_, 0, v___x_1166_);
return v___x_1167_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instCoeInt___lam__0(lean_object* v_n_1170_){
_start:
{
lean_object* v___x_1171_; lean_object* v___x_1172_; 
v___x_1171_ = l_Lean_JsonNumber_fromInt(v_n_1170_);
v___x_1172_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1172_, 0, v___x_1171_);
return v___x_1172_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instCoeString___lam__0(lean_object* v_s_1175_){
_start:
{
lean_object* v___x_1176_; 
v___x_1176_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1176_, 0, v_s_1175_);
return v___x_1176_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instCoeBool___lam__0(uint8_t v_b_1179_){
_start:
{
lean_object* v___x_1180_; 
v___x_1180_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1180_, 0, v_b_1179_);
return v___x_1180_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instCoeBool___lam__0___boxed(lean_object* v_b_1181_){
_start:
{
uint8_t v_b_boxed_1182_; lean_object* v_res_1183_; 
v_b_boxed_1182_ = lean_unbox(v_b_1181_);
v_res_1183_ = l_Lean_Json_instCoeBool___lam__0(v_b_boxed_1182_);
return v_res_1183_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instOfNat(lean_object* v_n_1186_){
_start:
{
lean_object* v___x_1187_; lean_object* v___x_1188_; 
v___x_1187_ = l_Lean_JsonNumber_fromNat(v_n_1186_);
v___x_1188_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1188_, 0, v___x_1187_);
return v___x_1188_;
}
}
LEAN_EXPORT uint8_t l_Lean_Json_isNull(lean_object* v_x_1189_){
_start:
{
if (lean_obj_tag(v_x_1189_) == 0)
{
uint8_t v___x_1190_; 
v___x_1190_ = 1;
return v___x_1190_;
}
else
{
uint8_t v___x_1191_; 
v___x_1191_ = 0;
return v___x_1191_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_isNull___boxed(lean_object* v_x_1192_){
_start:
{
uint8_t v_res_1193_; lean_object* v_r_1194_; 
v_res_1193_ = l_Lean_Json_isNull(v_x_1192_);
lean_dec(v_x_1192_);
v_r_1194_ = lean_box(v_res_1193_);
return v_r_1194_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObj_x3f(lean_object* v_x_1198_){
_start:
{
if (lean_obj_tag(v_x_1198_) == 5)
{
lean_object* v_kvPairs_1199_; lean_object* v___x_1201_; uint8_t v_isShared_1202_; uint8_t v_isSharedCheck_1206_; 
v_kvPairs_1199_ = lean_ctor_get(v_x_1198_, 0);
v_isSharedCheck_1206_ = !lean_is_exclusive(v_x_1198_);
if (v_isSharedCheck_1206_ == 0)
{
v___x_1201_ = v_x_1198_;
v_isShared_1202_ = v_isSharedCheck_1206_;
goto v_resetjp_1200_;
}
else
{
lean_inc(v_kvPairs_1199_);
lean_dec(v_x_1198_);
v___x_1201_ = lean_box(0);
v_isShared_1202_ = v_isSharedCheck_1206_;
goto v_resetjp_1200_;
}
v_resetjp_1200_:
{
lean_object* v___x_1204_; 
if (v_isShared_1202_ == 0)
{
lean_ctor_set_tag(v___x_1201_, 1);
v___x_1204_ = v___x_1201_;
goto v_reusejp_1203_;
}
else
{
lean_object* v_reuseFailAlloc_1205_; 
v_reuseFailAlloc_1205_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1205_, 0, v_kvPairs_1199_);
v___x_1204_ = v_reuseFailAlloc_1205_;
goto v_reusejp_1203_;
}
v_reusejp_1203_:
{
return v___x_1204_;
}
}
}
else
{
lean_object* v___x_1207_; 
lean_dec(v_x_1198_);
v___x_1207_ = ((lean_object*)(l_Lean_Json_getObj_x3f___closed__1));
return v___x_1207_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getArr_x3f(lean_object* v_x_1211_){
_start:
{
if (lean_obj_tag(v_x_1211_) == 4)
{
lean_object* v_elems_1212_; lean_object* v___x_1214_; uint8_t v_isShared_1215_; uint8_t v_isSharedCheck_1219_; 
v_elems_1212_ = lean_ctor_get(v_x_1211_, 0);
v_isSharedCheck_1219_ = !lean_is_exclusive(v_x_1211_);
if (v_isSharedCheck_1219_ == 0)
{
v___x_1214_ = v_x_1211_;
v_isShared_1215_ = v_isSharedCheck_1219_;
goto v_resetjp_1213_;
}
else
{
lean_inc(v_elems_1212_);
lean_dec(v_x_1211_);
v___x_1214_ = lean_box(0);
v_isShared_1215_ = v_isSharedCheck_1219_;
goto v_resetjp_1213_;
}
v_resetjp_1213_:
{
lean_object* v___x_1217_; 
if (v_isShared_1215_ == 0)
{
lean_ctor_set_tag(v___x_1214_, 1);
v___x_1217_ = v___x_1214_;
goto v_reusejp_1216_;
}
else
{
lean_object* v_reuseFailAlloc_1218_; 
v_reuseFailAlloc_1218_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1218_, 0, v_elems_1212_);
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
lean_object* v___x_1220_; 
lean_dec(v_x_1211_);
v___x_1220_ = ((lean_object*)(l_Lean_Json_getArr_x3f___closed__1));
return v___x_1220_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getStr_x3f(lean_object* v_x_1224_){
_start:
{
if (lean_obj_tag(v_x_1224_) == 3)
{
lean_object* v_s_1225_; lean_object* v___x_1227_; uint8_t v_isShared_1228_; uint8_t v_isSharedCheck_1232_; 
v_s_1225_ = lean_ctor_get(v_x_1224_, 0);
v_isSharedCheck_1232_ = !lean_is_exclusive(v_x_1224_);
if (v_isSharedCheck_1232_ == 0)
{
v___x_1227_ = v_x_1224_;
v_isShared_1228_ = v_isSharedCheck_1232_;
goto v_resetjp_1226_;
}
else
{
lean_inc(v_s_1225_);
lean_dec(v_x_1224_);
v___x_1227_ = lean_box(0);
v_isShared_1228_ = v_isSharedCheck_1232_;
goto v_resetjp_1226_;
}
v_resetjp_1226_:
{
lean_object* v___x_1230_; 
if (v_isShared_1228_ == 0)
{
lean_ctor_set_tag(v___x_1227_, 1);
v___x_1230_ = v___x_1227_;
goto v_reusejp_1229_;
}
else
{
lean_object* v_reuseFailAlloc_1231_; 
v_reuseFailAlloc_1231_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1231_, 0, v_s_1225_);
v___x_1230_ = v_reuseFailAlloc_1231_;
goto v_reusejp_1229_;
}
v_reusejp_1229_:
{
return v___x_1230_;
}
}
}
else
{
lean_object* v___x_1233_; 
lean_dec(v_x_1224_);
v___x_1233_ = ((lean_object*)(l_Lean_Json_getStr_x3f___closed__1));
return v___x_1233_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getNat_x3f(lean_object* v_x_1237_){
_start:
{
if (lean_obj_tag(v_x_1237_) == 2)
{
lean_object* v_n_1240_; lean_object* v___x_1242_; uint8_t v_isShared_1243_; uint8_t v_isSharedCheck_1254_; 
v_n_1240_ = lean_ctor_get(v_x_1237_, 0);
v_isSharedCheck_1254_ = !lean_is_exclusive(v_x_1237_);
if (v_isSharedCheck_1254_ == 0)
{
v___x_1242_ = v_x_1237_;
v_isShared_1243_ = v_isSharedCheck_1254_;
goto v_resetjp_1241_;
}
else
{
lean_inc(v_n_1240_);
lean_dec(v_x_1237_);
v___x_1242_ = lean_box(0);
v_isShared_1243_ = v_isSharedCheck_1254_;
goto v_resetjp_1241_;
}
v_resetjp_1241_:
{
lean_object* v_mantissa_1244_; lean_object* v_exponent_1245_; lean_object* v_natZero_1246_; lean_object* v_intZero_1247_; uint8_t v_isNeg_1248_; 
v_mantissa_1244_ = lean_ctor_get(v_n_1240_, 0);
lean_inc(v_mantissa_1244_);
v_exponent_1245_ = lean_ctor_get(v_n_1240_, 1);
lean_inc(v_exponent_1245_);
lean_dec_ref(v_n_1240_);
v_natZero_1246_ = lean_unsigned_to_nat(0u);
v_intZero_1247_ = lean_obj_once(&l_Lean_instHashableJsonNumber_hash___closed__0, &l_Lean_instHashableJsonNumber_hash___closed__0_once, _init_l_Lean_instHashableJsonNumber_hash___closed__0);
v_isNeg_1248_ = lean_int_dec_lt(v_mantissa_1244_, v_intZero_1247_);
if (v_isNeg_1248_ == 0)
{
uint8_t v___x_1249_; 
v___x_1249_ = lean_nat_dec_eq(v_exponent_1245_, v_natZero_1246_);
lean_dec(v_exponent_1245_);
if (v___x_1249_ == 0)
{
lean_dec(v_mantissa_1244_);
lean_del_object(v___x_1242_);
goto v___jp_1238_;
}
else
{
lean_object* v_a_1250_; lean_object* v___x_1252_; 
v_a_1250_ = lean_nat_abs(v_mantissa_1244_);
lean_dec(v_mantissa_1244_);
if (v_isShared_1243_ == 0)
{
lean_ctor_set_tag(v___x_1242_, 1);
lean_ctor_set(v___x_1242_, 0, v_a_1250_);
v___x_1252_ = v___x_1242_;
goto v_reusejp_1251_;
}
else
{
lean_object* v_reuseFailAlloc_1253_; 
v_reuseFailAlloc_1253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1253_, 0, v_a_1250_);
v___x_1252_ = v_reuseFailAlloc_1253_;
goto v_reusejp_1251_;
}
v_reusejp_1251_:
{
return v___x_1252_;
}
}
}
else
{
lean_dec(v_exponent_1245_);
lean_dec(v_mantissa_1244_);
lean_del_object(v___x_1242_);
goto v___jp_1238_;
}
}
}
else
{
lean_dec(v_x_1237_);
goto v___jp_1238_;
}
v___jp_1238_:
{
lean_object* v___x_1239_; 
v___x_1239_ = ((lean_object*)(l_Lean_Json_getNat_x3f___closed__1));
return v___x_1239_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getInt_x3f(lean_object* v_x_1258_){
_start:
{
if (lean_obj_tag(v_x_1258_) == 2)
{
lean_object* v_n_1261_; lean_object* v___x_1263_; uint8_t v_isShared_1264_; uint8_t v_isSharedCheck_1272_; 
v_n_1261_ = lean_ctor_get(v_x_1258_, 0);
v_isSharedCheck_1272_ = !lean_is_exclusive(v_x_1258_);
if (v_isSharedCheck_1272_ == 0)
{
v___x_1263_ = v_x_1258_;
v_isShared_1264_ = v_isSharedCheck_1272_;
goto v_resetjp_1262_;
}
else
{
lean_inc(v_n_1261_);
lean_dec(v_x_1258_);
v___x_1263_ = lean_box(0);
v_isShared_1264_ = v_isSharedCheck_1272_;
goto v_resetjp_1262_;
}
v_resetjp_1262_:
{
lean_object* v_mantissa_1265_; lean_object* v_exponent_1266_; lean_object* v___x_1267_; uint8_t v___x_1268_; 
v_mantissa_1265_ = lean_ctor_get(v_n_1261_, 0);
lean_inc(v_mantissa_1265_);
v_exponent_1266_ = lean_ctor_get(v_n_1261_, 1);
lean_inc(v_exponent_1266_);
lean_dec_ref(v_n_1261_);
v___x_1267_ = lean_unsigned_to_nat(0u);
v___x_1268_ = lean_nat_dec_eq(v_exponent_1266_, v___x_1267_);
lean_dec(v_exponent_1266_);
if (v___x_1268_ == 0)
{
lean_dec(v_mantissa_1265_);
lean_del_object(v___x_1263_);
goto v___jp_1259_;
}
else
{
lean_object* v___x_1270_; 
if (v_isShared_1264_ == 0)
{
lean_ctor_set_tag(v___x_1263_, 1);
lean_ctor_set(v___x_1263_, 0, v_mantissa_1265_);
v___x_1270_ = v___x_1263_;
goto v_reusejp_1269_;
}
else
{
lean_object* v_reuseFailAlloc_1271_; 
v_reuseFailAlloc_1271_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1271_, 0, v_mantissa_1265_);
v___x_1270_ = v_reuseFailAlloc_1271_;
goto v_reusejp_1269_;
}
v_reusejp_1269_:
{
return v___x_1270_;
}
}
}
}
else
{
lean_dec(v_x_1258_);
goto v___jp_1259_;
}
v___jp_1259_:
{
lean_object* v___x_1260_; 
v___x_1260_ = ((lean_object*)(l_Lean_Json_getInt_x3f___closed__1));
return v___x_1260_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getBool_x3f(lean_object* v_x_1276_){
_start:
{
if (lean_obj_tag(v_x_1276_) == 1)
{
uint8_t v_b_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; 
v_b_1277_ = lean_ctor_get_uint8(v_x_1276_, 0);
v___x_1278_ = lean_box(v_b_1277_);
v___x_1279_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1279_, 0, v___x_1278_);
return v___x_1279_;
}
else
{
lean_object* v___x_1280_; 
v___x_1280_ = ((lean_object*)(l_Lean_Json_getBool_x3f___closed__1));
return v___x_1280_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getBool_x3f___boxed(lean_object* v_x_1281_){
_start:
{
lean_object* v_res_1282_; 
v_res_1282_ = l_Lean_Json_getBool_x3f(v_x_1281_);
lean_dec(v_x_1281_);
return v_res_1282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getNum_x3f(lean_object* v_x_1286_){
_start:
{
if (lean_obj_tag(v_x_1286_) == 2)
{
lean_object* v_n_1287_; lean_object* v___x_1289_; uint8_t v_isShared_1290_; uint8_t v_isSharedCheck_1294_; 
v_n_1287_ = lean_ctor_get(v_x_1286_, 0);
v_isSharedCheck_1294_ = !lean_is_exclusive(v_x_1286_);
if (v_isSharedCheck_1294_ == 0)
{
v___x_1289_ = v_x_1286_;
v_isShared_1290_ = v_isSharedCheck_1294_;
goto v_resetjp_1288_;
}
else
{
lean_inc(v_n_1287_);
lean_dec(v_x_1286_);
v___x_1289_ = lean_box(0);
v_isShared_1290_ = v_isSharedCheck_1294_;
goto v_resetjp_1288_;
}
v_resetjp_1288_:
{
lean_object* v___x_1292_; 
if (v_isShared_1290_ == 0)
{
lean_ctor_set_tag(v___x_1289_, 1);
v___x_1292_ = v___x_1289_;
goto v_reusejp_1291_;
}
else
{
lean_object* v_reuseFailAlloc_1293_; 
v_reuseFailAlloc_1293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1293_, 0, v_n_1287_);
v___x_1292_ = v_reuseFailAlloc_1293_;
goto v_reusejp_1291_;
}
v_reusejp_1291_:
{
return v___x_1292_;
}
}
}
else
{
lean_object* v___x_1295_; 
lean_dec(v_x_1286_);
v___x_1295_ = ((lean_object*)(l_Lean_Json_getNum_x3f___closed__1));
return v___x_1295_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjVal_x3f(lean_object* v_x_1299_, lean_object* v_x_1300_){
_start:
{
if (lean_obj_tag(v_x_1299_) == 5)
{
lean_object* v_kvPairs_1301_; lean_object* v___x_1303_; uint8_t v_isShared_1304_; uint8_t v_isSharedCheck_1319_; 
v_kvPairs_1301_ = lean_ctor_get(v_x_1299_, 0);
v_isSharedCheck_1319_ = !lean_is_exclusive(v_x_1299_);
if (v_isSharedCheck_1319_ == 0)
{
v___x_1303_ = v_x_1299_;
v_isShared_1304_ = v_isSharedCheck_1319_;
goto v_resetjp_1302_;
}
else
{
lean_inc(v_kvPairs_1301_);
lean_dec(v_x_1299_);
v___x_1303_ = lean_box(0);
v_isShared_1304_ = v_isSharedCheck_1319_;
goto v_resetjp_1302_;
}
v_resetjp_1302_:
{
lean_object* v___x_1305_; 
v___x_1305_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27_spec__2___redArg(v_kvPairs_1301_, v_x_1300_);
lean_dec(v_kvPairs_1301_);
if (!lean_is_scalar(v___x_1305_))
{
lean_object* v_val_1311_; lean_object* v___x_1313_; uint8_t v_isShared_1314_; uint8_t v_isSharedCheck_1318_; 
lean_del_object(v___x_1303_);
v_val_1311_ = lean_ctor_get(v___x_1305_, 0);
v_isSharedCheck_1318_ = !lean_is_exclusive(v___x_1305_);
if (v_isSharedCheck_1318_ == 0)
{
v___x_1313_ = v___x_1305_;
v_isShared_1314_ = v_isSharedCheck_1318_;
goto v_resetjp_1312_;
}
else
{
lean_inc(v_val_1311_);
lean_dec(v___x_1305_);
v___x_1313_ = lean_box(0);
v_isShared_1314_ = v_isSharedCheck_1318_;
goto v_resetjp_1312_;
}
v_resetjp_1312_:
{
lean_object* v___x_1316_; 
if (v_isShared_1314_ == 0)
{
v___x_1316_ = v___x_1313_;
goto v_reusejp_1315_;
}
else
{
lean_object* v_reuseFailAlloc_1317_; 
v_reuseFailAlloc_1317_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1317_, 0, v_val_1311_);
v___x_1316_ = v_reuseFailAlloc_1317_;
goto v_reusejp_1315_;
}
v_reusejp_1315_:
{
return v___x_1316_;
}
}
}
else
{
lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1309_; 
v___x_1306_ = ((lean_object*)(l_Lean_Json_getObjVal_x3f___closed__0));
v___x_1307_ = lean_string_append(v___x_1306_, v_x_1300_);
if (v_isShared_1304_ == 0)
{
lean_ctor_set_tag(v___x_1303_, 0);
lean_ctor_set(v___x_1303_, 0, v___x_1307_);
v___x_1309_ = v___x_1303_;
goto v_reusejp_1308_;
}
else
{
lean_object* v_reuseFailAlloc_1310_; 
v_reuseFailAlloc_1310_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1310_, 0, v___x_1307_);
v___x_1309_ = v_reuseFailAlloc_1310_;
goto v_reusejp_1308_;
}
v_reusejp_1308_:
{
return v___x_1309_;
}
}
}
}
else
{
lean_object* v___x_1320_; 
lean_dec(v_x_1299_);
v___x_1320_ = ((lean_object*)(l_Lean_Json_getObjVal_x3f___closed__1));
return v___x_1320_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjVal_x3f___boxed(lean_object* v_x_1321_, lean_object* v_x_1322_){
_start:
{
lean_object* v_res_1323_; 
v_res_1323_ = l_Lean_Json_getObjVal_x3f(v_x_1321_, v_x_1322_);
lean_dec_ref(v_x_1322_);
return v_res_1323_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getArrVal_x3f(lean_object* v_x_1327_, lean_object* v_x_1328_){
_start:
{
if (lean_obj_tag(v_x_1327_) == 4)
{
lean_object* v_elems_1329_; lean_object* v___x_1331_; uint8_t v_isShared_1332_; uint8_t v_isSharedCheck_1345_; 
v_elems_1329_ = lean_ctor_get(v_x_1327_, 0);
v_isSharedCheck_1345_ = !lean_is_exclusive(v_x_1327_);
if (v_isSharedCheck_1345_ == 0)
{
v___x_1331_ = v_x_1327_;
v_isShared_1332_ = v_isSharedCheck_1345_;
goto v_resetjp_1330_;
}
else
{
lean_inc(v_elems_1329_);
lean_dec(v_x_1327_);
v___x_1331_ = lean_box(0);
v_isShared_1332_ = v_isSharedCheck_1345_;
goto v_resetjp_1330_;
}
v_resetjp_1330_:
{
lean_object* v___x_1333_; uint8_t v___x_1334_; 
v___x_1333_ = lean_array_get_size(v_elems_1329_);
v___x_1334_ = lean_nat_dec_lt(v_x_1328_, v___x_1333_);
if (v___x_1334_ == 0)
{
lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1339_; 
lean_dec_ref(v_elems_1329_);
v___x_1335_ = ((lean_object*)(l_Lean_Json_getArrVal_x3f___closed__0));
v___x_1336_ = l_Nat_reprFast(v_x_1328_);
v___x_1337_ = lean_string_append(v___x_1335_, v___x_1336_);
lean_dec_ref(v___x_1336_);
if (v_isShared_1332_ == 0)
{
lean_ctor_set_tag(v___x_1331_, 0);
lean_ctor_set(v___x_1331_, 0, v___x_1337_);
v___x_1339_ = v___x_1331_;
goto v_reusejp_1338_;
}
else
{
lean_object* v_reuseFailAlloc_1340_; 
v_reuseFailAlloc_1340_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1340_, 0, v___x_1337_);
v___x_1339_ = v_reuseFailAlloc_1340_;
goto v_reusejp_1338_;
}
v_reusejp_1338_:
{
return v___x_1339_;
}
}
else
{
lean_object* v___x_1341_; lean_object* v___x_1343_; 
v___x_1341_ = lean_array_fget(v_elems_1329_, v_x_1328_);
lean_dec_ref(v_elems_1329_);
if (v_isShared_1332_ == 0)
{
lean_ctor_set_tag(v___x_1331_, 1);
lean_ctor_set(v___x_1331_, 0, v___x_1341_);
v___x_1343_ = v___x_1331_;
goto v_reusejp_1342_;
}
else
{
lean_object* v_reuseFailAlloc_1344_; 
v_reuseFailAlloc_1344_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1344_, 0, v___x_1341_);
v___x_1343_ = v_reuseFailAlloc_1344_;
goto v_reusejp_1342_;
}
v_reusejp_1342_:
{
return v___x_1343_;
}
}
}
}
else
{
lean_object* v___x_1346_; 
lean_dec(v_x_1327_);
v___x_1346_ = ((lean_object*)(l_Lean_Json_getArrVal_x3f___closed__1));
return v___x_1346_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getArrVal_x3f___boxed(lean_object* v_x_1347_, lean_object* v_x_1348_){
_start:
{
lean_object* v_res_1349_; 
v_res_1349_ = l_Lean_Json_getArrVal_x3f(v_x_1347_, v_x_1348_);
lean_dec(v_x_1348_);
return v_res_1349_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValD(lean_object* v_j_1350_, lean_object* v_k_1351_){
_start:
{
lean_object* v___x_1352_; 
v___x_1352_ = l_Lean_Json_getObjVal_x3f(v_j_1350_, v_k_1351_);
if (lean_ptr_tag(v___x_1352_) == 0)
{
lean_object* v___x_1353_; 
lean_dec_ref_known(v___x_1352_, 1);
v___x_1353_ = lean_box(0);
return v___x_1353_;
}
else
{
lean_object* v_a_1354_; 
v_a_1354_ = lean_ctor_get(v___x_1352_, 0);
lean_inc(v_a_1354_);
lean_dec_ref_known(v___x_1352_, 1);
return v_a_1354_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValD___boxed(lean_object* v_j_1355_, lean_object* v_k_1356_){
_start:
{
lean_object* v_res_1357_; 
v_res_1357_ = l_Lean_Json_getObjValD(v_j_1355_, v_k_1356_);
lean_dec_ref(v_k_1356_);
return v_res_1357_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Json_setObjVal_x21_spec__1(lean_object* v_msg_1358_){
_start:
{
lean_object* v___x_1359_; lean_object* v___x_1360_; 
v___x_1359_ = lean_box(0);
v___x_1360_ = lean_panic_fn_borrowed(v___x_1359_, v_msg_1358_);
return v___x_1360_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0_spec__0___redArg(lean_object* v_msg_1361_){
_start:
{
lean_object* v___x_1362_; lean_object* v___x_1363_; 
v___x_1362_ = lean_box(1);
v___x_1363_ = lean_panic_fn_borrowed(v___x_1362_, v_msg_1361_);
return v___x_1363_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; 
v___x_1367_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__2));
v___x_1368_ = lean_unsigned_to_nat(35u);
v___x_1369_ = lean_unsigned_to_nat(182u);
v___x_1370_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__1));
v___x_1371_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__0));
v___x_1372_ = l_mkPanicMessageWithDecl(v___x_1371_, v___x_1370_, v___x_1369_, v___x_1368_, v___x_1367_);
return v___x_1372_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; 
v___x_1373_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__2));
v___x_1374_ = lean_unsigned_to_nat(21u);
v___x_1375_ = lean_unsigned_to_nat(183u);
v___x_1376_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__1));
v___x_1377_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__0));
v___x_1378_ = l_mkPanicMessageWithDecl(v___x_1377_, v___x_1376_, v___x_1375_, v___x_1374_, v___x_1373_);
return v___x_1378_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__7(void){
_start:
{
lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; 
v___x_1381_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__6));
v___x_1382_ = lean_unsigned_to_nat(35u);
v___x_1383_ = lean_unsigned_to_nat(276u);
v___x_1384_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__5));
v___x_1385_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__0));
v___x_1386_ = l_mkPanicMessageWithDecl(v___x_1385_, v___x_1384_, v___x_1383_, v___x_1382_, v___x_1381_);
return v___x_1386_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__8(void){
_start:
{
lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; 
v___x_1387_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__6));
v___x_1388_ = lean_unsigned_to_nat(21u);
v___x_1389_ = lean_unsigned_to_nat(277u);
v___x_1390_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__5));
v___x_1391_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__0));
v___x_1392_ = l_mkPanicMessageWithDecl(v___x_1391_, v___x_1390_, v___x_1389_, v___x_1388_, v___x_1387_);
return v___x_1392_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg(lean_object* v_k_1393_, lean_object* v_v_1394_, lean_object* v_t_1395_){
_start:
{
if (!lean_is_scalar(v_t_1395_))
{
lean_object* v_size_1396_; lean_object* v_k_1397_; lean_object* v_v_1398_; lean_object* v_l_1399_; lean_object* v_r_1400_; lean_object* v___x_1402_; uint8_t v_isShared_1403_; uint8_t v_isSharedCheck_1756_; 
v_size_1396_ = lean_ctor_get(v_t_1395_, 0);
v_k_1397_ = lean_ctor_get(v_t_1395_, 1);
v_v_1398_ = lean_ctor_get(v_t_1395_, 2);
v_l_1399_ = lean_ctor_get(v_t_1395_, 3);
v_r_1400_ = lean_ctor_get(v_t_1395_, 4);
v_isSharedCheck_1756_ = !lean_is_exclusive(v_t_1395_);
if (v_isSharedCheck_1756_ == 0)
{
v___x_1402_ = v_t_1395_;
v_isShared_1403_ = v_isSharedCheck_1756_;
goto v_resetjp_1401_;
}
else
{
lean_inc(v_r_1400_);
lean_inc(v_l_1399_);
lean_inc(v_v_1398_);
lean_inc(v_k_1397_);
lean_inc(v_size_1396_);
lean_dec(v_t_1395_);
v___x_1402_ = lean_box(0);
v_isShared_1403_ = v_isSharedCheck_1756_;
goto v_resetjp_1401_;
}
v_resetjp_1401_:
{
uint8_t v___x_1404_; 
v___x_1404_ = lean_string_compare(v_k_1393_, v_k_1397_);
switch(v___x_1404_)
{
case 0:
{
lean_object* v___x_1405_; 
lean_dec(v_size_1396_);
v___x_1405_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg(v_k_1393_, v_v_1394_, v_l_1399_);
if (!lean_is_scalar(v_r_1400_))
{
if (!lean_is_scalar(v___x_1405_))
{
lean_object* v_size_1406_; lean_object* v_size_1407_; lean_object* v_k_1408_; lean_object* v_v_1409_; lean_object* v_l_1410_; lean_object* v_r_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; uint8_t v___x_1414_; 
v_size_1406_ = lean_ctor_get(v_r_1400_, 0);
v_size_1407_ = lean_ctor_get(v___x_1405_, 0);
v_k_1408_ = lean_ctor_get(v___x_1405_, 1);
v_v_1409_ = lean_ctor_get(v___x_1405_, 2);
v_l_1410_ = lean_ctor_get(v___x_1405_, 3);
v_r_1411_ = lean_ctor_get(v___x_1405_, 4);
lean_inc(v_r_1411_);
v___x_1412_ = lean_unsigned_to_nat(3u);
v___x_1413_ = lean_nat_mul(v___x_1412_, v_size_1406_);
v___x_1414_ = lean_nat_dec_lt(v___x_1413_, v_size_1407_);
lean_dec(v___x_1413_);
if (v___x_1414_ == 0)
{
lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1419_; 
lean_dec(v_r_1411_);
v___x_1415_ = lean_unsigned_to_nat(1u);
v___x_1416_ = lean_nat_add(v___x_1415_, v_size_1407_);
v___x_1417_ = lean_nat_add(v___x_1416_, v_size_1406_);
lean_dec(v___x_1416_);
if (v_isShared_1403_ == 0)
{
lean_ctor_set(v___x_1402_, 3, v___x_1405_);
lean_ctor_set(v___x_1402_, 0, v___x_1417_);
v___x_1419_ = v___x_1402_;
goto v_reusejp_1418_;
}
else
{
lean_object* v_reuseFailAlloc_1420_; 
v_reuseFailAlloc_1420_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1420_, 0, v___x_1417_);
lean_ctor_set(v_reuseFailAlloc_1420_, 1, v_k_1397_);
lean_ctor_set(v_reuseFailAlloc_1420_, 2, v_v_1398_);
lean_ctor_set(v_reuseFailAlloc_1420_, 3, v___x_1405_);
lean_ctor_set(v_reuseFailAlloc_1420_, 4, v_r_1400_);
v___x_1419_ = v_reuseFailAlloc_1420_;
goto v_reusejp_1418_;
}
v_reusejp_1418_:
{
return v___x_1419_;
}
}
else
{
lean_object* v___x_1422_; uint8_t v_isShared_1423_; uint8_t v_isSharedCheck_1492_; 
lean_inc(v_l_1410_);
lean_inc(v_v_1409_);
lean_inc(v_k_1408_);
lean_inc(v_size_1407_);
v_isSharedCheck_1492_ = !lean_is_exclusive(v___x_1405_);
if (v_isSharedCheck_1492_ == 0)
{
lean_object* v_unused_1493_; lean_object* v_unused_1494_; lean_object* v_unused_1495_; lean_object* v_unused_1496_; lean_object* v_unused_1497_; 
v_unused_1493_ = lean_ctor_get(v___x_1405_, 4);
lean_dec(v_unused_1493_);
v_unused_1494_ = lean_ctor_get(v___x_1405_, 3);
lean_dec(v_unused_1494_);
v_unused_1495_ = lean_ctor_get(v___x_1405_, 2);
lean_dec(v_unused_1495_);
v_unused_1496_ = lean_ctor_get(v___x_1405_, 1);
lean_dec(v_unused_1496_);
v_unused_1497_ = lean_ctor_get(v___x_1405_, 0);
lean_dec(v_unused_1497_);
v___x_1422_ = v___x_1405_;
v_isShared_1423_ = v_isSharedCheck_1492_;
goto v_resetjp_1421_;
}
else
{
lean_dec(v___x_1405_);
v___x_1422_ = lean_box(0);
v_isShared_1423_ = v_isSharedCheck_1492_;
goto v_resetjp_1421_;
}
v_resetjp_1421_:
{
if (!lean_is_scalar(v_l_1410_))
{
if (!lean_is_scalar(v_r_1411_))
{
lean_object* v_size_1424_; lean_object* v_size_1425_; lean_object* v_k_1426_; lean_object* v_v_1427_; lean_object* v_l_1428_; lean_object* v_r_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; uint8_t v___x_1432_; 
v_size_1424_ = lean_ctor_get(v_l_1410_, 0);
v_size_1425_ = lean_ctor_get(v_r_1411_, 0);
v_k_1426_ = lean_ctor_get(v_r_1411_, 1);
v_v_1427_ = lean_ctor_get(v_r_1411_, 2);
v_l_1428_ = lean_ctor_get(v_r_1411_, 3);
v_r_1429_ = lean_ctor_get(v_r_1411_, 4);
v___x_1430_ = lean_unsigned_to_nat(2u);
v___x_1431_ = lean_nat_mul(v___x_1430_, v_size_1424_);
v___x_1432_ = lean_nat_dec_lt(v_size_1425_, v___x_1431_);
lean_dec(v___x_1431_);
if (v___x_1432_ == 0)
{
lean_object* v___x_1434_; uint8_t v_isShared_1435_; uint8_t v_isSharedCheck_1462_; 
lean_inc(v_r_1429_);
lean_inc(v_l_1428_);
lean_inc(v_v_1427_);
lean_inc(v_k_1426_);
v_isSharedCheck_1462_ = !lean_is_exclusive(v_r_1411_);
if (v_isSharedCheck_1462_ == 0)
{
lean_object* v_unused_1463_; lean_object* v_unused_1464_; lean_object* v_unused_1465_; lean_object* v_unused_1466_; lean_object* v_unused_1467_; 
v_unused_1463_ = lean_ctor_get(v_r_1411_, 4);
lean_dec(v_unused_1463_);
v_unused_1464_ = lean_ctor_get(v_r_1411_, 3);
lean_dec(v_unused_1464_);
v_unused_1465_ = lean_ctor_get(v_r_1411_, 2);
lean_dec(v_unused_1465_);
v_unused_1466_ = lean_ctor_get(v_r_1411_, 1);
lean_dec(v_unused_1466_);
v_unused_1467_ = lean_ctor_get(v_r_1411_, 0);
lean_dec(v_unused_1467_);
v___x_1434_ = v_r_1411_;
v_isShared_1435_ = v_isSharedCheck_1462_;
goto v_resetjp_1433_;
}
else
{
lean_dec(v_r_1411_);
v___x_1434_ = lean_box(0);
v_isShared_1435_ = v_isSharedCheck_1462_;
goto v_resetjp_1433_;
}
v_resetjp_1433_:
{
lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___y_1440_; lean_object* v___y_1441_; lean_object* v___y_1442_; lean_object* v___x_1450_; lean_object* v___y_1452_; 
v___x_1436_ = lean_unsigned_to_nat(1u);
v___x_1437_ = lean_nat_add(v___x_1436_, v_size_1407_);
lean_dec(v_size_1407_);
v___x_1438_ = lean_nat_add(v___x_1437_, v_size_1406_);
lean_dec(v___x_1437_);
v___x_1450_ = lean_nat_add(v___x_1436_, v_size_1424_);
if (!lean_is_scalar(v_l_1428_))
{
lean_object* v_size_1460_; 
v_size_1460_ = lean_ctor_get(v_l_1428_, 0);
lean_inc(v_size_1460_);
v___y_1452_ = v_size_1460_;
goto v___jp_1451_;
}
else
{
lean_object* v___x_1461_; 
v___x_1461_ = lean_unsigned_to_nat(0u);
v___y_1452_ = v___x_1461_;
goto v___jp_1451_;
}
v___jp_1439_:
{
lean_object* v___x_1443_; lean_object* v___x_1445_; 
v___x_1443_ = lean_nat_add(v___y_1441_, v___y_1442_);
lean_dec(v___y_1442_);
lean_dec(v___y_1441_);
if (v_isShared_1435_ == 0)
{
lean_ctor_set(v___x_1434_, 4, v_r_1400_);
lean_ctor_set(v___x_1434_, 3, v_r_1429_);
lean_ctor_set(v___x_1434_, 2, v_v_1398_);
lean_ctor_set(v___x_1434_, 1, v_k_1397_);
lean_ctor_set(v___x_1434_, 0, v___x_1443_);
v___x_1445_ = v___x_1434_;
goto v_reusejp_1444_;
}
else
{
lean_object* v_reuseFailAlloc_1449_; 
v_reuseFailAlloc_1449_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1449_, 0, v___x_1443_);
lean_ctor_set(v_reuseFailAlloc_1449_, 1, v_k_1397_);
lean_ctor_set(v_reuseFailAlloc_1449_, 2, v_v_1398_);
lean_ctor_set(v_reuseFailAlloc_1449_, 3, v_r_1429_);
lean_ctor_set(v_reuseFailAlloc_1449_, 4, v_r_1400_);
v___x_1445_ = v_reuseFailAlloc_1449_;
goto v_reusejp_1444_;
}
v_reusejp_1444_:
{
lean_object* v___x_1447_; 
if (v_isShared_1423_ == 0)
{
lean_ctor_set(v___x_1422_, 4, v___x_1445_);
lean_ctor_set(v___x_1422_, 3, v___y_1440_);
lean_ctor_set(v___x_1422_, 2, v_v_1427_);
lean_ctor_set(v___x_1422_, 1, v_k_1426_);
lean_ctor_set(v___x_1422_, 0, v___x_1438_);
v___x_1447_ = v___x_1422_;
goto v_reusejp_1446_;
}
else
{
lean_object* v_reuseFailAlloc_1448_; 
v_reuseFailAlloc_1448_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1448_, 0, v___x_1438_);
lean_ctor_set(v_reuseFailAlloc_1448_, 1, v_k_1426_);
lean_ctor_set(v_reuseFailAlloc_1448_, 2, v_v_1427_);
lean_ctor_set(v_reuseFailAlloc_1448_, 3, v___y_1440_);
lean_ctor_set(v_reuseFailAlloc_1448_, 4, v___x_1445_);
v___x_1447_ = v_reuseFailAlloc_1448_;
goto v_reusejp_1446_;
}
v_reusejp_1446_:
{
return v___x_1447_;
}
}
}
v___jp_1451_:
{
lean_object* v___x_1453_; lean_object* v___x_1455_; 
v___x_1453_ = lean_nat_add(v___x_1450_, v___y_1452_);
lean_dec(v___y_1452_);
lean_dec(v___x_1450_);
if (v_isShared_1403_ == 0)
{
lean_ctor_set(v___x_1402_, 4, v_l_1428_);
lean_ctor_set(v___x_1402_, 3, v_l_1410_);
lean_ctor_set(v___x_1402_, 2, v_v_1409_);
lean_ctor_set(v___x_1402_, 1, v_k_1408_);
lean_ctor_set(v___x_1402_, 0, v___x_1453_);
v___x_1455_ = v___x_1402_;
goto v_reusejp_1454_;
}
else
{
lean_object* v_reuseFailAlloc_1459_; 
v_reuseFailAlloc_1459_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1459_, 0, v___x_1453_);
lean_ctor_set(v_reuseFailAlloc_1459_, 1, v_k_1408_);
lean_ctor_set(v_reuseFailAlloc_1459_, 2, v_v_1409_);
lean_ctor_set(v_reuseFailAlloc_1459_, 3, v_l_1410_);
lean_ctor_set(v_reuseFailAlloc_1459_, 4, v_l_1428_);
v___x_1455_ = v_reuseFailAlloc_1459_;
goto v_reusejp_1454_;
}
v_reusejp_1454_:
{
lean_object* v___x_1456_; 
v___x_1456_ = lean_nat_add(v___x_1436_, v_size_1406_);
if (!lean_is_scalar(v_r_1429_))
{
lean_object* v_size_1457_; 
v_size_1457_ = lean_ctor_get(v_r_1429_, 0);
lean_inc(v_size_1457_);
v___y_1440_ = v___x_1455_;
v___y_1441_ = v___x_1456_;
v___y_1442_ = v_size_1457_;
goto v___jp_1439_;
}
else
{
lean_object* v___x_1458_; 
v___x_1458_ = lean_unsigned_to_nat(0u);
v___y_1440_ = v___x_1455_;
v___y_1441_ = v___x_1456_;
v___y_1442_ = v___x_1458_;
goto v___jp_1439_;
}
}
}
}
}
else
{
lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1474_; 
lean_del_object(v___x_1402_);
v___x_1468_ = lean_unsigned_to_nat(1u);
v___x_1469_ = lean_nat_add(v___x_1468_, v_size_1407_);
lean_dec(v_size_1407_);
v___x_1470_ = lean_nat_add(v___x_1469_, v_size_1406_);
lean_dec(v___x_1469_);
v___x_1471_ = lean_nat_add(v___x_1468_, v_size_1406_);
v___x_1472_ = lean_nat_add(v___x_1471_, v_size_1425_);
lean_dec(v___x_1471_);
lean_inc_ref(v_r_1400_);
if (v_isShared_1423_ == 0)
{
lean_ctor_set(v___x_1422_, 4, v_r_1400_);
lean_ctor_set(v___x_1422_, 3, v_r_1411_);
lean_ctor_set(v___x_1422_, 2, v_v_1398_);
lean_ctor_set(v___x_1422_, 1, v_k_1397_);
lean_ctor_set(v___x_1422_, 0, v___x_1472_);
v___x_1474_ = v___x_1422_;
goto v_reusejp_1473_;
}
else
{
lean_object* v_reuseFailAlloc_1487_; 
v_reuseFailAlloc_1487_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1487_, 0, v___x_1472_);
lean_ctor_set(v_reuseFailAlloc_1487_, 1, v_k_1397_);
lean_ctor_set(v_reuseFailAlloc_1487_, 2, v_v_1398_);
lean_ctor_set(v_reuseFailAlloc_1487_, 3, v_r_1411_);
lean_ctor_set(v_reuseFailAlloc_1487_, 4, v_r_1400_);
v___x_1474_ = v_reuseFailAlloc_1487_;
goto v_reusejp_1473_;
}
v_reusejp_1473_:
{
lean_object* v___x_1476_; uint8_t v_isShared_1477_; uint8_t v_isSharedCheck_1481_; 
v_isSharedCheck_1481_ = !lean_is_exclusive(v_r_1400_);
if (v_isSharedCheck_1481_ == 0)
{
lean_object* v_unused_1482_; lean_object* v_unused_1483_; lean_object* v_unused_1484_; lean_object* v_unused_1485_; lean_object* v_unused_1486_; 
v_unused_1482_ = lean_ctor_get(v_r_1400_, 4);
lean_dec(v_unused_1482_);
v_unused_1483_ = lean_ctor_get(v_r_1400_, 3);
lean_dec(v_unused_1483_);
v_unused_1484_ = lean_ctor_get(v_r_1400_, 2);
lean_dec(v_unused_1484_);
v_unused_1485_ = lean_ctor_get(v_r_1400_, 1);
lean_dec(v_unused_1485_);
v_unused_1486_ = lean_ctor_get(v_r_1400_, 0);
lean_dec(v_unused_1486_);
v___x_1476_ = v_r_1400_;
v_isShared_1477_ = v_isSharedCheck_1481_;
goto v_resetjp_1475_;
}
else
{
lean_dec(v_r_1400_);
v___x_1476_ = lean_box(0);
v_isShared_1477_ = v_isSharedCheck_1481_;
goto v_resetjp_1475_;
}
v_resetjp_1475_:
{
lean_object* v___x_1479_; 
if (v_isShared_1477_ == 0)
{
lean_ctor_set(v___x_1476_, 4, v___x_1474_);
lean_ctor_set(v___x_1476_, 3, v_l_1410_);
lean_ctor_set(v___x_1476_, 2, v_v_1409_);
lean_ctor_set(v___x_1476_, 1, v_k_1408_);
lean_ctor_set(v___x_1476_, 0, v___x_1470_);
v___x_1479_ = v___x_1476_;
goto v_reusejp_1478_;
}
else
{
lean_object* v_reuseFailAlloc_1480_; 
v_reuseFailAlloc_1480_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1480_, 0, v___x_1470_);
lean_ctor_set(v_reuseFailAlloc_1480_, 1, v_k_1408_);
lean_ctor_set(v_reuseFailAlloc_1480_, 2, v_v_1409_);
lean_ctor_set(v_reuseFailAlloc_1480_, 3, v_l_1410_);
lean_ctor_set(v_reuseFailAlloc_1480_, 4, v___x_1474_);
v___x_1479_ = v_reuseFailAlloc_1480_;
goto v_reusejp_1478_;
}
v_reusejp_1478_:
{
return v___x_1479_;
}
}
}
}
}
else
{
lean_object* v___x_1488_; lean_object* v___x_1489_; 
lean_dec_ref_known(v_l_1410_, 5);
lean_del_object(v___x_1422_);
lean_dec(v_v_1409_);
lean_dec(v_k_1408_);
lean_dec(v_size_1407_);
lean_dec_ref_known(v_r_1400_, 5);
lean_del_object(v___x_1402_);
lean_dec(v_v_1398_);
lean_dec(v_k_1397_);
v___x_1488_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__3);
v___x_1489_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0_spec__0___redArg(v___x_1488_);
return v___x_1489_;
}
}
else
{
lean_object* v___x_1490_; lean_object* v___x_1491_; 
lean_del_object(v___x_1422_);
lean_dec(v_r_1411_);
lean_dec(v_v_1409_);
lean_dec(v_k_1408_);
lean_dec(v_size_1407_);
lean_dec_ref_known(v_r_1400_, 5);
lean_del_object(v___x_1402_);
lean_dec(v_v_1398_);
lean_dec(v_k_1397_);
v___x_1490_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__4, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__4_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__4);
v___x_1491_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0_spec__0___redArg(v___x_1490_);
return v___x_1491_;
}
}
}
}
else
{
lean_object* v_size_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1502_; 
v_size_1498_ = lean_ctor_get(v_r_1400_, 0);
v___x_1499_ = lean_unsigned_to_nat(1u);
v___x_1500_ = lean_nat_add(v___x_1499_, v_size_1498_);
if (v_isShared_1403_ == 0)
{
lean_ctor_set(v___x_1402_, 3, v___x_1405_);
lean_ctor_set(v___x_1402_, 0, v___x_1500_);
v___x_1502_ = v___x_1402_;
goto v_reusejp_1501_;
}
else
{
lean_object* v_reuseFailAlloc_1503_; 
v_reuseFailAlloc_1503_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1503_, 0, v___x_1500_);
lean_ctor_set(v_reuseFailAlloc_1503_, 1, v_k_1397_);
lean_ctor_set(v_reuseFailAlloc_1503_, 2, v_v_1398_);
lean_ctor_set(v_reuseFailAlloc_1503_, 3, v___x_1405_);
lean_ctor_set(v_reuseFailAlloc_1503_, 4, v_r_1400_);
v___x_1502_ = v_reuseFailAlloc_1503_;
goto v_reusejp_1501_;
}
v_reusejp_1501_:
{
return v___x_1502_;
}
}
}
else
{
if (!lean_is_scalar(v___x_1405_))
{
lean_object* v_l_1504_; 
v_l_1504_ = lean_ctor_get(v___x_1405_, 3);
if (!lean_is_scalar(v_l_1504_))
{
lean_object* v_r_1505_; 
lean_inc_ref(v_l_1504_);
v_r_1505_ = lean_ctor_get(v___x_1405_, 4);
lean_inc(v_r_1505_);
if (!lean_is_scalar(v_r_1505_))
{
lean_object* v_size_1506_; lean_object* v_k_1507_; lean_object* v_v_1508_; lean_object* v___x_1510_; uint8_t v_isShared_1511_; uint8_t v_isSharedCheck_1522_; 
v_size_1506_ = lean_ctor_get(v___x_1405_, 0);
v_k_1507_ = lean_ctor_get(v___x_1405_, 1);
v_v_1508_ = lean_ctor_get(v___x_1405_, 2);
v_isSharedCheck_1522_ = !lean_is_exclusive(v___x_1405_);
if (v_isSharedCheck_1522_ == 0)
{
lean_object* v_unused_1523_; lean_object* v_unused_1524_; 
v_unused_1523_ = lean_ctor_get(v___x_1405_, 4);
lean_dec(v_unused_1523_);
v_unused_1524_ = lean_ctor_get(v___x_1405_, 3);
lean_dec(v_unused_1524_);
v___x_1510_ = v___x_1405_;
v_isShared_1511_ = v_isSharedCheck_1522_;
goto v_resetjp_1509_;
}
else
{
lean_inc(v_v_1508_);
lean_inc(v_k_1507_);
lean_inc(v_size_1506_);
lean_dec(v___x_1405_);
v___x_1510_ = lean_box(0);
v_isShared_1511_ = v_isSharedCheck_1522_;
goto v_resetjp_1509_;
}
v_resetjp_1509_:
{
lean_object* v_size_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1517_; 
v_size_1512_ = lean_ctor_get(v_r_1505_, 0);
v___x_1513_ = lean_unsigned_to_nat(1u);
v___x_1514_ = lean_nat_add(v___x_1513_, v_size_1506_);
lean_dec(v_size_1506_);
v___x_1515_ = lean_nat_add(v___x_1513_, v_size_1512_);
if (v_isShared_1511_ == 0)
{
lean_ctor_set(v___x_1510_, 4, v_r_1400_);
lean_ctor_set(v___x_1510_, 3, v_r_1505_);
lean_ctor_set(v___x_1510_, 2, v_v_1398_);
lean_ctor_set(v___x_1510_, 1, v_k_1397_);
lean_ctor_set(v___x_1510_, 0, v___x_1515_);
v___x_1517_ = v___x_1510_;
goto v_reusejp_1516_;
}
else
{
lean_object* v_reuseFailAlloc_1521_; 
v_reuseFailAlloc_1521_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1521_, 0, v___x_1515_);
lean_ctor_set(v_reuseFailAlloc_1521_, 1, v_k_1397_);
lean_ctor_set(v_reuseFailAlloc_1521_, 2, v_v_1398_);
lean_ctor_set(v_reuseFailAlloc_1521_, 3, v_r_1505_);
lean_ctor_set(v_reuseFailAlloc_1521_, 4, v_r_1400_);
v___x_1517_ = v_reuseFailAlloc_1521_;
goto v_reusejp_1516_;
}
v_reusejp_1516_:
{
lean_object* v___x_1519_; 
if (v_isShared_1403_ == 0)
{
lean_ctor_set(v___x_1402_, 4, v___x_1517_);
lean_ctor_set(v___x_1402_, 3, v_l_1504_);
lean_ctor_set(v___x_1402_, 2, v_v_1508_);
lean_ctor_set(v___x_1402_, 1, v_k_1507_);
lean_ctor_set(v___x_1402_, 0, v___x_1514_);
v___x_1519_ = v___x_1402_;
goto v_reusejp_1518_;
}
else
{
lean_object* v_reuseFailAlloc_1520_; 
v_reuseFailAlloc_1520_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1520_, 0, v___x_1514_);
lean_ctor_set(v_reuseFailAlloc_1520_, 1, v_k_1507_);
lean_ctor_set(v_reuseFailAlloc_1520_, 2, v_v_1508_);
lean_ctor_set(v_reuseFailAlloc_1520_, 3, v_l_1504_);
lean_ctor_set(v_reuseFailAlloc_1520_, 4, v___x_1517_);
v___x_1519_ = v_reuseFailAlloc_1520_;
goto v_reusejp_1518_;
}
v_reusejp_1518_:
{
return v___x_1519_;
}
}
}
}
else
{
lean_object* v_k_1525_; lean_object* v_v_1526_; lean_object* v___x_1528_; uint8_t v_isShared_1529_; uint8_t v_isSharedCheck_1538_; 
v_k_1525_ = lean_ctor_get(v___x_1405_, 1);
v_v_1526_ = lean_ctor_get(v___x_1405_, 2);
v_isSharedCheck_1538_ = !lean_is_exclusive(v___x_1405_);
if (v_isSharedCheck_1538_ == 0)
{
lean_object* v_unused_1539_; lean_object* v_unused_1540_; lean_object* v_unused_1541_; 
v_unused_1539_ = lean_ctor_get(v___x_1405_, 4);
lean_dec(v_unused_1539_);
v_unused_1540_ = lean_ctor_get(v___x_1405_, 3);
lean_dec(v_unused_1540_);
v_unused_1541_ = lean_ctor_get(v___x_1405_, 0);
lean_dec(v_unused_1541_);
v___x_1528_ = v___x_1405_;
v_isShared_1529_ = v_isSharedCheck_1538_;
goto v_resetjp_1527_;
}
else
{
lean_inc(v_v_1526_);
lean_inc(v_k_1525_);
lean_dec(v___x_1405_);
v___x_1528_ = lean_box(0);
v_isShared_1529_ = v_isSharedCheck_1538_;
goto v_resetjp_1527_;
}
v_resetjp_1527_:
{
lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1533_; 
v___x_1530_ = lean_unsigned_to_nat(3u);
v___x_1531_ = lean_unsigned_to_nat(1u);
if (v_isShared_1529_ == 0)
{
lean_ctor_set(v___x_1528_, 3, v_r_1505_);
lean_ctor_set(v___x_1528_, 2, v_v_1398_);
lean_ctor_set(v___x_1528_, 1, v_k_1397_);
lean_ctor_set(v___x_1528_, 0, v___x_1531_);
v___x_1533_ = v___x_1528_;
goto v_reusejp_1532_;
}
else
{
lean_object* v_reuseFailAlloc_1537_; 
v_reuseFailAlloc_1537_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1537_, 0, v___x_1531_);
lean_ctor_set(v_reuseFailAlloc_1537_, 1, v_k_1397_);
lean_ctor_set(v_reuseFailAlloc_1537_, 2, v_v_1398_);
lean_ctor_set(v_reuseFailAlloc_1537_, 3, v_r_1505_);
lean_ctor_set(v_reuseFailAlloc_1537_, 4, v_r_1505_);
v___x_1533_ = v_reuseFailAlloc_1537_;
goto v_reusejp_1532_;
}
v_reusejp_1532_:
{
lean_object* v___x_1535_; 
if (v_isShared_1403_ == 0)
{
lean_ctor_set(v___x_1402_, 4, v___x_1533_);
lean_ctor_set(v___x_1402_, 3, v_l_1504_);
lean_ctor_set(v___x_1402_, 2, v_v_1526_);
lean_ctor_set(v___x_1402_, 1, v_k_1525_);
lean_ctor_set(v___x_1402_, 0, v___x_1530_);
v___x_1535_ = v___x_1402_;
goto v_reusejp_1534_;
}
else
{
lean_object* v_reuseFailAlloc_1536_; 
v_reuseFailAlloc_1536_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1536_, 0, v___x_1530_);
lean_ctor_set(v_reuseFailAlloc_1536_, 1, v_k_1525_);
lean_ctor_set(v_reuseFailAlloc_1536_, 2, v_v_1526_);
lean_ctor_set(v_reuseFailAlloc_1536_, 3, v_l_1504_);
lean_ctor_set(v_reuseFailAlloc_1536_, 4, v___x_1533_);
v___x_1535_ = v_reuseFailAlloc_1536_;
goto v_reusejp_1534_;
}
v_reusejp_1534_:
{
return v___x_1535_;
}
}
}
}
}
else
{
lean_object* v_r_1542_; 
v_r_1542_ = lean_ctor_get(v___x_1405_, 4);
lean_inc(v_r_1542_);
if (!lean_is_scalar(v_r_1542_))
{
lean_object* v_k_1543_; lean_object* v_v_1544_; lean_object* v___x_1546_; uint8_t v_isShared_1547_; uint8_t v_isSharedCheck_1568_; 
lean_inc(v_l_1504_);
v_k_1543_ = lean_ctor_get(v___x_1405_, 1);
v_v_1544_ = lean_ctor_get(v___x_1405_, 2);
v_isSharedCheck_1568_ = !lean_is_exclusive(v___x_1405_);
if (v_isSharedCheck_1568_ == 0)
{
lean_object* v_unused_1569_; lean_object* v_unused_1570_; lean_object* v_unused_1571_; 
v_unused_1569_ = lean_ctor_get(v___x_1405_, 4);
lean_dec(v_unused_1569_);
v_unused_1570_ = lean_ctor_get(v___x_1405_, 3);
lean_dec(v_unused_1570_);
v_unused_1571_ = lean_ctor_get(v___x_1405_, 0);
lean_dec(v_unused_1571_);
v___x_1546_ = v___x_1405_;
v_isShared_1547_ = v_isSharedCheck_1568_;
goto v_resetjp_1545_;
}
else
{
lean_inc(v_v_1544_);
lean_inc(v_k_1543_);
lean_dec(v___x_1405_);
v___x_1546_ = lean_box(0);
v_isShared_1547_ = v_isSharedCheck_1568_;
goto v_resetjp_1545_;
}
v_resetjp_1545_:
{
lean_object* v_k_1548_; lean_object* v_v_1549_; lean_object* v___x_1551_; uint8_t v_isShared_1552_; uint8_t v_isSharedCheck_1564_; 
v_k_1548_ = lean_ctor_get(v_r_1542_, 1);
v_v_1549_ = lean_ctor_get(v_r_1542_, 2);
v_isSharedCheck_1564_ = !lean_is_exclusive(v_r_1542_);
if (v_isSharedCheck_1564_ == 0)
{
lean_object* v_unused_1565_; lean_object* v_unused_1566_; lean_object* v_unused_1567_; 
v_unused_1565_ = lean_ctor_get(v_r_1542_, 4);
lean_dec(v_unused_1565_);
v_unused_1566_ = lean_ctor_get(v_r_1542_, 3);
lean_dec(v_unused_1566_);
v_unused_1567_ = lean_ctor_get(v_r_1542_, 0);
lean_dec(v_unused_1567_);
v___x_1551_ = v_r_1542_;
v_isShared_1552_ = v_isSharedCheck_1564_;
goto v_resetjp_1550_;
}
else
{
lean_inc(v_v_1549_);
lean_inc(v_k_1548_);
lean_dec(v_r_1542_);
v___x_1551_ = lean_box(0);
v_isShared_1552_ = v_isSharedCheck_1564_;
goto v_resetjp_1550_;
}
v_resetjp_1550_:
{
lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1556_; 
v___x_1553_ = lean_unsigned_to_nat(3u);
v___x_1554_ = lean_unsigned_to_nat(1u);
if (v_isShared_1552_ == 0)
{
lean_ctor_set(v___x_1551_, 4, v_l_1504_);
lean_ctor_set(v___x_1551_, 3, v_l_1504_);
lean_ctor_set(v___x_1551_, 2, v_v_1544_);
lean_ctor_set(v___x_1551_, 1, v_k_1543_);
lean_ctor_set(v___x_1551_, 0, v___x_1554_);
v___x_1556_ = v___x_1551_;
goto v_reusejp_1555_;
}
else
{
lean_object* v_reuseFailAlloc_1563_; 
v_reuseFailAlloc_1563_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1563_, 0, v___x_1554_);
lean_ctor_set(v_reuseFailAlloc_1563_, 1, v_k_1543_);
lean_ctor_set(v_reuseFailAlloc_1563_, 2, v_v_1544_);
lean_ctor_set(v_reuseFailAlloc_1563_, 3, v_l_1504_);
lean_ctor_set(v_reuseFailAlloc_1563_, 4, v_l_1504_);
v___x_1556_ = v_reuseFailAlloc_1563_;
goto v_reusejp_1555_;
}
v_reusejp_1555_:
{
lean_object* v___x_1558_; 
if (v_isShared_1547_ == 0)
{
lean_ctor_set(v___x_1546_, 4, v_l_1504_);
lean_ctor_set(v___x_1546_, 2, v_v_1398_);
lean_ctor_set(v___x_1546_, 1, v_k_1397_);
lean_ctor_set(v___x_1546_, 0, v___x_1554_);
v___x_1558_ = v___x_1546_;
goto v_reusejp_1557_;
}
else
{
lean_object* v_reuseFailAlloc_1562_; 
v_reuseFailAlloc_1562_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1562_, 0, v___x_1554_);
lean_ctor_set(v_reuseFailAlloc_1562_, 1, v_k_1397_);
lean_ctor_set(v_reuseFailAlloc_1562_, 2, v_v_1398_);
lean_ctor_set(v_reuseFailAlloc_1562_, 3, v_l_1504_);
lean_ctor_set(v_reuseFailAlloc_1562_, 4, v_l_1504_);
v___x_1558_ = v_reuseFailAlloc_1562_;
goto v_reusejp_1557_;
}
v_reusejp_1557_:
{
lean_object* v___x_1560_; 
if (v_isShared_1403_ == 0)
{
lean_ctor_set(v___x_1402_, 4, v___x_1558_);
lean_ctor_set(v___x_1402_, 3, v___x_1556_);
lean_ctor_set(v___x_1402_, 2, v_v_1549_);
lean_ctor_set(v___x_1402_, 1, v_k_1548_);
lean_ctor_set(v___x_1402_, 0, v___x_1553_);
v___x_1560_ = v___x_1402_;
goto v_reusejp_1559_;
}
else
{
lean_object* v_reuseFailAlloc_1561_; 
v_reuseFailAlloc_1561_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1561_, 0, v___x_1553_);
lean_ctor_set(v_reuseFailAlloc_1561_, 1, v_k_1548_);
lean_ctor_set(v_reuseFailAlloc_1561_, 2, v_v_1549_);
lean_ctor_set(v_reuseFailAlloc_1561_, 3, v___x_1556_);
lean_ctor_set(v_reuseFailAlloc_1561_, 4, v___x_1558_);
v___x_1560_ = v_reuseFailAlloc_1561_;
goto v_reusejp_1559_;
}
v_reusejp_1559_:
{
return v___x_1560_;
}
}
}
}
}
}
else
{
lean_object* v___x_1572_; lean_object* v___x_1574_; 
v___x_1572_ = lean_unsigned_to_nat(2u);
if (v_isShared_1403_ == 0)
{
lean_ctor_set(v___x_1402_, 4, v_r_1542_);
lean_ctor_set(v___x_1402_, 3, v___x_1405_);
lean_ctor_set(v___x_1402_, 0, v___x_1572_);
v___x_1574_ = v___x_1402_;
goto v_reusejp_1573_;
}
else
{
lean_object* v_reuseFailAlloc_1575_; 
v_reuseFailAlloc_1575_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1575_, 0, v___x_1572_);
lean_ctor_set(v_reuseFailAlloc_1575_, 1, v_k_1397_);
lean_ctor_set(v_reuseFailAlloc_1575_, 2, v_v_1398_);
lean_ctor_set(v_reuseFailAlloc_1575_, 3, v___x_1405_);
lean_ctor_set(v_reuseFailAlloc_1575_, 4, v_r_1542_);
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
else
{
lean_object* v___x_1576_; lean_object* v___x_1578_; 
v___x_1576_ = lean_unsigned_to_nat(1u);
if (v_isShared_1403_ == 0)
{
lean_ctor_set(v___x_1402_, 4, v___x_1405_);
lean_ctor_set(v___x_1402_, 3, v___x_1405_);
lean_ctor_set(v___x_1402_, 0, v___x_1576_);
v___x_1578_ = v___x_1402_;
goto v_reusejp_1577_;
}
else
{
lean_object* v_reuseFailAlloc_1579_; 
v_reuseFailAlloc_1579_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1579_, 0, v___x_1576_);
lean_ctor_set(v_reuseFailAlloc_1579_, 1, v_k_1397_);
lean_ctor_set(v_reuseFailAlloc_1579_, 2, v_v_1398_);
lean_ctor_set(v_reuseFailAlloc_1579_, 3, v___x_1405_);
lean_ctor_set(v_reuseFailAlloc_1579_, 4, v___x_1405_);
v___x_1578_ = v_reuseFailAlloc_1579_;
goto v_reusejp_1577_;
}
v_reusejp_1577_:
{
return v___x_1578_;
}
}
}
}
case 1:
{
lean_object* v___x_1581_; 
lean_dec(v_v_1398_);
lean_dec(v_k_1397_);
if (v_isShared_1403_ == 0)
{
lean_ctor_set(v___x_1402_, 2, v_v_1394_);
lean_ctor_set(v___x_1402_, 1, v_k_1393_);
v___x_1581_ = v___x_1402_;
goto v_reusejp_1580_;
}
else
{
lean_object* v_reuseFailAlloc_1582_; 
v_reuseFailAlloc_1582_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1582_, 0, v_size_1396_);
lean_ctor_set(v_reuseFailAlloc_1582_, 1, v_k_1393_);
lean_ctor_set(v_reuseFailAlloc_1582_, 2, v_v_1394_);
lean_ctor_set(v_reuseFailAlloc_1582_, 3, v_l_1399_);
lean_ctor_set(v_reuseFailAlloc_1582_, 4, v_r_1400_);
v___x_1581_ = v_reuseFailAlloc_1582_;
goto v_reusejp_1580_;
}
v_reusejp_1580_:
{
return v___x_1581_;
}
}
case 2:
{
lean_object* v___x_1583_; 
lean_dec(v_size_1396_);
v___x_1583_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg(v_k_1393_, v_v_1394_, v_r_1400_);
if (!lean_is_scalar(v_l_1399_))
{
if (!lean_is_scalar(v___x_1583_))
{
lean_object* v_size_1584_; lean_object* v_size_1585_; lean_object* v_k_1586_; lean_object* v_v_1587_; lean_object* v_l_1588_; lean_object* v_r_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; uint8_t v___x_1592_; 
v_size_1584_ = lean_ctor_get(v_l_1399_, 0);
v_size_1585_ = lean_ctor_get(v___x_1583_, 0);
v_k_1586_ = lean_ctor_get(v___x_1583_, 1);
v_v_1587_ = lean_ctor_get(v___x_1583_, 2);
v_l_1588_ = lean_ctor_get(v___x_1583_, 3);
lean_inc(v_l_1588_);
v_r_1589_ = lean_ctor_get(v___x_1583_, 4);
v___x_1590_ = lean_unsigned_to_nat(3u);
v___x_1591_ = lean_nat_mul(v___x_1590_, v_size_1584_);
v___x_1592_ = lean_nat_dec_lt(v___x_1591_, v_size_1585_);
lean_dec(v___x_1591_);
if (v___x_1592_ == 0)
{
lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1597_; 
lean_dec(v_l_1588_);
v___x_1593_ = lean_unsigned_to_nat(1u);
v___x_1594_ = lean_nat_add(v___x_1593_, v_size_1584_);
v___x_1595_ = lean_nat_add(v___x_1594_, v_size_1585_);
lean_dec(v___x_1594_);
if (v_isShared_1403_ == 0)
{
lean_ctor_set(v___x_1402_, 4, v___x_1583_);
lean_ctor_set(v___x_1402_, 0, v___x_1595_);
v___x_1597_ = v___x_1402_;
goto v_reusejp_1596_;
}
else
{
lean_object* v_reuseFailAlloc_1598_; 
v_reuseFailAlloc_1598_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1598_, 0, v___x_1595_);
lean_ctor_set(v_reuseFailAlloc_1598_, 1, v_k_1397_);
lean_ctor_set(v_reuseFailAlloc_1598_, 2, v_v_1398_);
lean_ctor_set(v_reuseFailAlloc_1598_, 3, v_l_1399_);
lean_ctor_set(v_reuseFailAlloc_1598_, 4, v___x_1583_);
v___x_1597_ = v_reuseFailAlloc_1598_;
goto v_reusejp_1596_;
}
v_reusejp_1596_:
{
return v___x_1597_;
}
}
else
{
lean_object* v___x_1600_; uint8_t v_isShared_1601_; uint8_t v_isSharedCheck_1668_; 
lean_inc(v_r_1589_);
lean_inc(v_v_1587_);
lean_inc(v_k_1586_);
lean_inc(v_size_1585_);
v_isSharedCheck_1668_ = !lean_is_exclusive(v___x_1583_);
if (v_isSharedCheck_1668_ == 0)
{
lean_object* v_unused_1669_; lean_object* v_unused_1670_; lean_object* v_unused_1671_; lean_object* v_unused_1672_; lean_object* v_unused_1673_; 
v_unused_1669_ = lean_ctor_get(v___x_1583_, 4);
lean_dec(v_unused_1669_);
v_unused_1670_ = lean_ctor_get(v___x_1583_, 3);
lean_dec(v_unused_1670_);
v_unused_1671_ = lean_ctor_get(v___x_1583_, 2);
lean_dec(v_unused_1671_);
v_unused_1672_ = lean_ctor_get(v___x_1583_, 1);
lean_dec(v_unused_1672_);
v_unused_1673_ = lean_ctor_get(v___x_1583_, 0);
lean_dec(v_unused_1673_);
v___x_1600_ = v___x_1583_;
v_isShared_1601_ = v_isSharedCheck_1668_;
goto v_resetjp_1599_;
}
else
{
lean_dec(v___x_1583_);
v___x_1600_ = lean_box(0);
v_isShared_1601_ = v_isSharedCheck_1668_;
goto v_resetjp_1599_;
}
v_resetjp_1599_:
{
if (!lean_is_scalar(v_l_1588_))
{
if (!lean_is_scalar(v_r_1589_))
{
lean_object* v_size_1602_; lean_object* v_k_1603_; lean_object* v_v_1604_; lean_object* v_l_1605_; lean_object* v_r_1606_; lean_object* v_size_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; uint8_t v___x_1610_; 
v_size_1602_ = lean_ctor_get(v_l_1588_, 0);
v_k_1603_ = lean_ctor_get(v_l_1588_, 1);
v_v_1604_ = lean_ctor_get(v_l_1588_, 2);
v_l_1605_ = lean_ctor_get(v_l_1588_, 3);
v_r_1606_ = lean_ctor_get(v_l_1588_, 4);
v_size_1607_ = lean_ctor_get(v_r_1589_, 0);
v___x_1608_ = lean_unsigned_to_nat(2u);
v___x_1609_ = lean_nat_mul(v___x_1608_, v_size_1607_);
v___x_1610_ = lean_nat_dec_lt(v_size_1602_, v___x_1609_);
lean_dec(v___x_1609_);
if (v___x_1610_ == 0)
{
lean_object* v___x_1612_; uint8_t v_isShared_1613_; uint8_t v_isSharedCheck_1639_; 
lean_inc(v_r_1606_);
lean_inc(v_l_1605_);
lean_inc(v_v_1604_);
lean_inc(v_k_1603_);
v_isSharedCheck_1639_ = !lean_is_exclusive(v_l_1588_);
if (v_isSharedCheck_1639_ == 0)
{
lean_object* v_unused_1640_; lean_object* v_unused_1641_; lean_object* v_unused_1642_; lean_object* v_unused_1643_; lean_object* v_unused_1644_; 
v_unused_1640_ = lean_ctor_get(v_l_1588_, 4);
lean_dec(v_unused_1640_);
v_unused_1641_ = lean_ctor_get(v_l_1588_, 3);
lean_dec(v_unused_1641_);
v_unused_1642_ = lean_ctor_get(v_l_1588_, 2);
lean_dec(v_unused_1642_);
v_unused_1643_ = lean_ctor_get(v_l_1588_, 1);
lean_dec(v_unused_1643_);
v_unused_1644_ = lean_ctor_get(v_l_1588_, 0);
lean_dec(v_unused_1644_);
v___x_1612_ = v_l_1588_;
v_isShared_1613_ = v_isSharedCheck_1639_;
goto v_resetjp_1611_;
}
else
{
lean_dec(v_l_1588_);
v___x_1612_ = lean_box(0);
v_isShared_1613_ = v_isSharedCheck_1639_;
goto v_resetjp_1611_;
}
v_resetjp_1611_:
{
lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; lean_object* v___y_1618_; lean_object* v___y_1619_; lean_object* v___y_1620_; lean_object* v___y_1629_; 
v___x_1614_ = lean_unsigned_to_nat(1u);
v___x_1615_ = lean_nat_add(v___x_1614_, v_size_1584_);
v___x_1616_ = lean_nat_add(v___x_1615_, v_size_1585_);
lean_dec(v_size_1585_);
if (!lean_is_scalar(v_l_1605_))
{
lean_object* v_size_1637_; 
v_size_1637_ = lean_ctor_get(v_l_1605_, 0);
lean_inc(v_size_1637_);
v___y_1629_ = v_size_1637_;
goto v___jp_1628_;
}
else
{
lean_object* v___x_1638_; 
v___x_1638_ = lean_unsigned_to_nat(0u);
v___y_1629_ = v___x_1638_;
goto v___jp_1628_;
}
v___jp_1617_:
{
lean_object* v___x_1621_; lean_object* v___x_1623_; 
v___x_1621_ = lean_nat_add(v___y_1618_, v___y_1620_);
lean_dec(v___y_1620_);
lean_dec(v___y_1618_);
if (v_isShared_1613_ == 0)
{
lean_ctor_set(v___x_1612_, 4, v_r_1589_);
lean_ctor_set(v___x_1612_, 3, v_r_1606_);
lean_ctor_set(v___x_1612_, 2, v_v_1587_);
lean_ctor_set(v___x_1612_, 1, v_k_1586_);
lean_ctor_set(v___x_1612_, 0, v___x_1621_);
v___x_1623_ = v___x_1612_;
goto v_reusejp_1622_;
}
else
{
lean_object* v_reuseFailAlloc_1627_; 
v_reuseFailAlloc_1627_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1627_, 0, v___x_1621_);
lean_ctor_set(v_reuseFailAlloc_1627_, 1, v_k_1586_);
lean_ctor_set(v_reuseFailAlloc_1627_, 2, v_v_1587_);
lean_ctor_set(v_reuseFailAlloc_1627_, 3, v_r_1606_);
lean_ctor_set(v_reuseFailAlloc_1627_, 4, v_r_1589_);
v___x_1623_ = v_reuseFailAlloc_1627_;
goto v_reusejp_1622_;
}
v_reusejp_1622_:
{
lean_object* v___x_1625_; 
if (v_isShared_1601_ == 0)
{
lean_ctor_set(v___x_1600_, 4, v___x_1623_);
lean_ctor_set(v___x_1600_, 3, v___y_1619_);
lean_ctor_set(v___x_1600_, 2, v_v_1604_);
lean_ctor_set(v___x_1600_, 1, v_k_1603_);
lean_ctor_set(v___x_1600_, 0, v___x_1616_);
v___x_1625_ = v___x_1600_;
goto v_reusejp_1624_;
}
else
{
lean_object* v_reuseFailAlloc_1626_; 
v_reuseFailAlloc_1626_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1626_, 0, v___x_1616_);
lean_ctor_set(v_reuseFailAlloc_1626_, 1, v_k_1603_);
lean_ctor_set(v_reuseFailAlloc_1626_, 2, v_v_1604_);
lean_ctor_set(v_reuseFailAlloc_1626_, 3, v___y_1619_);
lean_ctor_set(v_reuseFailAlloc_1626_, 4, v___x_1623_);
v___x_1625_ = v_reuseFailAlloc_1626_;
goto v_reusejp_1624_;
}
v_reusejp_1624_:
{
return v___x_1625_;
}
}
}
v___jp_1628_:
{
lean_object* v___x_1630_; lean_object* v___x_1632_; 
v___x_1630_ = lean_nat_add(v___x_1615_, v___y_1629_);
lean_dec(v___y_1629_);
lean_dec(v___x_1615_);
if (v_isShared_1403_ == 0)
{
lean_ctor_set(v___x_1402_, 4, v_l_1605_);
lean_ctor_set(v___x_1402_, 0, v___x_1630_);
v___x_1632_ = v___x_1402_;
goto v_reusejp_1631_;
}
else
{
lean_object* v_reuseFailAlloc_1636_; 
v_reuseFailAlloc_1636_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1636_, 0, v___x_1630_);
lean_ctor_set(v_reuseFailAlloc_1636_, 1, v_k_1397_);
lean_ctor_set(v_reuseFailAlloc_1636_, 2, v_v_1398_);
lean_ctor_set(v_reuseFailAlloc_1636_, 3, v_l_1399_);
lean_ctor_set(v_reuseFailAlloc_1636_, 4, v_l_1605_);
v___x_1632_ = v_reuseFailAlloc_1636_;
goto v_reusejp_1631_;
}
v_reusejp_1631_:
{
lean_object* v___x_1633_; 
v___x_1633_ = lean_nat_add(v___x_1614_, v_size_1607_);
if (!lean_is_scalar(v_r_1606_))
{
lean_object* v_size_1634_; 
v_size_1634_ = lean_ctor_get(v_r_1606_, 0);
lean_inc(v_size_1634_);
v___y_1618_ = v___x_1633_;
v___y_1619_ = v___x_1632_;
v___y_1620_ = v_size_1634_;
goto v___jp_1617_;
}
else
{
lean_object* v___x_1635_; 
v___x_1635_ = lean_unsigned_to_nat(0u);
v___y_1618_ = v___x_1633_;
v___y_1619_ = v___x_1632_;
v___y_1620_ = v___x_1635_;
goto v___jp_1617_;
}
}
}
}
}
else
{
lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1650_; 
lean_del_object(v___x_1402_);
v___x_1645_ = lean_unsigned_to_nat(1u);
v___x_1646_ = lean_nat_add(v___x_1645_, v_size_1584_);
v___x_1647_ = lean_nat_add(v___x_1646_, v_size_1585_);
lean_dec(v_size_1585_);
v___x_1648_ = lean_nat_add(v___x_1646_, v_size_1602_);
lean_dec(v___x_1646_);
lean_inc_ref(v_l_1399_);
if (v_isShared_1601_ == 0)
{
lean_ctor_set(v___x_1600_, 4, v_l_1588_);
lean_ctor_set(v___x_1600_, 3, v_l_1399_);
lean_ctor_set(v___x_1600_, 2, v_v_1398_);
lean_ctor_set(v___x_1600_, 1, v_k_1397_);
lean_ctor_set(v___x_1600_, 0, v___x_1648_);
v___x_1650_ = v___x_1600_;
goto v_reusejp_1649_;
}
else
{
lean_object* v_reuseFailAlloc_1663_; 
v_reuseFailAlloc_1663_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1663_, 0, v___x_1648_);
lean_ctor_set(v_reuseFailAlloc_1663_, 1, v_k_1397_);
lean_ctor_set(v_reuseFailAlloc_1663_, 2, v_v_1398_);
lean_ctor_set(v_reuseFailAlloc_1663_, 3, v_l_1399_);
lean_ctor_set(v_reuseFailAlloc_1663_, 4, v_l_1588_);
v___x_1650_ = v_reuseFailAlloc_1663_;
goto v_reusejp_1649_;
}
v_reusejp_1649_:
{
lean_object* v___x_1652_; uint8_t v_isShared_1653_; uint8_t v_isSharedCheck_1657_; 
v_isSharedCheck_1657_ = !lean_is_exclusive(v_l_1399_);
if (v_isSharedCheck_1657_ == 0)
{
lean_object* v_unused_1658_; lean_object* v_unused_1659_; lean_object* v_unused_1660_; lean_object* v_unused_1661_; lean_object* v_unused_1662_; 
v_unused_1658_ = lean_ctor_get(v_l_1399_, 4);
lean_dec(v_unused_1658_);
v_unused_1659_ = lean_ctor_get(v_l_1399_, 3);
lean_dec(v_unused_1659_);
v_unused_1660_ = lean_ctor_get(v_l_1399_, 2);
lean_dec(v_unused_1660_);
v_unused_1661_ = lean_ctor_get(v_l_1399_, 1);
lean_dec(v_unused_1661_);
v_unused_1662_ = lean_ctor_get(v_l_1399_, 0);
lean_dec(v_unused_1662_);
v___x_1652_ = v_l_1399_;
v_isShared_1653_ = v_isSharedCheck_1657_;
goto v_resetjp_1651_;
}
else
{
lean_dec(v_l_1399_);
v___x_1652_ = lean_box(0);
v_isShared_1653_ = v_isSharedCheck_1657_;
goto v_resetjp_1651_;
}
v_resetjp_1651_:
{
lean_object* v___x_1655_; 
if (v_isShared_1653_ == 0)
{
lean_ctor_set(v___x_1652_, 4, v_r_1589_);
lean_ctor_set(v___x_1652_, 3, v___x_1650_);
lean_ctor_set(v___x_1652_, 2, v_v_1587_);
lean_ctor_set(v___x_1652_, 1, v_k_1586_);
lean_ctor_set(v___x_1652_, 0, v___x_1647_);
v___x_1655_ = v___x_1652_;
goto v_reusejp_1654_;
}
else
{
lean_object* v_reuseFailAlloc_1656_; 
v_reuseFailAlloc_1656_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1656_, 0, v___x_1647_);
lean_ctor_set(v_reuseFailAlloc_1656_, 1, v_k_1586_);
lean_ctor_set(v_reuseFailAlloc_1656_, 2, v_v_1587_);
lean_ctor_set(v_reuseFailAlloc_1656_, 3, v___x_1650_);
lean_ctor_set(v_reuseFailAlloc_1656_, 4, v_r_1589_);
v___x_1655_ = v_reuseFailAlloc_1656_;
goto v_reusejp_1654_;
}
v_reusejp_1654_:
{
return v___x_1655_;
}
}
}
}
}
else
{
lean_object* v___x_1664_; lean_object* v___x_1665_; 
lean_dec_ref_known(v_l_1588_, 5);
lean_del_object(v___x_1600_);
lean_dec(v_v_1587_);
lean_dec(v_k_1586_);
lean_dec(v_size_1585_);
lean_dec_ref_known(v_l_1399_, 5);
lean_del_object(v___x_1402_);
lean_dec(v_v_1398_);
lean_dec(v_k_1397_);
v___x_1664_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__7, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__7_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__7);
v___x_1665_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0_spec__0___redArg(v___x_1664_);
return v___x_1665_;
}
}
else
{
lean_object* v___x_1666_; lean_object* v___x_1667_; 
lean_del_object(v___x_1600_);
lean_dec(v_r_1589_);
lean_dec(v_v_1587_);
lean_dec(v_k_1586_);
lean_dec(v_size_1585_);
lean_dec_ref_known(v_l_1399_, 5);
lean_del_object(v___x_1402_);
lean_dec(v_v_1398_);
lean_dec(v_k_1397_);
v___x_1666_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__8, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg___closed__8);
v___x_1667_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0_spec__0___redArg(v___x_1666_);
return v___x_1667_;
}
}
}
}
else
{
lean_object* v_size_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1678_; 
v_size_1674_ = lean_ctor_get(v_l_1399_, 0);
v___x_1675_ = lean_unsigned_to_nat(1u);
v___x_1676_ = lean_nat_add(v___x_1675_, v_size_1674_);
if (v_isShared_1403_ == 0)
{
lean_ctor_set(v___x_1402_, 4, v___x_1583_);
lean_ctor_set(v___x_1402_, 0, v___x_1676_);
v___x_1678_ = v___x_1402_;
goto v_reusejp_1677_;
}
else
{
lean_object* v_reuseFailAlloc_1679_; 
v_reuseFailAlloc_1679_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1679_, 0, v___x_1676_);
lean_ctor_set(v_reuseFailAlloc_1679_, 1, v_k_1397_);
lean_ctor_set(v_reuseFailAlloc_1679_, 2, v_v_1398_);
lean_ctor_set(v_reuseFailAlloc_1679_, 3, v_l_1399_);
lean_ctor_set(v_reuseFailAlloc_1679_, 4, v___x_1583_);
v___x_1678_ = v_reuseFailAlloc_1679_;
goto v_reusejp_1677_;
}
v_reusejp_1677_:
{
return v___x_1678_;
}
}
}
else
{
if (!lean_is_scalar(v___x_1583_))
{
lean_object* v_l_1680_; 
v_l_1680_ = lean_ctor_get(v___x_1583_, 3);
lean_inc(v_l_1680_);
if (!lean_is_scalar(v_l_1680_))
{
lean_object* v_r_1681_; 
v_r_1681_ = lean_ctor_get(v___x_1583_, 4);
lean_inc(v_r_1681_);
if (!lean_is_scalar(v_r_1681_))
{
lean_object* v_size_1682_; lean_object* v_k_1683_; lean_object* v_v_1684_; lean_object* v___x_1686_; uint8_t v_isShared_1687_; uint8_t v_isSharedCheck_1698_; 
v_size_1682_ = lean_ctor_get(v___x_1583_, 0);
v_k_1683_ = lean_ctor_get(v___x_1583_, 1);
v_v_1684_ = lean_ctor_get(v___x_1583_, 2);
v_isSharedCheck_1698_ = !lean_is_exclusive(v___x_1583_);
if (v_isSharedCheck_1698_ == 0)
{
lean_object* v_unused_1699_; lean_object* v_unused_1700_; 
v_unused_1699_ = lean_ctor_get(v___x_1583_, 4);
lean_dec(v_unused_1699_);
v_unused_1700_ = lean_ctor_get(v___x_1583_, 3);
lean_dec(v_unused_1700_);
v___x_1686_ = v___x_1583_;
v_isShared_1687_ = v_isSharedCheck_1698_;
goto v_resetjp_1685_;
}
else
{
lean_inc(v_v_1684_);
lean_inc(v_k_1683_);
lean_inc(v_size_1682_);
lean_dec(v___x_1583_);
v___x_1686_ = lean_box(0);
v_isShared_1687_ = v_isSharedCheck_1698_;
goto v_resetjp_1685_;
}
v_resetjp_1685_:
{
lean_object* v_size_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1693_; 
v_size_1688_ = lean_ctor_get(v_l_1680_, 0);
v___x_1689_ = lean_unsigned_to_nat(1u);
v___x_1690_ = lean_nat_add(v___x_1689_, v_size_1682_);
lean_dec(v_size_1682_);
v___x_1691_ = lean_nat_add(v___x_1689_, v_size_1688_);
if (v_isShared_1687_ == 0)
{
lean_ctor_set(v___x_1686_, 4, v_l_1680_);
lean_ctor_set(v___x_1686_, 3, v_l_1399_);
lean_ctor_set(v___x_1686_, 2, v_v_1398_);
lean_ctor_set(v___x_1686_, 1, v_k_1397_);
lean_ctor_set(v___x_1686_, 0, v___x_1691_);
v___x_1693_ = v___x_1686_;
goto v_reusejp_1692_;
}
else
{
lean_object* v_reuseFailAlloc_1697_; 
v_reuseFailAlloc_1697_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1697_, 0, v___x_1691_);
lean_ctor_set(v_reuseFailAlloc_1697_, 1, v_k_1397_);
lean_ctor_set(v_reuseFailAlloc_1697_, 2, v_v_1398_);
lean_ctor_set(v_reuseFailAlloc_1697_, 3, v_l_1399_);
lean_ctor_set(v_reuseFailAlloc_1697_, 4, v_l_1680_);
v___x_1693_ = v_reuseFailAlloc_1697_;
goto v_reusejp_1692_;
}
v_reusejp_1692_:
{
lean_object* v___x_1695_; 
if (v_isShared_1403_ == 0)
{
lean_ctor_set(v___x_1402_, 4, v_r_1681_);
lean_ctor_set(v___x_1402_, 3, v___x_1693_);
lean_ctor_set(v___x_1402_, 2, v_v_1684_);
lean_ctor_set(v___x_1402_, 1, v_k_1683_);
lean_ctor_set(v___x_1402_, 0, v___x_1690_);
v___x_1695_ = v___x_1402_;
goto v_reusejp_1694_;
}
else
{
lean_object* v_reuseFailAlloc_1696_; 
v_reuseFailAlloc_1696_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1696_, 0, v___x_1690_);
lean_ctor_set(v_reuseFailAlloc_1696_, 1, v_k_1683_);
lean_ctor_set(v_reuseFailAlloc_1696_, 2, v_v_1684_);
lean_ctor_set(v_reuseFailAlloc_1696_, 3, v___x_1693_);
lean_ctor_set(v_reuseFailAlloc_1696_, 4, v_r_1681_);
v___x_1695_ = v_reuseFailAlloc_1696_;
goto v_reusejp_1694_;
}
v_reusejp_1694_:
{
return v___x_1695_;
}
}
}
}
else
{
lean_object* v_k_1701_; lean_object* v_v_1702_; lean_object* v___x_1704_; uint8_t v_isShared_1705_; uint8_t v_isSharedCheck_1726_; 
v_k_1701_ = lean_ctor_get(v___x_1583_, 1);
v_v_1702_ = lean_ctor_get(v___x_1583_, 2);
v_isSharedCheck_1726_ = !lean_is_exclusive(v___x_1583_);
if (v_isSharedCheck_1726_ == 0)
{
lean_object* v_unused_1727_; lean_object* v_unused_1728_; lean_object* v_unused_1729_; 
v_unused_1727_ = lean_ctor_get(v___x_1583_, 4);
lean_dec(v_unused_1727_);
v_unused_1728_ = lean_ctor_get(v___x_1583_, 3);
lean_dec(v_unused_1728_);
v_unused_1729_ = lean_ctor_get(v___x_1583_, 0);
lean_dec(v_unused_1729_);
v___x_1704_ = v___x_1583_;
v_isShared_1705_ = v_isSharedCheck_1726_;
goto v_resetjp_1703_;
}
else
{
lean_inc(v_v_1702_);
lean_inc(v_k_1701_);
lean_dec(v___x_1583_);
v___x_1704_ = lean_box(0);
v_isShared_1705_ = v_isSharedCheck_1726_;
goto v_resetjp_1703_;
}
v_resetjp_1703_:
{
lean_object* v_k_1706_; lean_object* v_v_1707_; lean_object* v___x_1709_; uint8_t v_isShared_1710_; uint8_t v_isSharedCheck_1722_; 
v_k_1706_ = lean_ctor_get(v_l_1680_, 1);
v_v_1707_ = lean_ctor_get(v_l_1680_, 2);
v_isSharedCheck_1722_ = !lean_is_exclusive(v_l_1680_);
if (v_isSharedCheck_1722_ == 0)
{
lean_object* v_unused_1723_; lean_object* v_unused_1724_; lean_object* v_unused_1725_; 
v_unused_1723_ = lean_ctor_get(v_l_1680_, 4);
lean_dec(v_unused_1723_);
v_unused_1724_ = lean_ctor_get(v_l_1680_, 3);
lean_dec(v_unused_1724_);
v_unused_1725_ = lean_ctor_get(v_l_1680_, 0);
lean_dec(v_unused_1725_);
v___x_1709_ = v_l_1680_;
v_isShared_1710_ = v_isSharedCheck_1722_;
goto v_resetjp_1708_;
}
else
{
lean_inc(v_v_1707_);
lean_inc(v_k_1706_);
lean_dec(v_l_1680_);
v___x_1709_ = lean_box(0);
v_isShared_1710_ = v_isSharedCheck_1722_;
goto v_resetjp_1708_;
}
v_resetjp_1708_:
{
lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1714_; 
v___x_1711_ = lean_unsigned_to_nat(3u);
v___x_1712_ = lean_unsigned_to_nat(1u);
if (v_isShared_1710_ == 0)
{
lean_ctor_set(v___x_1709_, 4, v_r_1681_);
lean_ctor_set(v___x_1709_, 3, v_r_1681_);
lean_ctor_set(v___x_1709_, 2, v_v_1398_);
lean_ctor_set(v___x_1709_, 1, v_k_1397_);
lean_ctor_set(v___x_1709_, 0, v___x_1712_);
v___x_1714_ = v___x_1709_;
goto v_reusejp_1713_;
}
else
{
lean_object* v_reuseFailAlloc_1721_; 
v_reuseFailAlloc_1721_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1721_, 0, v___x_1712_);
lean_ctor_set(v_reuseFailAlloc_1721_, 1, v_k_1397_);
lean_ctor_set(v_reuseFailAlloc_1721_, 2, v_v_1398_);
lean_ctor_set(v_reuseFailAlloc_1721_, 3, v_r_1681_);
lean_ctor_set(v_reuseFailAlloc_1721_, 4, v_r_1681_);
v___x_1714_ = v_reuseFailAlloc_1721_;
goto v_reusejp_1713_;
}
v_reusejp_1713_:
{
lean_object* v___x_1716_; 
if (v_isShared_1705_ == 0)
{
lean_ctor_set(v___x_1704_, 3, v_r_1681_);
lean_ctor_set(v___x_1704_, 0, v___x_1712_);
v___x_1716_ = v___x_1704_;
goto v_reusejp_1715_;
}
else
{
lean_object* v_reuseFailAlloc_1720_; 
v_reuseFailAlloc_1720_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1720_, 0, v___x_1712_);
lean_ctor_set(v_reuseFailAlloc_1720_, 1, v_k_1701_);
lean_ctor_set(v_reuseFailAlloc_1720_, 2, v_v_1702_);
lean_ctor_set(v_reuseFailAlloc_1720_, 3, v_r_1681_);
lean_ctor_set(v_reuseFailAlloc_1720_, 4, v_r_1681_);
v___x_1716_ = v_reuseFailAlloc_1720_;
goto v_reusejp_1715_;
}
v_reusejp_1715_:
{
lean_object* v___x_1718_; 
if (v_isShared_1403_ == 0)
{
lean_ctor_set(v___x_1402_, 4, v___x_1716_);
lean_ctor_set(v___x_1402_, 3, v___x_1714_);
lean_ctor_set(v___x_1402_, 2, v_v_1707_);
lean_ctor_set(v___x_1402_, 1, v_k_1706_);
lean_ctor_set(v___x_1402_, 0, v___x_1711_);
v___x_1718_ = v___x_1402_;
goto v_reusejp_1717_;
}
else
{
lean_object* v_reuseFailAlloc_1719_; 
v_reuseFailAlloc_1719_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1719_, 0, v___x_1711_);
lean_ctor_set(v_reuseFailAlloc_1719_, 1, v_k_1706_);
lean_ctor_set(v_reuseFailAlloc_1719_, 2, v_v_1707_);
lean_ctor_set(v_reuseFailAlloc_1719_, 3, v___x_1714_);
lean_ctor_set(v_reuseFailAlloc_1719_, 4, v___x_1716_);
v___x_1718_ = v_reuseFailAlloc_1719_;
goto v_reusejp_1717_;
}
v_reusejp_1717_:
{
return v___x_1718_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_1730_; 
v_r_1730_ = lean_ctor_get(v___x_1583_, 4);
lean_inc(v_r_1730_);
if (!lean_is_scalar(v_r_1730_))
{
lean_object* v_k_1731_; lean_object* v_v_1732_; lean_object* v___x_1734_; uint8_t v_isShared_1735_; uint8_t v_isSharedCheck_1744_; 
v_k_1731_ = lean_ctor_get(v___x_1583_, 1);
v_v_1732_ = lean_ctor_get(v___x_1583_, 2);
v_isSharedCheck_1744_ = !lean_is_exclusive(v___x_1583_);
if (v_isSharedCheck_1744_ == 0)
{
lean_object* v_unused_1745_; lean_object* v_unused_1746_; lean_object* v_unused_1747_; 
v_unused_1745_ = lean_ctor_get(v___x_1583_, 4);
lean_dec(v_unused_1745_);
v_unused_1746_ = lean_ctor_get(v___x_1583_, 3);
lean_dec(v_unused_1746_);
v_unused_1747_ = lean_ctor_get(v___x_1583_, 0);
lean_dec(v_unused_1747_);
v___x_1734_ = v___x_1583_;
v_isShared_1735_ = v_isSharedCheck_1744_;
goto v_resetjp_1733_;
}
else
{
lean_inc(v_v_1732_);
lean_inc(v_k_1731_);
lean_dec(v___x_1583_);
v___x_1734_ = lean_box(0);
v_isShared_1735_ = v_isSharedCheck_1744_;
goto v_resetjp_1733_;
}
v_resetjp_1733_:
{
lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1739_; 
v___x_1736_ = lean_unsigned_to_nat(3u);
v___x_1737_ = lean_unsigned_to_nat(1u);
if (v_isShared_1735_ == 0)
{
lean_ctor_set(v___x_1734_, 4, v_l_1680_);
lean_ctor_set(v___x_1734_, 2, v_v_1398_);
lean_ctor_set(v___x_1734_, 1, v_k_1397_);
lean_ctor_set(v___x_1734_, 0, v___x_1737_);
v___x_1739_ = v___x_1734_;
goto v_reusejp_1738_;
}
else
{
lean_object* v_reuseFailAlloc_1743_; 
v_reuseFailAlloc_1743_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1743_, 0, v___x_1737_);
lean_ctor_set(v_reuseFailAlloc_1743_, 1, v_k_1397_);
lean_ctor_set(v_reuseFailAlloc_1743_, 2, v_v_1398_);
lean_ctor_set(v_reuseFailAlloc_1743_, 3, v_l_1680_);
lean_ctor_set(v_reuseFailAlloc_1743_, 4, v_l_1680_);
v___x_1739_ = v_reuseFailAlloc_1743_;
goto v_reusejp_1738_;
}
v_reusejp_1738_:
{
lean_object* v___x_1741_; 
if (v_isShared_1403_ == 0)
{
lean_ctor_set(v___x_1402_, 4, v_r_1730_);
lean_ctor_set(v___x_1402_, 3, v___x_1739_);
lean_ctor_set(v___x_1402_, 2, v_v_1732_);
lean_ctor_set(v___x_1402_, 1, v_k_1731_);
lean_ctor_set(v___x_1402_, 0, v___x_1736_);
v___x_1741_ = v___x_1402_;
goto v_reusejp_1740_;
}
else
{
lean_object* v_reuseFailAlloc_1742_; 
v_reuseFailAlloc_1742_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1742_, 0, v___x_1736_);
lean_ctor_set(v_reuseFailAlloc_1742_, 1, v_k_1731_);
lean_ctor_set(v_reuseFailAlloc_1742_, 2, v_v_1732_);
lean_ctor_set(v_reuseFailAlloc_1742_, 3, v___x_1739_);
lean_ctor_set(v_reuseFailAlloc_1742_, 4, v_r_1730_);
v___x_1741_ = v_reuseFailAlloc_1742_;
goto v_reusejp_1740_;
}
v_reusejp_1740_:
{
return v___x_1741_;
}
}
}
}
else
{
lean_object* v___x_1748_; lean_object* v___x_1750_; 
v___x_1748_ = lean_unsigned_to_nat(2u);
if (v_isShared_1403_ == 0)
{
lean_ctor_set(v___x_1402_, 4, v___x_1583_);
lean_ctor_set(v___x_1402_, 3, v_r_1730_);
lean_ctor_set(v___x_1402_, 0, v___x_1748_);
v___x_1750_ = v___x_1402_;
goto v_reusejp_1749_;
}
else
{
lean_object* v_reuseFailAlloc_1751_; 
v_reuseFailAlloc_1751_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1751_, 0, v___x_1748_);
lean_ctor_set(v_reuseFailAlloc_1751_, 1, v_k_1397_);
lean_ctor_set(v_reuseFailAlloc_1751_, 2, v_v_1398_);
lean_ctor_set(v_reuseFailAlloc_1751_, 3, v_r_1730_);
lean_ctor_set(v_reuseFailAlloc_1751_, 4, v___x_1583_);
v___x_1750_ = v_reuseFailAlloc_1751_;
goto v_reusejp_1749_;
}
v_reusejp_1749_:
{
return v___x_1750_;
}
}
}
}
else
{
lean_object* v___x_1752_; lean_object* v___x_1754_; 
v___x_1752_ = lean_unsigned_to_nat(1u);
if (v_isShared_1403_ == 0)
{
lean_ctor_set(v___x_1402_, 4, v___x_1583_);
lean_ctor_set(v___x_1402_, 3, v___x_1583_);
lean_ctor_set(v___x_1402_, 0, v___x_1752_);
v___x_1754_ = v___x_1402_;
goto v_reusejp_1753_;
}
else
{
lean_object* v_reuseFailAlloc_1755_; 
v_reuseFailAlloc_1755_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1755_, 0, v___x_1752_);
lean_ctor_set(v_reuseFailAlloc_1755_, 1, v_k_1397_);
lean_ctor_set(v_reuseFailAlloc_1755_, 2, v_v_1398_);
lean_ctor_set(v_reuseFailAlloc_1755_, 3, v___x_1583_);
lean_ctor_set(v_reuseFailAlloc_1755_, 4, v___x_1583_);
v___x_1754_ = v_reuseFailAlloc_1755_;
goto v_reusejp_1753_;
}
v_reusejp_1753_:
{
return v___x_1754_;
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
lean_object* v___x_1757_; lean_object* v___x_1758_; 
v___x_1757_ = lean_unsigned_to_nat(1u);
v___x_1758_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1758_, 0, v___x_1757_);
lean_ctor_set(v___x_1758_, 1, v_k_1393_);
lean_ctor_set(v___x_1758_, 2, v_v_1394_);
lean_ctor_set(v___x_1758_, 3, v_t_1395_);
lean_ctor_set(v___x_1758_, 4, v_t_1395_);
return v___x_1758_;
}
}
}
static lean_object* _init_l_Lean_Json_setObjVal_x21___closed__2(void){
_start:
{
lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; 
v___x_1761_ = ((lean_object*)(l_Lean_Json_setObjVal_x21___closed__1));
v___x_1762_ = lean_unsigned_to_nat(21u);
v___x_1763_ = lean_unsigned_to_nat(292u);
v___x_1764_ = ((lean_object*)(l_Lean_Json_setObjVal_x21___closed__0));
v___x_1765_ = ((lean_object*)(l___private_Lean_Data_Json_Basic_0__Lean_JsonNumber_fromPositiveFloat_x21___closed__0));
v___x_1766_ = l_mkPanicMessageWithDecl(v___x_1765_, v___x_1764_, v___x_1763_, v___x_1762_, v___x_1761_);
return v___x_1766_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_setObjVal_x21(lean_object* v_x_1767_, lean_object* v_x_1768_, lean_object* v_x_1769_){
_start:
{
if (lean_obj_tag(v_x_1767_) == 5)
{
lean_object* v_kvPairs_1770_; lean_object* v___x_1772_; uint8_t v_isShared_1773_; uint8_t v_isSharedCheck_1778_; 
v_kvPairs_1770_ = lean_ctor_get(v_x_1767_, 0);
v_isSharedCheck_1778_ = !lean_is_exclusive(v_x_1767_);
if (v_isSharedCheck_1778_ == 0)
{
v___x_1772_ = v_x_1767_;
v_isShared_1773_ = v_isSharedCheck_1778_;
goto v_resetjp_1771_;
}
else
{
lean_inc(v_kvPairs_1770_);
lean_dec(v_x_1767_);
v___x_1772_ = lean_box(0);
v_isShared_1773_ = v_isSharedCheck_1778_;
goto v_resetjp_1771_;
}
v_resetjp_1771_:
{
lean_object* v___x_1774_; lean_object* v___x_1776_; 
v___x_1774_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg(v_x_1768_, v_x_1769_, v_kvPairs_1770_);
if (v_isShared_1773_ == 0)
{
lean_ctor_set(v___x_1772_, 0, v___x_1774_);
v___x_1776_ = v___x_1772_;
goto v_reusejp_1775_;
}
else
{
lean_object* v_reuseFailAlloc_1777_; 
v_reuseFailAlloc_1777_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1777_, 0, v___x_1774_);
v___x_1776_ = v_reuseFailAlloc_1777_;
goto v_reusejp_1775_;
}
v_reusejp_1775_:
{
return v___x_1776_;
}
}
}
else
{
lean_object* v___x_1779_; lean_object* v___x_1780_; 
lean_dec(v_x_1769_);
lean_dec_ref(v_x_1768_);
lean_dec(v_x_1767_);
v___x_1779_ = lean_obj_once(&l_Lean_Json_setObjVal_x21___closed__2, &l_Lean_Json_setObjVal_x21___closed__2_once, _init_l_Lean_Json_setObjVal_x21___closed__2);
v___x_1780_ = l_panic___at___00Lean_Json_setObjVal_x21_spec__1(v___x_1779_);
return v___x_1780_;
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0_spec__0(lean_object* v_00_u03b2_1781_, lean_object* v_msg_1782_){
_start:
{
lean_object* v___x_1783_; 
v___x_1783_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0_spec__0___redArg(v_msg_1782_);
return v___x_1783_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0(lean_object* v_00_u03b2_1784_, lean_object* v_k_1785_, lean_object* v_v_1786_, lean_object* v_t_1787_){
_start:
{
lean_object* v___x_1788_; 
v___x_1788_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg(v_k_1785_, v_v_1786_, v_t_1787_);
return v___x_1788_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Json_mergeObj_spec__0_spec__0(lean_object* v_init_1789_, lean_object* v_x_1790_){
_start:
{
if (!lean_is_scalar(v_x_1790_))
{
lean_object* v_k_1791_; lean_object* v_v_1792_; lean_object* v_l_1793_; lean_object* v_r_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; 
v_k_1791_ = lean_ctor_get(v_x_1790_, 1);
lean_inc(v_k_1791_);
v_v_1792_ = lean_ctor_get(v_x_1790_, 2);
lean_inc(v_v_1792_);
v_l_1793_ = lean_ctor_get(v_x_1790_, 3);
lean_inc(v_l_1793_);
v_r_1794_ = lean_ctor_get(v_x_1790_, 4);
lean_inc(v_r_1794_);
lean_dec_ref_known(v_x_1790_, 5);
v___x_1795_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Json_mergeObj_spec__0_spec__0(v_init_1789_, v_l_1793_);
v___x_1796_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Lean_Json_setObjVal_x21_spec__0___redArg(v_k_1791_, v_v_1792_, v___x_1795_);
v_init_1789_ = v___x_1796_;
v_x_1790_ = v_r_1794_;
goto _start;
}
else
{
return v_init_1789_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_mergeObj(lean_object* v_x_1798_, lean_object* v_x_1799_){
_start:
{
if (lean_obj_tag(v_x_1798_) == 5)
{
if (lean_obj_tag(v_x_1799_) == 5)
{
lean_object* v_kvPairs_1800_; lean_object* v_kvPairs_1801_; lean_object* v___x_1803_; uint8_t v_isShared_1804_; uint8_t v_isSharedCheck_1809_; 
v_kvPairs_1800_ = lean_ctor_get(v_x_1798_, 0);
lean_inc(v_kvPairs_1800_);
lean_dec_ref_known(v_x_1798_, 1);
v_kvPairs_1801_ = lean_ctor_get(v_x_1799_, 0);
v_isSharedCheck_1809_ = !lean_is_exclusive(v_x_1799_);
if (v_isSharedCheck_1809_ == 0)
{
v___x_1803_ = v_x_1799_;
v_isShared_1804_ = v_isSharedCheck_1809_;
goto v_resetjp_1802_;
}
else
{
lean_inc(v_kvPairs_1801_);
lean_dec(v_x_1799_);
v___x_1803_ = lean_box(0);
v_isShared_1804_ = v_isSharedCheck_1809_;
goto v_resetjp_1802_;
}
v_resetjp_1802_:
{
lean_object* v___x_1805_; lean_object* v___x_1807_; 
v___x_1805_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Json_mergeObj_spec__0_spec__0(v_kvPairs_1800_, v_kvPairs_1801_);
if (v_isShared_1804_ == 0)
{
lean_ctor_set(v___x_1803_, 0, v___x_1805_);
v___x_1807_ = v___x_1803_;
goto v_reusejp_1806_;
}
else
{
lean_object* v_reuseFailAlloc_1808_; 
v_reuseFailAlloc_1808_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1808_, 0, v___x_1805_);
v___x_1807_ = v_reuseFailAlloc_1808_;
goto v_reusejp_1806_;
}
v_reusejp_1806_:
{
return v___x_1807_;
}
}
}
else
{
lean_dec_ref_known(v_x_1798_, 1);
return v_x_1799_;
}
}
else
{
lean_dec(v_x_1798_);
return v_x_1799_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Json_mergeObj_spec__0(lean_object* v_init_1810_, lean_object* v_t_1811_){
_start:
{
lean_object* v___x_1812_; 
v___x_1812_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Json_mergeObj_spec__0_spec__0(v_init_1810_, v_t_1811_);
return v___x_1812_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_ctorIdx___impl(lean_object* v_x_1813_){
_start:
{
lean_object* v___x_1814_; 
v___x_1814_ = lean_obj_tag_nat(v_x_1813_);
return v___x_1814_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_ctorIdx___impl___boxed(lean_object* v_x_1815_){
_start:
{
lean_object* v_res_1816_; 
v_res_1816_ = l_Lean_Json_Structured_ctorIdx___impl(v_x_1815_);
lean_dec_ref(v_x_1815_);
return v_res_1816_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_ctorElim___redArg(lean_object* v_t_1817_, lean_object* v_k_1818_){
_start:
{
if (lean_ptr_tag(v_t_1817_) == 0)
{
lean_object* v_elems_1819_; lean_object* v___x_1820_; 
v_elems_1819_ = lean_ctor_get(v_t_1817_, 0);
lean_inc_ref(v_elems_1819_);
lean_dec_ref_known(v_t_1817_, 1);
v___x_1820_ = lean_apply_1(v_k_1818_, v_elems_1819_);
return v___x_1820_;
}
else
{
lean_object* v_kvPairs_1821_; lean_object* v___x_1822_; 
v_kvPairs_1821_ = lean_ctor_get(v_t_1817_, 0);
lean_inc(v_kvPairs_1821_);
lean_dec_ref_known(v_t_1817_, 1);
v___x_1822_ = lean_apply_1(v_k_1818_, v_kvPairs_1821_);
return v___x_1822_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_ctorElim(lean_object* v_motive_1823_, lean_object* v_ctorIdx_1824_, lean_object* v_t_1825_, lean_object* v_h_1826_, lean_object* v_k_1827_){
_start:
{
lean_object* v___x_1828_; 
v___x_1828_ = l_Lean_Json_Structured_ctorElim___redArg(v_t_1825_, v_k_1827_);
return v___x_1828_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_ctorElim___boxed(lean_object* v_motive_1829_, lean_object* v_ctorIdx_1830_, lean_object* v_t_1831_, lean_object* v_h_1832_, lean_object* v_k_1833_){
_start:
{
lean_object* v_res_1834_; 
v_res_1834_ = l_Lean_Json_Structured_ctorElim(v_motive_1829_, v_ctorIdx_1830_, v_t_1831_, v_h_1832_, v_k_1833_);
lean_dec(v_ctorIdx_1830_);
return v_res_1834_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_arr_elim___redArg(lean_object* v_t_1835_, lean_object* v_arr_1836_){
_start:
{
lean_object* v___x_1837_; 
v___x_1837_ = l_Lean_Json_Structured_ctorElim___redArg(v_t_1835_, v_arr_1836_);
return v___x_1837_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_arr_elim(lean_object* v_motive_1838_, lean_object* v_t_1839_, lean_object* v_h_1840_, lean_object* v_arr_1841_){
_start:
{
lean_object* v___x_1842_; 
v___x_1842_ = l_Lean_Json_Structured_ctorElim___redArg(v_t_1839_, v_arr_1841_);
return v___x_1842_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_obj_elim___redArg(lean_object* v_t_1843_, lean_object* v_obj_1844_){
_start:
{
lean_object* v___x_1845_; 
v___x_1845_ = l_Lean_Json_Structured_ctorElim___redArg(v_t_1843_, v_obj_1844_);
return v___x_1845_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_obj_elim(lean_object* v_motive_1846_, lean_object* v_t_1847_, lean_object* v_h_1848_, lean_object* v_obj_1849_){
_start:
{
lean_object* v___x_1850_; 
v___x_1850_ = l_Lean_Json_Structured_ctorElim___redArg(v_t_1847_, v_obj_1849_);
return v___x_1850_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instCoeArrayStructured___lam__0(lean_object* v_elems_1851_){
_start:
{
lean_object* v___x_1852_; 
v___x_1852_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1852_, 0, v_elems_1851_);
return v___x_1852_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_instCoeRawStringStructured___lam__0(lean_object* v_kvPairs_1855_){
_start:
{
lean_object* v___x_1856_; 
v___x_1856_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1856_, 0, v_kvPairs_1855_);
return v___x_1856_;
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
