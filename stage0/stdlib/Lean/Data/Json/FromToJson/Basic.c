// Lean compiler output
// Module: Lean.Data.Json.FromToJson.Basic
// Imports: public import Lean.Data.Json.Printer public import Init.Data.ToString.Macro import Init.Data.Array.GetLit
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
lean_object* l_id___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Except_bind___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Except_instMonad___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Except_instMonad___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Except_instMonad___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Except_pure___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Except_instMonad___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Except_map___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_String_toName(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* l_String_toSlice(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Json_getObjVal_x3f(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Json_getArr_x3f(lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Name_getString_x21(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_JsonNumber_fromNat(lean_object*);
lean_object* l_Lean_Json_getStr_x3f___boxed(lean_object*);
lean_object* l_Function_comp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_compare___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Json_getStr_x3f(lean_object*);
lean_object* l_Lean_Syntax_decodeNatLitVal_x3f(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
lean_object* l_Lean_Json_setObjVal_x21(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Json_getInt_x3f___boxed(lean_object*);
lean_object* l_Lean_Json_getBool_x3f___boxed(lean_object*);
double lean_float_div(double, double);
lean_object* l_Lean_JsonNumber_fromFloat_x3f(double);
lean_object* l_Lean_JsonNumber_fromInt(lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_foldl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Lean_Json_getObjValD(lean_object*, lean_object*);
extern lean_object* l_System_Platform_numBits;
lean_object* lean_nat_pow(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
double l_Lean_JsonNumber_toFloat(lean_object*);
lean_object* lean_uint64_to_nat(uint64_t);
lean_object* l_Lean_Json_getNat_x3f___boxed(lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l_Lean_Json_getNum_x3f___boxed(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minKey_x3f___redArg(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonJson___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonJson___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_instFromJsonJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instFromJsonJson___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instFromJsonJson___closed__0 = (const lean_object*)&l_Lean_instFromJsonJson___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instFromJsonJson = (const lean_object*)&l_Lean_instFromJsonJson___closed__0_value;
static const lean_closure_object l_Lean_instToJsonJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_id___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_instToJsonJson___closed__0 = (const lean_object*)&l_Lean_instToJsonJson___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToJsonJson = (const lean_object*)&l_Lean_instToJsonJson___closed__0_value;
static const lean_closure_object l_Lean_instFromJsonJsonNumber___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Json_getNum_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instFromJsonJsonNumber___closed__0 = (const lean_object*)&l_Lean_instFromJsonJsonNumber___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instFromJsonJsonNumber = (const lean_object*)&l_Lean_instFromJsonJsonNumber___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instToJsonJsonNumber___lam__0(lean_object*);
static const lean_closure_object l_Lean_instToJsonJsonNumber___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToJsonJsonNumber___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToJsonJsonNumber___closed__0 = (const lean_object*)&l_Lean_instToJsonJsonNumber___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToJsonJsonNumber = (const lean_object*)&l_Lean_instToJsonJsonNumber___closed__0_value;
static const lean_string_object l_Lean_instFromJsonUnit___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "expected {} to decode Unit, got "};
static const lean_object* l_Lean_instFromJsonUnit___lam__0___closed__0 = (const lean_object*)&l_Lean_instFromJsonUnit___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_instFromJsonUnit___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_instFromJsonUnit___lam__0___closed__1 = (const lean_object*)&l_Lean_instFromJsonUnit___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonUnit___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonUnit___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_instFromJsonUnit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instFromJsonUnit___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instFromJsonUnit___closed__0 = (const lean_object*)&l_Lean_instFromJsonUnit___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instFromJsonUnit = (const lean_object*)&l_Lean_instFromJsonUnit___closed__0_value;
static const lean_ctor_object l_Lean_instToJsonUnit___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instToJsonUnit___lam__0___closed__0 = (const lean_object*)&l_Lean_instToJsonUnit___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instToJsonUnit___lam__0(lean_object*);
static const lean_closure_object l_Lean_instToJsonUnit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToJsonUnit___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToJsonUnit___closed__0 = (const lean_object*)&l_Lean_instToJsonUnit___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToJsonUnit = (const lean_object*)&l_Lean_instToJsonUnit___closed__0_value;
static const lean_string_object l_Lean_instFromJsonEmpty___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = "type Empty has no constructor to match JSON value '"};
static const lean_object* l_Lean_instFromJsonEmpty___lam__0___closed__0 = (const lean_object*)&l_Lean_instFromJsonEmpty___lam__0___closed__0_value;
static const lean_string_object l_Lean_instFromJsonEmpty___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 122, .m_capacity = 122, .m_length = 121, .m_data = "'. This occurs when deserializing a value for type Empty, e.g. at type Option Empty with code for the 'some' constructor."};
static const lean_object* l_Lean_instFromJsonEmpty___lam__0___closed__1 = (const lean_object*)&l_Lean_instFromJsonEmpty___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonEmpty___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonEmpty___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_instFromJsonEmpty___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instFromJsonEmpty___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instFromJsonEmpty___closed__0 = (const lean_object*)&l_Lean_instFromJsonEmpty___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instFromJsonEmpty = (const lean_object*)&l_Lean_instFromJsonEmpty___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instToJsonEmpty___lam__0(uint8_t);
LEAN_EXPORT lean_object* l_Lean_instToJsonEmpty___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_instToJsonEmpty___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToJsonEmpty___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToJsonEmpty___closed__0 = (const lean_object*)&l_Lean_instToJsonEmpty___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToJsonEmpty = (const lean_object*)&l_Lean_instToJsonEmpty___closed__0_value;
static const lean_closure_object l_Lean_instFromJsonBool___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Json_getBool_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instFromJsonBool___closed__0 = (const lean_object*)&l_Lean_instFromJsonBool___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instFromJsonBool = (const lean_object*)&l_Lean_instFromJsonBool___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instToJsonBool___lam__0(uint8_t);
LEAN_EXPORT lean_object* l_Lean_instToJsonBool___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_instToJsonBool___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToJsonBool___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToJsonBool___closed__0 = (const lean_object*)&l_Lean_instToJsonBool___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToJsonBool = (const lean_object*)&l_Lean_instToJsonBool___closed__0_value;
static const lean_closure_object l_Lean_instFromJsonNat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Json_getNat_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instFromJsonNat___closed__0 = (const lean_object*)&l_Lean_instFromJsonNat___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instFromJsonNat = (const lean_object*)&l_Lean_instFromJsonNat___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instToJsonNat___lam__0(lean_object*);
static const lean_closure_object l_Lean_instToJsonNat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToJsonNat___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToJsonNat___closed__0 = (const lean_object*)&l_Lean_instToJsonNat___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToJsonNat = (const lean_object*)&l_Lean_instToJsonNat___closed__0_value;
static const lean_closure_object l_Lean_instFromJsonInt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Json_getInt_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instFromJsonInt___closed__0 = (const lean_object*)&l_Lean_instFromJsonInt___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instFromJsonInt = (const lean_object*)&l_Lean_instFromJsonInt___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instToJsonInt___lam__0(lean_object*);
static const lean_closure_object l_Lean_instToJsonInt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToJsonInt___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToJsonInt___closed__0 = (const lean_object*)&l_Lean_instToJsonInt___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToJsonInt = (const lean_object*)&l_Lean_instToJsonInt___closed__0_value;
static const lean_closure_object l_Lean_instFromJsonString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Json_getStr_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instFromJsonString___closed__0 = (const lean_object*)&l_Lean_instFromJsonString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instFromJsonString = (const lean_object*)&l_Lean_instFromJsonString___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instToJsonString___lam__0(lean_object*);
static const lean_closure_object l_Lean_instToJsonString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToJsonString___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToJsonString___closed__0 = (const lean_object*)&l_Lean_instToJsonString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToJsonString = (const lean_object*)&l_Lean_instToJsonString___closed__0_value;
static const lean_closure_object l_Lean_instFromJsonSlice___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_toSlice, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instFromJsonSlice___closed__0 = (const lean_object*)&l_Lean_instFromJsonSlice___closed__0_value;
static const lean_closure_object l_Lean_instFromJsonSlice___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_map___boxed, .m_arity = 5, .m_num_fixed = 4, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instFromJsonSlice___closed__0_value)} };
static const lean_object* l_Lean_instFromJsonSlice___closed__1 = (const lean_object*)&l_Lean_instFromJsonSlice___closed__1_value;
static const lean_closure_object l_Lean_instFromJsonSlice___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*5, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Function_comp, .m_arity = 6, .m_num_fixed = 5, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instFromJsonSlice___closed__1_value),((lean_object*)&l_Lean_instFromJsonString___closed__0_value)} };
static const lean_object* l_Lean_instFromJsonSlice___closed__2 = (const lean_object*)&l_Lean_instFromJsonSlice___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_instFromJsonSlice = (const lean_object*)&l_Lean_instFromJsonSlice___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_instToJsonSlice___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToJsonSlice___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_instToJsonSlice___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToJsonSlice___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToJsonSlice___closed__0 = (const lean_object*)&l_Lean_instToJsonSlice___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToJsonSlice = (const lean_object*)&l_Lean_instToJsonSlice___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonFilePath___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonFilePath___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_instFromJsonFilePath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instFromJsonFilePath___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instFromJsonFilePath___closed__0 = (const lean_object*)&l_Lean_instFromJsonFilePath___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instFromJsonFilePath = (const lean_object*)&l_Lean_instFromJsonFilePath___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instToJsonFilePath___lam__0(lean_object*);
static const lean_closure_object l_Lean_instToJsonFilePath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToJsonFilePath___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToJsonFilePath___closed__0 = (const lean_object*)&l_Lean_instToJsonFilePath___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToJsonFilePath = (const lean_object*)&l_Lean_instToJsonFilePath___closed__0_value;
static const lean_closure_object l_Lean_Array_fromJson_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_instMonad___redArg___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Array_fromJson_x3f___redArg___closed__0 = (const lean_object*)&l_Lean_Array_fromJson_x3f___redArg___closed__0_value;
static const lean_closure_object l_Lean_Array_fromJson_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_instMonad___redArg___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Array_fromJson_x3f___redArg___closed__1 = (const lean_object*)&l_Lean_Array_fromJson_x3f___redArg___closed__1_value;
static const lean_closure_object l_Lean_Array_fromJson_x3f___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_instMonad___redArg___lam__2___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Array_fromJson_x3f___redArg___closed__2 = (const lean_object*)&l_Lean_Array_fromJson_x3f___redArg___closed__2_value;
static const lean_closure_object l_Lean_Array_fromJson_x3f___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_instMonad___redArg___lam__3___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Array_fromJson_x3f___redArg___closed__3 = (const lean_object*)&l_Lean_Array_fromJson_x3f___redArg___closed__3_value;
static const lean_closure_object l_Lean_Array_fromJson_x3f___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_map___boxed, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Array_fromJson_x3f___redArg___closed__4 = (const lean_object*)&l_Lean_Array_fromJson_x3f___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Array_fromJson_x3f___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Array_fromJson_x3f___redArg___closed__4_value),((lean_object*)&l_Lean_Array_fromJson_x3f___redArg___closed__0_value)}};
static const lean_object* l_Lean_Array_fromJson_x3f___redArg___closed__5 = (const lean_object*)&l_Lean_Array_fromJson_x3f___redArg___closed__5_value;
static const lean_closure_object l_Lean_Array_fromJson_x3f___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_pure___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Array_fromJson_x3f___redArg___closed__6 = (const lean_object*)&l_Lean_Array_fromJson_x3f___redArg___closed__6_value;
static const lean_ctor_object l_Lean_Array_fromJson_x3f___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Array_fromJson_x3f___redArg___closed__5_value),((lean_object*)&l_Lean_Array_fromJson_x3f___redArg___closed__6_value),((lean_object*)&l_Lean_Array_fromJson_x3f___redArg___closed__1_value),((lean_object*)&l_Lean_Array_fromJson_x3f___redArg___closed__2_value),((lean_object*)&l_Lean_Array_fromJson_x3f___redArg___closed__3_value)}};
static const lean_object* l_Lean_Array_fromJson_x3f___redArg___closed__7 = (const lean_object*)&l_Lean_Array_fromJson_x3f___redArg___closed__7_value;
static const lean_closure_object l_Lean_Array_fromJson_x3f___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_bind___boxed, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Array_fromJson_x3f___redArg___closed__8 = (const lean_object*)&l_Lean_Array_fromJson_x3f___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Array_fromJson_x3f___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Array_fromJson_x3f___redArg___closed__7_value),((lean_object*)&l_Lean_Array_fromJson_x3f___redArg___closed__8_value)}};
static const lean_object* l_Lean_Array_fromJson_x3f___redArg___closed__9 = (const lean_object*)&l_Lean_Array_fromJson_x3f___redArg___closed__9_value;
static const lean_string_object l_Lean_Array_fromJson_x3f___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected JSON array, got '"};
static const lean_object* l_Lean_Array_fromJson_x3f___redArg___closed__10 = (const lean_object*)&l_Lean_Array_fromJson_x3f___redArg___closed__10_value;
static const lean_string_object l_Lean_Array_fromJson_x3f___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Array_fromJson_x3f___redArg___closed__11 = (const lean_object*)&l_Lean_Array_fromJson_x3f___redArg___closed__11_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonArray(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___redArg___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Array_toJson___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Array_toJson___redArg___closed__0 = (const lean_object*)&l_Lean_Array_toJson___redArg___closed__0_value;
static const lean_closure_object l_Lean_Array_toJson___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Array_toJson___redArg___closed__1 = (const lean_object*)&l_Lean_Array_toJson___redArg___closed__1_value;
static const lean_closure_object l_Lean_Array_toJson___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Array_toJson___redArg___closed__2 = (const lean_object*)&l_Lean_Array_toJson___redArg___closed__2_value;
static const lean_closure_object l_Lean_Array_toJson___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Array_toJson___redArg___closed__3 = (const lean_object*)&l_Lean_Array_toJson___redArg___closed__3_value;
static const lean_closure_object l_Lean_Array_toJson___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Array_toJson___redArg___closed__4 = (const lean_object*)&l_Lean_Array_toJson___redArg___closed__4_value;
static const lean_closure_object l_Lean_Array_toJson___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Array_toJson___redArg___closed__5 = (const lean_object*)&l_Lean_Array_toJson___redArg___closed__5_value;
static const lean_closure_object l_Lean_Array_toJson___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Array_toJson___redArg___closed__6 = (const lean_object*)&l_Lean_Array_toJson___redArg___closed__6_value;
static const lean_ctor_object l_Lean_Array_toJson___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Array_toJson___redArg___closed__0_value),((lean_object*)&l_Lean_Array_toJson___redArg___closed__1_value)}};
static const lean_object* l_Lean_Array_toJson___redArg___closed__7 = (const lean_object*)&l_Lean_Array_toJson___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Array_toJson___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Array_toJson___redArg___closed__7_value),((lean_object*)&l_Lean_Array_toJson___redArg___closed__2_value),((lean_object*)&l_Lean_Array_toJson___redArg___closed__3_value),((lean_object*)&l_Lean_Array_toJson___redArg___closed__4_value),((lean_object*)&l_Lean_Array_toJson___redArg___closed__5_value)}};
static const lean_object* l_Lean_Array_toJson___redArg___closed__8 = (const lean_object*)&l_Lean_Array_toJson___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Array_toJson___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Array_toJson___redArg___closed__8_value),((lean_object*)&l_Lean_Array_toJson___redArg___closed__6_value)}};
static const lean_object* l_Lean_Array_toJson___redArg___closed__9 = (const lean_object*)&l_Lean_Array_toJson___redArg___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_Array_toJson___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToJsonArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToJsonArray(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_List_fromJson_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_List_fromJson_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_List_fromJson_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_List_fromJson_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonList___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonList(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_List_toJson___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_List_toJson(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToJsonList___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToJsonList(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___redArg___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonOption___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonOption(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_toJson___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_toJson(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToJsonOption___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToJsonOption(lean_object*, lean_object*);
static const lean_string_object l_Lean_Prod_fromJson_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "expected pair, got '"};
static const lean_object* l_Lean_Prod_fromJson_x3f___redArg___closed__0 = (const lean_object*)&l_Lean_Prod_fromJson_x3f___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Prod_fromJson_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Prod_fromJson_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Prod_fromJson_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Prod_fromJson_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonProd___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonProd(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Prod_toJson___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Prod_toJson(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToJsonProd___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToJsonProd(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Name_fromJson_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "[anonymous]"};
static const lean_object* l_Lean_Name_fromJson_x3f___closed__0 = (const lean_object*)&l_Lean_Name_fromJson_x3f___closed__0_value;
static const lean_string_object l_Lean_Name_fromJson_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "expected a `Name`, got '"};
static const lean_object* l_Lean_Name_fromJson_x3f___closed__1 = (const lean_object*)&l_Lean_Name_fromJson_x3f___closed__1_value;
static const lean_ctor_object l_Lean_Name_fromJson_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Name_fromJson_x3f___closed__2 = (const lean_object*)&l_Lean_Name_fromJson_x3f___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Name_fromJson_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_fromJson_x3f___boxed(lean_object*);
static const lean_closure_object l_Lean_instFromJsonName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_fromJson_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instFromJsonName___closed__0 = (const lean_object*)&l_Lean_instFromJsonName___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instFromJsonName = (const lean_object*)&l_Lean_instFromJsonName___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instToJsonName___lam__0(lean_object*);
static const lean_closure_object l_Lean_instToJsonName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToJsonName___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToJsonName___closed__0 = (const lean_object*)&l_Lean_instToJsonName___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToJsonName = (const lean_object*)&l_Lean_instToJsonName___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_NameMap_fromJson_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_fromJson_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_NameMap_fromJson_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "expected a `NameMap`, got '"};
static const lean_object* l_Lean_NameMap_fromJson_x3f___redArg___closed__0 = (const lean_object*)&l_Lean_NameMap_fromJson_x3f___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_NameMap_fromJson_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_fromJson_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_NameMap_fromJson_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_fromJson_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonNameMap___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonNameMap(lean_object*, lean_object*);
static const lean_closure_object l_Lean_NameMap_toJson___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_compare___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_NameMap_toJson___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_NameMap_toJson___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_NameMap_toJson___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_toJson___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_toJson(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToJsonNameMap___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToJsonNameMap(lean_object*, lean_object*);
static const lean_string_object l_Lean_bignumFromJson_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "expected a string-encoded number, got '"};
static const lean_object* l_Lean_bignumFromJson_x3f___closed__0 = (const lean_object*)&l_Lean_bignumFromJson_x3f___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_bignumFromJson_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_bignumFromJson_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_bignumToJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_bignumToJson___boxed(lean_object*);
static lean_once_cell_t l_Lean_USize_fromJson_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_USize_fromJson_x3f___closed__0;
static const lean_string_object l_Lean_USize_fromJson_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "value '"};
static const lean_object* l_Lean_USize_fromJson_x3f___closed__1 = (const lean_object*)&l_Lean_USize_fromJson_x3f___closed__1_value;
static const lean_string_object l_Lean_USize_fromJson_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "' is too large for `USize`"};
static const lean_object* l_Lean_USize_fromJson_x3f___closed__2 = (const lean_object*)&l_Lean_USize_fromJson_x3f___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_USize_fromJson_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_USize_fromJson_x3f___boxed(lean_object*);
static const lean_closure_object l_Lean_instFromJsonUSize___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_USize_fromJson_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instFromJsonUSize___closed__0 = (const lean_object*)&l_Lean_instFromJsonUSize___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instFromJsonUSize = (const lean_object*)&l_Lean_instFromJsonUSize___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instToJsonUSize___lam__0(size_t);
LEAN_EXPORT lean_object* l_Lean_instToJsonUSize___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_instToJsonUSize___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToJsonUSize___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToJsonUSize___closed__0 = (const lean_object*)&l_Lean_instToJsonUSize___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToJsonUSize = (const lean_object*)&l_Lean_instToJsonUSize___closed__0_value;
static lean_once_cell_t l_Lean_UInt64_fromJson_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_UInt64_fromJson_x3f___closed__0;
static const lean_string_object l_Lean_UInt64_fromJson_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "' is too large for `UInt64`"};
static const lean_object* l_Lean_UInt64_fromJson_x3f___closed__1 = (const lean_object*)&l_Lean_UInt64_fromJson_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_UInt64_fromJson_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_UInt64_fromJson_x3f___boxed(lean_object*);
static const lean_closure_object l_Lean_instFromJsonUInt64___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_UInt64_fromJson_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instFromJsonUInt64___closed__0 = (const lean_object*)&l_Lean_instFromJsonUInt64___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instFromJsonUInt64 = (const lean_object*)&l_Lean_instFromJsonUInt64___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instToJsonUInt64___lam__0(uint64_t);
LEAN_EXPORT lean_object* l_Lean_instToJsonUInt64___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_instToJsonUInt64___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToJsonUInt64___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToJsonUInt64___closed__0 = (const lean_object*)&l_Lean_instToJsonUInt64___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToJsonUInt64 = (const lean_object*)&l_Lean_instToJsonUInt64___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Float_toJson(double);
LEAN_EXPORT lean_object* l_Lean_Float_toJson___boxed(lean_object*);
static const lean_closure_object l_Lean_instToJsonFloat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Float_toJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToJsonFloat___closed__0 = (const lean_object*)&l_Lean_instToJsonFloat___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToJsonFloat = (const lean_object*)&l_Lean_instToJsonFloat___closed__0_value;
static const lean_string_object l_Lean_Float_fromJson_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 62, .m_capacity = 62, .m_length = 61, .m_data = "Expected a number or a string 'Infinity', '-Infinity', 'NaN'."};
static const lean_object* l_Lean_Float_fromJson_x3f___closed__0 = (const lean_object*)&l_Lean_Float_fromJson_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Float_fromJson_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Float_fromJson_x3f___closed__0_value)}};
static const lean_object* l_Lean_Float_fromJson_x3f___closed__1 = (const lean_object*)&l_Lean_Float_fromJson_x3f___closed__1_value;
static const lean_string_object l_Lean_Float_fromJson_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Infinity"};
static const lean_object* l_Lean_Float_fromJson_x3f___closed__2 = (const lean_object*)&l_Lean_Float_fromJson_x3f___closed__2_value;
static const lean_string_object l_Lean_Float_fromJson_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "-Infinity"};
static const lean_object* l_Lean_Float_fromJson_x3f___closed__3 = (const lean_object*)&l_Lean_Float_fromJson_x3f___closed__3_value;
static const lean_string_object l_Lean_Float_fromJson_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "NaN"};
static const lean_object* l_Lean_Float_fromJson_x3f___closed__4 = (const lean_object*)&l_Lean_Float_fromJson_x3f___closed__4_value;
static lean_once_cell_t l_Lean_Float_fromJson_x3f___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_Float_fromJson_x3f___closed__5;
LEAN_EXPORT lean_object* l_Lean_Float_fromJson_x3f___closed__6___boxed__const__1;
static lean_once_cell_t l_Lean_Float_fromJson_x3f___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Float_fromJson_x3f___closed__6;
static lean_once_cell_t l_Lean_Float_fromJson_x3f___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_Float_fromJson_x3f___closed__7;
LEAN_EXPORT lean_object* l_Lean_Float_fromJson_x3f___closed__8___boxed__const__1;
static lean_once_cell_t l_Lean_Float_fromJson_x3f___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Float_fromJson_x3f___closed__8;
static lean_once_cell_t l_Lean_Float_fromJson_x3f___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_Float_fromJson_x3f___closed__9;
LEAN_EXPORT lean_object* l_Lean_Float_fromJson_x3f___closed__10___boxed__const__1;
static lean_once_cell_t l_Lean_Float_fromJson_x3f___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Float_fromJson_x3f___closed__10;
LEAN_EXPORT struct lean_results_1 l_Lean_Float_fromJson_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Float_fromJson_x3f___boxed(lean_object*);
static const lean_closure_object l_Lean_instFromJsonFloat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Float_fromJson_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instFromJsonFloat___closed__0 = (const lean_object*)&l_Lean_instFromJsonFloat___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instFromJsonFloat = (const lean_object*)&l_Lean_instFromJsonFloat___closed__0_value;
static const lean_string_object l_Lean_Json_Structured_fromJson_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "expected structured object, got '"};
static const lean_object* l_Lean_Json_Structured_fromJson_x3f___closed__0 = (const lean_object*)&l_Lean_Json_Structured_fromJson_x3f___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_Structured_fromJson_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_Structured_fromJson_x3f___boxed(lean_object*);
static const lean_closure_object l_Lean_Json_instFromJsonStructured___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Json_Structured_fromJson_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Json_instFromJsonStructured___closed__0 = (const lean_object*)&l_Lean_Json_instFromJsonStructured___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Json_instFromJsonStructured = (const lean_object*)&l_Lean_Json_instFromJsonStructured___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Json_Structured_toJson(lean_object*);
static const lean_closure_object l_Lean_Json_instToJsonStructured___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Json_Structured_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Json_instToJsonStructured___closed__0 = (const lean_object*)&l_Lean_Json_instToJsonStructured___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Json_instToJsonStructured = (const lean_object*)&l_Lean_Json_instToJsonStructured___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_toStructured_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_toStructured_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_toStructured_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_toStructured_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_setObjValAs_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_setObjValAs_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_opt___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_opt(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getTag_x3f(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Json_parseTagged_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Json_parseTagged_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Json_parseTagged___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "incorrect number of fields: "};
static const lean_object* l_Lean_Json_parseTagged___closed__0 = (const lean_object*)&l_Lean_Json_parseTagged___closed__0_value;
static const lean_string_object l_Lean_Json_parseTagged___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 3, .m_data = " ≟ "};
static const lean_object* l_Lean_Json_parseTagged___closed__1 = (const lean_object*)&l_Lean_Json_parseTagged___closed__1_value;
static const lean_array_object l_Lean_Json_parseTagged___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Json_parseTagged___closed__2 = (const lean_object*)&l_Lean_Json_parseTagged___closed__2_value;
static const lean_string_object l_Lean_Json_parseTagged___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "incorrect tag: "};
static const lean_object* l_Lean_Json_parseTagged___closed__3 = (const lean_object*)&l_Lean_Json_parseTagged___closed__3_value;
static const lean_ctor_object l_Lean_Json_parseTagged___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Json_parseTagged___closed__2_value)}};
static const lean_object* l_Lean_Json_parseTagged___closed__4 = (const lean_object*)&l_Lean_Json_parseTagged___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_parseTagged(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_parseTagged___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_parseCtorFields_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_parseCtorFields_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_parseCtorFields(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_parseCtorFields___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonJson___lam__0(lean_object* v_a_1_){
_start:
{
uint8_t v_tag_2_; 
v_tag_2_ = 1;
struct lean_results_1 _res = {v_a_1_, v_tag_2_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonJson___lam__0___boxed(lean_object* v_a_3_){
_start:
{
lean_object* v_res_4_; 
{
struct lean_results_1 _res = l_Lean_instFromJsonJson___lam__0(v_a_3_);
v_res_4_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4_, 0, _res.v0);
}
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonJsonNumber___lam__0(lean_object* v_n_11_){
_start:
{
lean_object* v___x_12_; 
v___x_12_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_12_, 0, v_n_11_);
return v___x_12_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonUnit___lam__0(lean_object* v_x_18_){
_start:
{
if (lean_obj_tag(v_x_18_) == 5)
{
lean_object* v_kvPairs_25_; 
v_kvPairs_25_ = lean_ctor_get(v_x_18_, 0);
if (lean_obj_tag(v_kvPairs_25_) == 1)
{
lean_object* v___x_26_; 
lean_dec_ref_known(v_x_18_, 1);
v___x_26_ = ((lean_object*)(l_Lean_instFromJsonUnit___lam__0___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_26_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_26_);
lean_dec_ref(v___x_26_);
return _res;
}
else
{
goto v___jp_19_;
}
}
else
{
goto v___jp_19_;
}
v___jp_19_:
{
lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; uint8_t v_tag_24_; 
v___x_20_ = ((lean_object*)(l_Lean_instFromJsonUnit___lam__0___closed__0));
v___x_21_ = lean_unsigned_to_nat(80u);
v___x_22_ = l_Lean_Json_pretty(v_x_18_, v___x_21_);
v___x_23_ = lean_string_append(v___x_20_, v___x_22_);
lean_dec_ref(v___x_22_);
v_tag_24_ = 0;
struct lean_results_1 _res = {v___x_23_, v_tag_24_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonUnit___lam__0___boxed(lean_object* v_x_27_){
_start:
{
lean_object* v_res_28_; 
{
struct lean_results_1 _res = l_Lean_instFromJsonUnit___lam__0(v_x_27_);
v_res_28_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_28_, 0, _res.v0);
}
return v_res_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonUnit___lam__0(lean_object* v_x_33_){
_start:
{
lean_object* v___x_34_; 
v___x_34_ = ((lean_object*)(l_Lean_instToJsonUnit___lam__0___closed__0));
return v___x_34_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonEmpty___lam__0(lean_object* v_j_39_){
_start:
{
lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; uint8_t v_tag_46_; 
v___x_40_ = ((lean_object*)(l_Lean_instFromJsonEmpty___lam__0___closed__0));
v___x_41_ = lean_unsigned_to_nat(80u);
v___x_42_ = l_Lean_Json_pretty(v_j_39_, v___x_41_);
v___x_43_ = lean_string_append(v___x_40_, v___x_42_);
lean_dec_ref(v___x_42_);
v___x_44_ = ((lean_object*)(l_Lean_instFromJsonEmpty___lam__0___closed__1));
v___x_45_ = lean_string_append(v___x_43_, v___x_44_);
v_tag_46_ = 0;
struct lean_results_1 _res = {v___x_45_, v_tag_46_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonEmpty___lam__0___boxed(lean_object* v_j_47_){
_start:
{
lean_object* v_res_48_; 
{
struct lean_results_1 _res = l_Lean_instFromJsonEmpty___lam__0(v_j_47_);
v_res_48_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_48_, 0, _res.v0);
}
return v_res_48_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonEmpty___lam__0(uint8_t v_a_51_){
_start:
{
lean_internal_panic_unreachable();
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonEmpty___lam__0___boxed(lean_object* v_a_52_){
_start:
{
uint8_t v_a_6__boxed_53_; lean_object* v_res_54_; 
v_a_6__boxed_53_ = lean_unbox(v_a_52_);
v_res_54_ = l_Lean_instToJsonEmpty___lam__0(v_a_6__boxed_53_);
return v_res_54_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonBool___lam__0(uint8_t v_b_59_){
_start:
{
lean_object* v___x_60_; 
v___x_60_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_60_, 0, v_b_59_);
return v___x_60_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonBool___lam__0___boxed(lean_object* v_b_61_){
_start:
{
uint8_t v_b_boxed_62_; lean_object* v_res_63_; 
v_b_boxed_62_ = lean_unbox(v_b_61_);
v_res_63_ = l_Lean_instToJsonBool___lam__0(v_b_boxed_62_);
return v_res_63_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonNat___lam__0(lean_object* v_n_68_){
_start:
{
lean_object* v___x_69_; lean_object* v___x_70_; 
v___x_69_ = l_Lean_JsonNumber_fromNat(v_n_68_);
v___x_70_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_70_, 0, v___x_69_);
return v___x_70_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonInt___lam__0(lean_object* v_n_75_){
_start:
{
lean_object* v___x_76_; lean_object* v___x_77_; 
v___x_76_ = l_Lean_JsonNumber_fromInt(v_n_75_);
v___x_77_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_77_, 0, v___x_76_);
return v___x_77_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonString___lam__0(lean_object* v_s_82_){
_start:
{
lean_object* v___x_83_; 
v___x_83_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_83_, 0, v_s_82_);
return v___x_83_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonSlice___lam__0(lean_object* v_s_93_){
_start:
{
lean_object* v_str_94_; lean_object* v_startInclusive_95_; lean_object* v_endExclusive_96_; lean_object* v___x_97_; lean_object* v___x_98_; 
v_str_94_ = lean_ctor_get(v_s_93_, 0);
v_startInclusive_95_ = lean_ctor_get(v_s_93_, 1);
v_endExclusive_96_ = lean_ctor_get(v_s_93_, 2);
v___x_97_ = lean_string_utf8_extract_fast(v_str_94_, v_startInclusive_95_, v_endExclusive_96_);
v___x_98_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_98_, 0, v___x_97_);
return v___x_98_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonSlice___lam__0___boxed(lean_object* v_s_99_){
_start:
{
lean_object* v_res_100_; 
v_res_100_ = l_Lean_instToJsonSlice___lam__0(v_s_99_);
lean_dec_ref(v_s_99_);
return v_res_100_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonFilePath___lam__0(lean_object* v_j_103_){
_start:
{
lean_object* v___y_104_; uint8_t v___y_105_; 
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_j_103_);
v___y_104_ = _res.v0;
v___y_105_ = _res.v1;
}
if (v___y_105_ == 0)
{
uint8_t v_tag_106_; 
v_tag_106_ = 0;
struct lean_results_1 _res = {v___y_104_, v_tag_106_};
return _res;
}
else
{
uint8_t v_tag_107_; 
v_tag_107_ = 1;
struct lean_results_1 _res = {v___y_104_, v_tag_107_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonFilePath___lam__0___boxed(lean_object* v_j_108_){
_start:
{
lean_object* v_res_109_; 
{
struct lean_results_1 _res = l_Lean_instFromJsonFilePath___lam__0(v_j_108_);
v_res_109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_109_, 0, _res.v0);
}
lean_dec(v_j_108_);
return v_res_109_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonFilePath___lam__0(lean_object* v_p_112_){
_start:
{
lean_object* v___x_113_; 
v___x_113_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_113_, 0, v_p_112_);
return v___x_113_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___redArg(lean_object* v_inst_137_, lean_object* v_x_138_){
_start:
{
lean_object* v___x_139_; 
v___x_139_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___redArg___closed__9));
if (lean_obj_tag(v_x_138_) == 4)
{
lean_object* v_elems_140_; size_t v_sz_141_; size_t v___x_142_; lean_object* v___x_143_; 
v_elems_140_ = lean_ctor_get(v_x_138_, 0);
lean_inc_ref(v_elems_140_);
lean_dec_ref_known(v_x_138_, 1);
v_sz_141_ = lean_array_size(v_elems_140_);
v___x_142_ = ((size_t)0ULL);
v___x_143_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_139_, v_inst_137_, v_sz_141_, v___x_142_, v_elems_140_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_143_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_143_);
lean_dec_ref(v___x_143_);
return _res;
}
else
{
lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; uint8_t v_tag_150_; 
lean_dec_ref(v_inst_137_);
v___x_144_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___redArg___closed__10));
v___x_145_ = lean_unsigned_to_nat(80u);
v___x_146_ = l_Lean_Json_pretty(v_x_138_, v___x_145_);
v___x_147_ = lean_string_append(v___x_144_, v___x_146_);
lean_dec_ref(v___x_146_);
v___x_148_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___redArg___closed__11));
v___x_149_ = lean_string_append(v___x_147_, v___x_148_);
v_tag_150_ = 0;
struct lean_results_1 _res = {v___x_149_, v_tag_150_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___redArg___boxed(lean_object* v_inst_151_, lean_object* v_x_152_){
_start:
{
lean_object* v_res_153_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___redArg(v_inst_151_, v_x_152_);
v_res_153_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_153_, 0, _res.v0);
}
return v_res_153_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f(lean_object* v_00_u03b1_154_, lean_object* v_inst_155_, lean_object* v_x_156_){
_start:
{
return l_Lean_Array_fromJson_x3f___redArg(v_inst_155_, v_x_156_);
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___boxed(lean_object* v_00_u03b1_159_, lean_object* v_inst_160_, lean_object* v_x_161_){
_start:
{
lean_object* v_res_162_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f(v_00_u03b1_159_, v_inst_160_, v_x_161_);
v_res_162_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_162_, 0, _res.v0);
}
return v_res_162_;
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonArray___redArg(lean_object* v_inst_163_){
_start:
{
lean_object* v___x_164_; 
v___x_164_ = lean_alloc_closure((void*)(l_Lean_Array_fromJson_x3f___boxed), 3, 2);
lean_closure_set(v___x_164_, 0, lean_box(0));
lean_closure_set(v___x_164_, 1, v_inst_163_);
return v___x_164_;
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonArray(lean_object* v_00_u03b1_165_, lean_object* v_inst_166_){
_start:
{
lean_object* v___x_167_; 
v___x_167_ = lean_alloc_closure((void*)(l_Lean_Array_fromJson_x3f___boxed), 3, 2);
lean_closure_set(v___x_167_, 0, lean_box(0));
lean_closure_set(v___x_167_, 1, v_inst_166_);
return v___x_167_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___redArg___lam__0(lean_object* v_inst_168_, lean_object* v_x_169_){
_start:
{
lean_object* v___x_170_; 
v___x_170_ = lean_apply_1(v_inst_168_, v_x_169_);
return v___x_170_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___redArg(lean_object* v_inst_190_, lean_object* v_a_191_){
_start:
{
lean_object* v___f_192_; lean_object* v___x_193_; size_t v_sz_194_; size_t v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; 
v___f_192_ = lean_alloc_closure((void*)(l_Lean_Array_toJson___redArg___lam__0), 2, 1);
lean_closure_set(v___f_192_, 0, v_inst_190_);
v___x_193_ = ((lean_object*)(l_Lean_Array_toJson___redArg___closed__9));
v_sz_194_ = lean_array_size(v_a_191_);
v___x_195_ = ((size_t)0ULL);
v___x_196_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_193_, v___f_192_, v_sz_194_, v___x_195_, v_a_191_);
v___x_197_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_197_, 0, v___x_196_);
return v___x_197_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson(lean_object* v_00_u03b1_198_, lean_object* v_inst_199_, lean_object* v_a_200_){
_start:
{
lean_object* v___x_201_; 
v___x_201_ = l_Lean_Array_toJson___redArg(v_inst_199_, v_a_200_);
return v___x_201_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonArray___redArg(lean_object* v_inst_202_){
_start:
{
lean_object* v___x_203_; 
v___x_203_ = lean_alloc_closure((void*)(l_Lean_Array_toJson), 3, 2);
lean_closure_set(v___x_203_, 0, lean_box(0));
lean_closure_set(v___x_203_, 1, v_inst_202_);
return v___x_203_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonArray(lean_object* v_00_u03b1_204_, lean_object* v_inst_205_){
_start:
{
lean_object* v___x_206_; 
v___x_206_ = lean_alloc_closure((void*)(l_Lean_Array_toJson), 3, 2);
lean_closure_set(v___x_206_, 0, lean_box(0));
lean_closure_set(v___x_206_, 1, v_inst_205_);
return v___x_206_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_List_fromJson_x3f___redArg(lean_object* v_inst_207_, lean_object* v_j_208_){
_start:
{
lean_object* v___y_209_; uint8_t v___y_210_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___redArg(v_inst_207_, v_j_208_);
v___y_209_ = _res.v0;
v___y_210_ = _res.v1;
}
if (v___y_210_ == 0)
{
uint8_t v_tag_211_; 
v_tag_211_ = 0;
struct lean_results_1 _res = {v___y_209_, v_tag_211_};
return _res;
}
else
{
lean_object* v___x_212_; uint8_t v_tag_213_; 
v___x_212_ = lean_array_to_list(v___y_209_);
v_tag_213_ = 1;
struct lean_results_1 _res = {v___x_212_, v_tag_213_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_List_fromJson_x3f___redArg___boxed(lean_object* v_inst_214_, lean_object* v_j_215_){
_start:
{
lean_object* v_res_216_; 
{
struct lean_results_1 _res = l_Lean_List_fromJson_x3f___redArg(v_inst_214_, v_j_215_);
v_res_216_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_216_, 0, _res.v0);
}
return v_res_216_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_List_fromJson_x3f(lean_object* v_00_u03b1_217_, lean_object* v_inst_218_, lean_object* v_j_219_){
_start:
{
return l_Lean_List_fromJson_x3f___redArg(v_inst_218_, v_j_219_);
}
}
LEAN_EXPORT lean_object* l_Lean_List_fromJson_x3f___boxed(lean_object* v_00_u03b1_222_, lean_object* v_inst_223_, lean_object* v_j_224_){
_start:
{
lean_object* v_res_225_; 
{
struct lean_results_1 _res = l_Lean_List_fromJson_x3f(v_00_u03b1_222_, v_inst_223_, v_j_224_);
v_res_225_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_225_, 0, _res.v0);
}
return v_res_225_;
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonList___redArg(lean_object* v_inst_226_){
_start:
{
lean_object* v___x_227_; 
v___x_227_ = lean_alloc_closure((void*)(l_Lean_List_fromJson_x3f___boxed), 3, 2);
lean_closure_set(v___x_227_, 0, lean_box(0));
lean_closure_set(v___x_227_, 1, v_inst_226_);
return v___x_227_;
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonList(lean_object* v_00_u03b1_228_, lean_object* v_inst_229_){
_start:
{
lean_object* v___x_230_; 
v___x_230_ = lean_alloc_closure((void*)(l_Lean_List_fromJson_x3f___boxed), 3, 2);
lean_closure_set(v___x_230_, 0, lean_box(0));
lean_closure_set(v___x_230_, 1, v_inst_229_);
return v___x_230_;
}
}
LEAN_EXPORT lean_object* l_Lean_List_toJson___redArg(lean_object* v_inst_231_, lean_object* v_a_232_){
_start:
{
lean_object* v___x_233_; lean_object* v___x_234_; 
v___x_233_ = lean_array_mk(v_a_232_);
v___x_234_ = l_Lean_Array_toJson___redArg(v_inst_231_, v___x_233_);
return v___x_234_;
}
}
LEAN_EXPORT lean_object* l_Lean_List_toJson(lean_object* v_00_u03b1_235_, lean_object* v_inst_236_, lean_object* v_a_237_){
_start:
{
lean_object* v___x_238_; 
v___x_238_ = l_Lean_List_toJson___redArg(v_inst_236_, v_a_237_);
return v___x_238_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonList___redArg(lean_object* v_inst_239_){
_start:
{
lean_object* v___x_240_; 
v___x_240_ = lean_alloc_closure((void*)(l_Lean_List_toJson), 3, 2);
lean_closure_set(v___x_240_, 0, lean_box(0));
lean_closure_set(v___x_240_, 1, v_inst_239_);
return v___x_240_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonList(lean_object* v_00_u03b1_241_, lean_object* v_inst_242_){
_start:
{
lean_object* v___x_243_; 
v___x_243_ = lean_alloc_closure((void*)(l_Lean_List_toJson), 3, 2);
lean_closure_set(v___x_243_, 0, lean_box(0));
lean_closure_set(v___x_243_, 1, v_inst_242_);
return v___x_243_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___redArg(lean_object* v_inst_246_, lean_object* v_x_247_){
_start:
{
if (lean_obj_tag(v_x_247_) == 0)
{
lean_object* v___x_248_; 
lean_dec_ref(v_inst_246_);
v___x_248_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___redArg___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_248_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_248_);
lean_dec_ref(v___x_248_);
return _res;
}
else
{
lean_object* v___x_249_; 
v___x_249_ = lean_apply_1(v_inst_246_, v_x_247_);
if (lean_ptr_tag(v___x_249_) == 0)
{
lean_object* v_a_250_; uint8_t v_tag_251_; 
v_a_250_ = lean_ctor_get(v___x_249_, 0);
lean_inc(v_a_250_);
lean_dec_ref_known(v___x_249_, 1);
v_tag_251_ = 0;
struct lean_results_1 _res = {v_a_250_, v_tag_251_};
return _res;
}
else
{
lean_object* v_a_252_; lean_object* v___x_254_; uint8_t v_isShared_255_; uint8_t v_isSharedCheck_260_; 
v_a_252_ = lean_ctor_get(v___x_249_, 0);
v_isSharedCheck_260_ = !lean_is_exclusive(v___x_249_);
if (v_isSharedCheck_260_ == 0)
{
v___x_254_ = v___x_249_;
v_isShared_255_ = v_isSharedCheck_260_;
goto v_resetjp_253_;
}
else
{
lean_inc(v_a_252_);
lean_dec(v___x_249_);
v___x_254_ = lean_box(0);
v_isShared_255_ = v_isSharedCheck_260_;
goto v_resetjp_253_;
}
v_resetjp_253_:
{
lean_object* v___x_257_; 
if (v_isShared_255_ == 0)
{
v___x_257_ = v___x_254_;
goto v_reusejp_256_;
}
else
{
lean_object* v_reuseFailAlloc_259_; 
v_reuseFailAlloc_259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_259_, 0, v_a_252_);
v___x_257_ = v_reuseFailAlloc_259_;
goto v_reusejp_256_;
}
v_reusejp_256_:
{
uint8_t v_tag_258_; 
v_tag_258_ = 1;
struct lean_results_1 _res = {v___x_257_, v_tag_258_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___redArg___boxed(lean_object* v_inst_261_, lean_object* v_x_262_){
_start:
{
lean_object* v_res_263_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___redArg(v_inst_261_, v_x_262_);
v_res_263_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_263_, 0, _res.v0);
}
return v_res_263_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f(lean_object* v_00_u03b1_264_, lean_object* v_inst_265_, lean_object* v_x_266_){
_start:
{
return l_Lean_Option_fromJson_x3f___redArg(v_inst_265_, v_x_266_);
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___boxed(lean_object* v_00_u03b1_269_, lean_object* v_inst_270_, lean_object* v_x_271_){
_start:
{
lean_object* v_res_272_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f(v_00_u03b1_269_, v_inst_270_, v_x_271_);
v_res_272_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_272_, 0, _res.v0);
}
return v_res_272_;
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonOption___redArg(lean_object* v_inst_273_){
_start:
{
lean_object* v___x_274_; 
v___x_274_ = lean_alloc_closure((void*)(l_Lean_Option_fromJson_x3f___boxed), 3, 2);
lean_closure_set(v___x_274_, 0, lean_box(0));
lean_closure_set(v___x_274_, 1, v_inst_273_);
return v___x_274_;
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonOption(lean_object* v_00_u03b1_275_, lean_object* v_inst_276_){
_start:
{
lean_object* v___x_277_; 
v___x_277_ = lean_alloc_closure((void*)(l_Lean_Option_fromJson_x3f___boxed), 3, 2);
lean_closure_set(v___x_277_, 0, lean_box(0));
lean_closure_set(v___x_277_, 1, v_inst_276_);
return v___x_277_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_toJson___redArg(lean_object* v_inst_278_, lean_object* v_x_279_){
_start:
{
if (!lean_is_scalar(v_x_279_))
{
lean_object* v_val_281_; lean_object* v___x_282_; 
v_val_281_ = lean_ctor_get(v_x_279_, 0);
lean_inc(v_val_281_);
lean_dec_ref_known(v_x_279_, 1);
v___x_282_ = lean_apply_1(v_inst_278_, v_val_281_);
return v___x_282_;
}
else
{
lean_object* v___x_280_; 
lean_dec_ref(v_inst_278_);
v___x_280_ = lean_box(0);
return v___x_280_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_toJson(lean_object* v_00_u03b1_283_, lean_object* v_inst_284_, lean_object* v_x_285_){
_start:
{
lean_object* v___x_286_; 
v___x_286_ = l_Lean_Option_toJson___redArg(v_inst_284_, v_x_285_);
return v___x_286_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonOption___redArg(lean_object* v_inst_287_){
_start:
{
lean_object* v___x_288_; 
v___x_288_ = lean_alloc_closure((void*)(l_Lean_Option_toJson), 3, 2);
lean_closure_set(v___x_288_, 0, lean_box(0));
lean_closure_set(v___x_288_, 1, v_inst_287_);
return v___x_288_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonOption(lean_object* v_00_u03b1_289_, lean_object* v_inst_290_){
_start:
{
lean_object* v___x_291_; 
v___x_291_ = lean_alloc_closure((void*)(l_Lean_Option_toJson), 3, 2);
lean_closure_set(v___x_291_, 0, lean_box(0));
lean_closure_set(v___x_291_, 1, v_inst_290_);
return v___x_291_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Prod_fromJson_x3f___redArg(lean_object* v_inst_293_, lean_object* v_inst_294_, lean_object* v_x_295_){
_start:
{
lean_object* v_j_297_; 
if (lean_obj_tag(v_x_295_) == 4)
{
lean_object* v_elems_305_; lean_object* v___x_306_; lean_object* v___x_307_; uint8_t v___x_308_; 
v_elems_305_ = lean_ctor_get(v_x_295_, 0);
v___x_306_ = lean_array_get_size(v_elems_305_);
v___x_307_ = lean_unsigned_to_nat(2u);
v___x_308_ = lean_nat_dec_eq(v___x_306_, v___x_307_);
if (v___x_308_ == 0)
{
lean_dec_ref(v_inst_294_);
lean_dec_ref(v_inst_293_);
v_j_297_ = v_x_295_;
goto v___jp_296_;
}
else
{
lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; 
lean_inc_ref(v_elems_305_);
lean_dec_ref_known(v_x_295_, 1);
v___x_309_ = lean_unsigned_to_nat(0u);
v___x_310_ = lean_array_fget_borrowed(v_elems_305_, v___x_309_);
lean_inc(v___x_310_);
v___x_311_ = lean_apply_1(v_inst_293_, v___x_310_);
if (lean_ptr_tag(v___x_311_) == 0)
{
lean_object* v_a_312_; uint8_t v_tag_313_; 
lean_dec_ref(v_elems_305_);
lean_dec_ref(v_inst_294_);
v_a_312_ = lean_ctor_get(v___x_311_, 0);
lean_inc(v_a_312_);
lean_dec_ref_known(v___x_311_, 1);
v_tag_313_ = 0;
struct lean_results_1 _res = {v_a_312_, v_tag_313_};
return _res;
}
else
{
lean_object* v_a_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; 
v_a_314_ = lean_ctor_get(v___x_311_, 0);
lean_inc(v_a_314_);
lean_dec_ref_known(v___x_311_, 1);
v___x_315_ = lean_unsigned_to_nat(1u);
v___x_316_ = lean_array_fget(v_elems_305_, v___x_315_);
lean_dec_ref(v_elems_305_);
v___x_317_ = lean_apply_1(v_inst_294_, v___x_316_);
if (lean_ptr_tag(v___x_317_) == 0)
{
lean_object* v_a_318_; uint8_t v_tag_319_; 
lean_dec(v_a_314_);
v_a_318_ = lean_ctor_get(v___x_317_, 0);
lean_inc(v_a_318_);
lean_dec_ref_known(v___x_317_, 1);
v_tag_319_ = 0;
struct lean_results_1 _res = {v_a_318_, v_tag_319_};
return _res;
}
else
{
lean_object* v_a_320_; lean_object* v___x_321_; uint8_t v_tag_322_; 
v_a_320_ = lean_ctor_get(v___x_317_, 0);
lean_inc(v_a_320_);
lean_dec_ref_known(v___x_317_, 1);
v___x_321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_321_, 0, v_a_314_);
lean_ctor_set(v___x_321_, 1, v_a_320_);
v_tag_322_ = 1;
struct lean_results_1 _res = {v___x_321_, v_tag_322_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_inst_294_);
lean_dec_ref(v_inst_293_);
v_j_297_ = v_x_295_;
goto v___jp_296_;
}
v___jp_296_:
{
lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; uint8_t v_tag_304_; 
v___x_298_ = ((lean_object*)(l_Lean_Prod_fromJson_x3f___redArg___closed__0));
v___x_299_ = lean_unsigned_to_nat(80u);
v___x_300_ = l_Lean_Json_pretty(v_j_297_, v___x_299_);
v___x_301_ = lean_string_append(v___x_298_, v___x_300_);
lean_dec_ref(v___x_300_);
v___x_302_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___redArg___closed__11));
v___x_303_ = lean_string_append(v___x_301_, v___x_302_);
v_tag_304_ = 0;
struct lean_results_1 _res = {v___x_303_, v_tag_304_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Prod_fromJson_x3f___redArg___boxed(lean_object* v_inst_323_, lean_object* v_inst_324_, lean_object* v_x_325_){
_start:
{
lean_object* v_res_326_; 
{
struct lean_results_1 _res = l_Lean_Prod_fromJson_x3f___redArg(v_inst_323_, v_inst_324_, v_x_325_);
v_res_326_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_326_, 0, _res.v0);
}
return v_res_326_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Prod_fromJson_x3f(lean_object* v_00_u03b1_327_, lean_object* v_00_u03b2_328_, lean_object* v_inst_329_, lean_object* v_inst_330_, lean_object* v_x_331_){
_start:
{
return l_Lean_Prod_fromJson_x3f___redArg(v_inst_329_, v_inst_330_, v_x_331_);
}
}
LEAN_EXPORT lean_object* l_Lean_Prod_fromJson_x3f___boxed(lean_object* v_00_u03b1_334_, lean_object* v_00_u03b2_335_, lean_object* v_inst_336_, lean_object* v_inst_337_, lean_object* v_x_338_){
_start:
{
lean_object* v_res_339_; 
{
struct lean_results_1 _res = l_Lean_Prod_fromJson_x3f(v_00_u03b1_334_, v_00_u03b2_335_, v_inst_336_, v_inst_337_, v_x_338_);
v_res_339_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_339_, 0, _res.v0);
}
return v_res_339_;
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonProd___redArg(lean_object* v_inst_340_, lean_object* v_inst_341_){
_start:
{
lean_object* v___x_342_; 
v___x_342_ = lean_alloc_closure((void*)(l_Lean_Prod_fromJson_x3f___boxed), 5, 4);
lean_closure_set(v___x_342_, 0, lean_box(0));
lean_closure_set(v___x_342_, 1, lean_box(0));
lean_closure_set(v___x_342_, 2, v_inst_340_);
lean_closure_set(v___x_342_, 3, v_inst_341_);
return v___x_342_;
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonProd(lean_object* v_00_u03b1_343_, lean_object* v_00_u03b2_344_, lean_object* v_inst_345_, lean_object* v_inst_346_){
_start:
{
lean_object* v___x_347_; 
v___x_347_ = lean_alloc_closure((void*)(l_Lean_Prod_fromJson_x3f___boxed), 5, 4);
lean_closure_set(v___x_347_, 0, lean_box(0));
lean_closure_set(v___x_347_, 1, lean_box(0));
lean_closure_set(v___x_347_, 2, v_inst_345_);
lean_closure_set(v___x_347_, 3, v_inst_346_);
return v___x_347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Prod_toJson___redArg(lean_object* v_inst_348_, lean_object* v_inst_349_, lean_object* v_x_350_){
_start:
{
lean_object* v_fst_351_; lean_object* v_snd_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; 
v_fst_351_ = lean_ctor_get(v_x_350_, 0);
lean_inc(v_fst_351_);
v_snd_352_ = lean_ctor_get(v_x_350_, 1);
lean_inc(v_snd_352_);
lean_dec_ref(v_x_350_);
v___x_353_ = lean_apply_1(v_inst_348_, v_fst_351_);
v___x_354_ = lean_apply_1(v_inst_349_, v_snd_352_);
v___x_355_ = lean_unsigned_to_nat(2u);
v___x_356_ = lean_mk_empty_array_with_capacity(v___x_355_);
v___x_357_ = lean_array_push(v___x_356_, v___x_353_);
v___x_358_ = lean_array_push(v___x_357_, v___x_354_);
v___x_359_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_359_, 0, v___x_358_);
return v___x_359_;
}
}
LEAN_EXPORT lean_object* l_Lean_Prod_toJson(lean_object* v_00_u03b1_360_, lean_object* v_00_u03b2_361_, lean_object* v_inst_362_, lean_object* v_inst_363_, lean_object* v_x_364_){
_start:
{
lean_object* v___x_365_; 
v___x_365_ = l_Lean_Prod_toJson___redArg(v_inst_362_, v_inst_363_, v_x_364_);
return v___x_365_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonProd___redArg(lean_object* v_inst_366_, lean_object* v_inst_367_){
_start:
{
lean_object* v___x_368_; 
v___x_368_ = lean_alloc_closure((void*)(l_Lean_Prod_toJson), 5, 4);
lean_closure_set(v___x_368_, 0, lean_box(0));
lean_closure_set(v___x_368_, 1, lean_box(0));
lean_closure_set(v___x_368_, 2, v_inst_366_);
lean_closure_set(v___x_368_, 3, v_inst_367_);
return v___x_368_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonProd(lean_object* v_00_u03b1_369_, lean_object* v_00_u03b2_370_, lean_object* v_inst_371_, lean_object* v_inst_372_){
_start:
{
lean_object* v___x_373_; 
v___x_373_ = lean_alloc_closure((void*)(l_Lean_Prod_toJson), 5, 4);
lean_closure_set(v___x_373_, 0, lean_box(0));
lean_closure_set(v___x_373_, 1, lean_box(0));
lean_closure_set(v___x_373_, 2, v_inst_371_);
lean_closure_set(v___x_373_, 3, v_inst_372_);
return v___x_373_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Name_fromJson_x3f(lean_object* v_j_378_){
_start:
{
lean_object* v___y_379_; uint8_t v___y_380_; 
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_j_378_);
v___y_379_ = _res.v0;
v___y_380_ = _res.v1;
}
if (v___y_380_ == 0)
{
uint8_t v_tag_381_; 
lean_dec(v_j_378_);
v_tag_381_ = 0;
struct lean_results_1 _res = {v___y_379_, v_tag_381_};
return _res;
}
else
{
lean_object* v___x_382_; uint8_t v___x_383_; 
v___x_382_ = ((lean_object*)(l_Lean_Name_fromJson_x3f___closed__0));
v___x_383_ = lean_string_dec_eq(v___y_379_, v___x_382_);
if (v___x_383_ == 0)
{
lean_object* v___x_384_; uint8_t v___x_385_; 
v___x_384_ = l_String_toName(v___y_379_);
v___x_385_ = l_Lean_Name_isAnonymous(v___x_384_);
if (v___x_385_ == 0)
{
uint8_t v_tag_386_; 
lean_dec(v_j_378_);
v_tag_386_ = 1;
struct lean_results_1 _res = {v___x_384_, v_tag_386_};
return _res;
}
else
{
lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; uint8_t v_tag_393_; 
lean_dec(v___x_384_);
v___x_387_ = ((lean_object*)(l_Lean_Name_fromJson_x3f___closed__1));
v___x_388_ = lean_unsigned_to_nat(80u);
v___x_389_ = l_Lean_Json_pretty(v_j_378_, v___x_388_);
v___x_390_ = lean_string_append(v___x_387_, v___x_389_);
lean_dec_ref(v___x_389_);
v___x_391_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___redArg___closed__11));
v___x_392_ = lean_string_append(v___x_390_, v___x_391_);
v_tag_393_ = 0;
struct lean_results_1 _res = {v___x_392_, v_tag_393_};
return _res;
}
}
else
{
lean_object* v___x_394_; 
lean_dec(v___y_379_);
lean_dec(v_j_378_);
v___x_394_ = ((lean_object*)(l_Lean_Name_fromJson_x3f___closed__2));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_394_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_394_);
lean_dec_ref(v___x_394_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_fromJson_x3f___boxed(lean_object* v_j_395_){
_start:
{
lean_object* v_res_396_; 
{
struct lean_results_1 _res = l_Lean_Name_fromJson_x3f(v_j_395_);
v_res_396_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_396_, 0, _res.v0);
}
return v_res_396_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonName___lam__0(lean_object* v_n_399_){
_start:
{
uint8_t v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_400_ = 1;
v___x_401_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_n_399_, v___x_400_);
v___x_402_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_402_, 0, v___x_401_);
return v___x_402_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_NameMap_fromJson_x3f___redArg___lam__0(lean_object* v_inst_405_, lean_object* v_m_406_, lean_object* v_k_407_, lean_object* v_v_408_){
_start:
{
lean_object* v___x_409_; uint8_t v___x_410_; 
v___x_409_ = ((lean_object*)(l_Lean_Name_fromJson_x3f___closed__0));
v___x_410_ = lean_string_dec_eq(v_k_407_, v___x_409_);
if (v___x_410_ == 0)
{
lean_object* v_n_411_; uint8_t v___x_412_; 
lean_inc_ref(v_k_407_);
v_n_411_ = l_String_toName(v_k_407_);
v___x_412_ = l_Lean_Name_isAnonymous(v_n_411_);
if (v___x_412_ == 0)
{
lean_object* v___x_413_; 
lean_dec_ref(v_k_407_);
v___x_413_ = lean_apply_1(v_inst_405_, v_v_408_);
if (lean_ptr_tag(v___x_413_) == 0)
{
lean_object* v_a_414_; uint8_t v_tag_415_; 
lean_dec(v_n_411_);
lean_dec(v_m_406_);
v_a_414_ = lean_ctor_get(v___x_413_, 0);
lean_inc(v_a_414_);
lean_dec_ref_known(v___x_413_, 1);
v_tag_415_ = 0;
struct lean_results_1 _res = {v_a_414_, v_tag_415_};
return _res;
}
else
{
lean_object* v_a_416_; lean_object* v___x_417_; uint8_t v_tag_418_; 
v_a_416_ = lean_ctor_get(v___x_413_, 0);
lean_inc(v_a_416_);
lean_dec_ref_known(v___x_413_, 1);
v___x_417_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_n_411_, v_a_416_, v_m_406_);
v_tag_418_ = 1;
struct lean_results_1 _res = {v___x_417_, v_tag_418_};
return _res;
}
}
else
{
lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; uint8_t v_tag_423_; 
lean_dec(v_n_411_);
lean_dec(v_v_408_);
lean_dec(v_m_406_);
lean_dec_ref(v_inst_405_);
v___x_419_ = ((lean_object*)(l_Lean_Name_fromJson_x3f___closed__1));
v___x_420_ = lean_string_append(v___x_419_, v_k_407_);
lean_dec_ref(v_k_407_);
v___x_421_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___redArg___closed__11));
v___x_422_ = lean_string_append(v___x_420_, v___x_421_);
v_tag_423_ = 0;
struct lean_results_1 _res = {v___x_422_, v_tag_423_};
return _res;
}
}
else
{
lean_object* v___x_424_; 
lean_dec_ref(v_k_407_);
v___x_424_ = lean_apply_1(v_inst_405_, v_v_408_);
if (lean_ptr_tag(v___x_424_) == 0)
{
lean_object* v_a_425_; uint8_t v_tag_426_; 
lean_dec(v_m_406_);
v_a_425_ = lean_ctor_get(v___x_424_, 0);
lean_inc(v_a_425_);
lean_dec_ref_known(v___x_424_, 1);
v_tag_426_ = 0;
struct lean_results_1 _res = {v_a_425_, v_tag_426_};
return _res;
}
else
{
lean_object* v_a_427_; lean_object* v___x_428_; lean_object* v___x_429_; uint8_t v_tag_430_; 
v_a_427_ = lean_ctor_get(v___x_424_, 0);
lean_inc(v_a_427_);
lean_dec_ref_known(v___x_424_, 1);
v___x_428_ = lean_box(0);
v___x_429_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___x_428_, v_a_427_, v_m_406_);
v_tag_430_ = 1;
struct lean_results_1 _res = {v___x_429_, v_tag_430_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_fromJson_x3f___redArg___lam__0___boxed(lean_object* v_inst_431_, lean_object* v_m_432_, lean_object* v_k_433_, lean_object* v_v_434_){
_start:
{
lean_object* v_res_435_; 
{
struct lean_results_1 _res = l_Lean_NameMap_fromJson_x3f___redArg___lam__0(v_inst_431_, v_m_432_, v_k_433_, v_v_434_);
v_res_435_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_435_, 0, _res.v0);
}
return v_res_435_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_NameMap_fromJson_x3f___redArg(lean_object* v_inst_437_, lean_object* v_x_438_){
_start:
{
lean_object* v___x_439_; 
v___x_439_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___redArg___closed__9));
if (lean_obj_tag(v_x_438_) == 5)
{
lean_object* v_kvPairs_440_; lean_object* v___f_441_; lean_object* v___x_442_; lean_object* v___x_443_; 
v_kvPairs_440_ = lean_ctor_get(v_x_438_, 0);
lean_inc(v_kvPairs_440_);
lean_dec_ref_known(v_x_438_, 1);
v___f_441_ = lean_alloc_closure((void*)(l_Lean_NameMap_fromJson_x3f___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_441_, 0, v_inst_437_);
v___x_442_ = lean_box(1);
v___x_443_ = l_Std_DTreeMap_Internal_Impl_foldlM___redArg(v___x_439_, v___f_441_, v___x_442_, v_kvPairs_440_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_443_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_443_);
lean_dec_ref(v___x_443_);
return _res;
}
else
{
lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; uint8_t v_tag_450_; 
lean_dec_ref(v_inst_437_);
v___x_444_ = ((lean_object*)(l_Lean_NameMap_fromJson_x3f___redArg___closed__0));
v___x_445_ = lean_unsigned_to_nat(80u);
v___x_446_ = l_Lean_Json_pretty(v_x_438_, v___x_445_);
v___x_447_ = lean_string_append(v___x_444_, v___x_446_);
lean_dec_ref(v___x_446_);
v___x_448_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___redArg___closed__11));
v___x_449_ = lean_string_append(v___x_447_, v___x_448_);
v_tag_450_ = 0;
struct lean_results_1 _res = {v___x_449_, v_tag_450_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_fromJson_x3f___redArg___boxed(lean_object* v_inst_451_, lean_object* v_x_452_){
_start:
{
lean_object* v_res_453_; 
{
struct lean_results_1 _res = l_Lean_NameMap_fromJson_x3f___redArg(v_inst_451_, v_x_452_);
v_res_453_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_453_, 0, _res.v0);
}
return v_res_453_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_NameMap_fromJson_x3f(lean_object* v_00_u03b1_454_, lean_object* v_inst_455_, lean_object* v_x_456_){
_start:
{
return l_Lean_NameMap_fromJson_x3f___redArg(v_inst_455_, v_x_456_);
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_fromJson_x3f___boxed(lean_object* v_00_u03b1_459_, lean_object* v_inst_460_, lean_object* v_x_461_){
_start:
{
lean_object* v_res_462_; 
{
struct lean_results_1 _res = l_Lean_NameMap_fromJson_x3f(v_00_u03b1_459_, v_inst_460_, v_x_461_);
v_res_462_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_462_, 0, _res.v0);
}
return v_res_462_;
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonNameMap___redArg(lean_object* v_inst_463_){
_start:
{
lean_object* v___x_464_; 
v___x_464_ = lean_alloc_closure((void*)(l_Lean_NameMap_fromJson_x3f___boxed), 3, 2);
lean_closure_set(v___x_464_, 0, lean_box(0));
lean_closure_set(v___x_464_, 1, v_inst_463_);
return v___x_464_;
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonNameMap(lean_object* v_00_u03b1_465_, lean_object* v_inst_466_){
_start:
{
lean_object* v___x_467_; 
v___x_467_ = lean_alloc_closure((void*)(l_Lean_NameMap_fromJson_x3f___boxed), 3, 2);
lean_closure_set(v___x_467_, 0, lean_box(0));
lean_closure_set(v___x_467_, 1, v_inst_466_);
return v___x_467_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_toJson___redArg___lam__0(lean_object* v_inst_469_, lean_object* v_n_470_, lean_object* v_k_471_, lean_object* v_v_472_){
_start:
{
lean_object* v___x_473_; uint8_t v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; 
v___x_473_ = ((lean_object*)(l_Lean_NameMap_toJson___redArg___lam__0___closed__0));
v___x_474_ = 1;
v___x_475_ = l_Lean_Name_toString(v_k_471_, v___x_474_);
v___x_476_ = lean_apply_1(v_inst_469_, v_v_472_);
v___x_477_ = l_Std_DTreeMap_Internal_Impl_insert_x21___redArg(v___x_473_, v___x_475_, v___x_476_, v_n_470_);
return v___x_477_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_toJson___redArg(lean_object* v_inst_478_, lean_object* v_m_479_){
_start:
{
lean_object* v___f_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; 
v___f_480_ = lean_alloc_closure((void*)(l_Lean_NameMap_toJson___redArg___lam__0), 4, 1);
lean_closure_set(v___f_480_, 0, v_inst_478_);
v___x_481_ = lean_box(1);
v___x_482_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_480_, v___x_481_, v_m_479_);
v___x_483_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_483_, 0, v___x_482_);
return v___x_483_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_toJson(lean_object* v_00_u03b1_484_, lean_object* v_inst_485_, lean_object* v_m_486_){
_start:
{
lean_object* v___x_487_; 
v___x_487_ = l_Lean_NameMap_toJson___redArg(v_inst_485_, v_m_486_);
return v___x_487_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonNameMap___redArg(lean_object* v_inst_488_){
_start:
{
lean_object* v___x_489_; 
v___x_489_ = lean_alloc_closure((void*)(l_Lean_NameMap_toJson), 3, 2);
lean_closure_set(v___x_489_, 0, lean_box(0));
lean_closure_set(v___x_489_, 1, v_inst_488_);
return v___x_489_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonNameMap(lean_object* v_00_u03b1_490_, lean_object* v_inst_491_){
_start:
{
lean_object* v___x_492_; 
v___x_492_ = lean_alloc_closure((void*)(l_Lean_NameMap_toJson), 3, 2);
lean_closure_set(v___x_492_, 0, lean_box(0));
lean_closure_set(v___x_492_, 1, v_inst_491_);
return v___x_492_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_bignumFromJson_x3f(lean_object* v_j_494_){
_start:
{
lean_object* v___y_495_; uint8_t v___y_496_; 
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_j_494_);
v___y_495_ = _res.v0;
v___y_496_ = _res.v1;
}
if (v___y_496_ == 0)
{
uint8_t v_tag_497_; 
lean_dec(v_j_494_);
v_tag_497_ = 0;
struct lean_results_1 _res = {v___y_495_, v_tag_497_};
return _res;
}
else
{
lean_object* v___x_498_; 
v___x_498_ = l_Lean_Syntax_decodeNatLitVal_x3f(v___y_495_);
if (lean_obj_tag(v___x_498_) == 1)
{
lean_object* v_val_499_; uint8_t v_tag_500_; 
lean_dec(v_j_494_);
v_val_499_ = lean_ctor_get(v___x_498_, 0);
lean_inc(v_val_499_);
lean_dec_ref_known(v___x_498_, 1);
v_tag_500_ = 1;
struct lean_results_1 _res = {v_val_499_, v_tag_500_};
return _res;
}
else
{
lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; uint8_t v_tag_507_; 
lean_dec(v___x_498_);
v___x_501_ = ((lean_object*)(l_Lean_bignumFromJson_x3f___closed__0));
v___x_502_ = lean_unsigned_to_nat(80u);
v___x_503_ = l_Lean_Json_pretty(v_j_494_, v___x_502_);
v___x_504_ = lean_string_append(v___x_501_, v___x_503_);
lean_dec_ref(v___x_503_);
v___x_505_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___redArg___closed__11));
v___x_506_ = lean_string_append(v___x_504_, v___x_505_);
v_tag_507_ = 0;
struct lean_results_1 _res = {v___x_506_, v_tag_507_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_bignumFromJson_x3f___boxed(lean_object* v_j_508_){
_start:
{
lean_object* v_res_509_; 
{
struct lean_results_1 _res = l_Lean_bignumFromJson_x3f(v_j_508_);
v_res_509_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_509_, 0, _res.v0);
}
return v_res_509_;
}
}
LEAN_EXPORT lean_object* l_Lean_bignumToJson(lean_object* v_n_510_){
_start:
{
lean_object* v___x_511_; lean_object* v___x_512_; 
v___x_511_ = l_Nat_reprFast(v_n_510_);
v___x_512_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_512_, 0, v___x_511_);
return v___x_512_;
}
}
LEAN_EXPORT lean_object* l_Lean_bignumToJson___boxed(lean_object* v_n_513_){
_start:
{
lean_object* v_res_514_; 
v_res_514_ = l_Lean_bignumToJson(v_n_513_);
lean_dec(v_n_513_);
return v_res_514_;
}
}
static lean_object* _init_l_Lean_USize_fromJson_x3f___closed__0(void){
_start:
{
lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; 
v___x_515_ = l_System_Platform_numBits;
v___x_516_ = lean_unsigned_to_nat(2u);
v___x_517_ = lean_nat_pow(v___x_516_, v___x_515_);
return v___x_517_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_USize_fromJson_x3f(lean_object* v_j_520_){
_start:
{
lean_object* v___y_521_; uint8_t v___y_522_; 
lean_inc(v_j_520_);
{
struct lean_results_1 _res = l_Lean_bignumFromJson_x3f(v_j_520_);
v___y_521_ = _res.v0;
v___y_522_ = _res.v1;
}
if (v___y_522_ == 0)
{
uint8_t v_tag_523_; 
lean_dec(v_j_520_);
v_tag_523_ = 0;
struct lean_results_1 _res = {v___y_521_, v_tag_523_};
return _res;
}
else
{
lean_object* v___x_524_; uint8_t v___x_525_; 
v___x_524_ = lean_obj_once(&l_Lean_USize_fromJson_x3f___closed__0, &l_Lean_USize_fromJson_x3f___closed__0_once, _init_l_Lean_USize_fromJson_x3f___closed__0);
v___x_525_ = lean_nat_dec_le(v___x_524_, v___y_521_);
if (v___x_525_ == 0)
{
size_t v___x_526_; uint8_t v_tag_527_; lean_object* v___x_528_; 
lean_dec(v_j_520_);
v___x_526_ = lean_usize_of_nat(v___y_521_);
lean_dec(v___y_521_);
v_tag_527_ = 1;
v___x_528_ = lean_box_usize(v___x_526_);
struct lean_results_1 _res = {v___x_528_, v_tag_527_};
return _res;
}
else
{
lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; uint8_t v_tag_535_; 
lean_dec(v___y_521_);
v___x_529_ = ((lean_object*)(l_Lean_USize_fromJson_x3f___closed__1));
v___x_530_ = lean_unsigned_to_nat(80u);
v___x_531_ = l_Lean_Json_pretty(v_j_520_, v___x_530_);
v___x_532_ = lean_string_append(v___x_529_, v___x_531_);
lean_dec_ref(v___x_531_);
v___x_533_ = ((lean_object*)(l_Lean_USize_fromJson_x3f___closed__2));
v___x_534_ = lean_string_append(v___x_532_, v___x_533_);
v_tag_535_ = 0;
struct lean_results_1 _res = {v___x_534_, v_tag_535_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_USize_fromJson_x3f___boxed(lean_object* v_j_536_){
_start:
{
lean_object* v_res_537_; 
{
struct lean_results_1 _res = l_Lean_USize_fromJson_x3f(v_j_536_);
v_res_537_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_537_, 0, _res.v0);
}
return v_res_537_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonUSize___lam__0(size_t v_v_540_){
_start:
{
lean_object* v___x_541_; lean_object* v___x_542_; 
v___x_541_ = lean_usize_to_nat(v_v_540_);
v___x_542_ = l_Lean_bignumToJson(v___x_541_);
lean_dec(v___x_541_);
return v___x_542_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonUSize___lam__0___boxed(lean_object* v_v_543_){
_start:
{
size_t v_v_boxed_544_; lean_object* v_res_545_; 
v_v_boxed_544_ = lean_unbox_usize(v_v_543_);
lean_dec(v_v_543_);
v_res_545_ = l_Lean_instToJsonUSize___lam__0(v_v_boxed_544_);
return v_res_545_;
}
}
static lean_object* _init_l_Lean_UInt64_fromJson_x3f___closed__0(void){
_start:
{
lean_object* v___x_548_; 
v___x_548_ = lean_cstr_to_nat("18446744073709551616");
return v___x_548_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_UInt64_fromJson_x3f(lean_object* v_j_550_){
_start:
{
lean_object* v___y_551_; uint8_t v___y_552_; 
lean_inc(v_j_550_);
{
struct lean_results_1 _res = l_Lean_bignumFromJson_x3f(v_j_550_);
v___y_551_ = _res.v0;
v___y_552_ = _res.v1;
}
if (v___y_552_ == 0)
{
uint8_t v_tag_553_; 
lean_dec(v_j_550_);
v_tag_553_ = 0;
struct lean_results_1 _res = {v___y_551_, v_tag_553_};
return _res;
}
else
{
lean_object* v___x_554_; uint8_t v___x_555_; 
v___x_554_ = lean_obj_once(&l_Lean_UInt64_fromJson_x3f___closed__0, &l_Lean_UInt64_fromJson_x3f___closed__0_once, _init_l_Lean_UInt64_fromJson_x3f___closed__0);
v___x_555_ = lean_nat_dec_le(v___x_554_, v___y_551_);
if (v___x_555_ == 0)
{
uint64_t v___x_556_; uint8_t v_tag_557_; lean_object* v___x_558_; 
lean_dec(v_j_550_);
v___x_556_ = lean_uint64_of_nat(v___y_551_);
lean_dec(v___y_551_);
v_tag_557_ = 1;
v___x_558_ = lean_box_uint64(v___x_556_);
struct lean_results_1 _res = {v___x_558_, v_tag_557_};
return _res;
}
else
{
lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; uint8_t v_tag_565_; 
lean_dec(v___y_551_);
v___x_559_ = ((lean_object*)(l_Lean_USize_fromJson_x3f___closed__1));
v___x_560_ = lean_unsigned_to_nat(80u);
v___x_561_ = l_Lean_Json_pretty(v_j_550_, v___x_560_);
v___x_562_ = lean_string_append(v___x_559_, v___x_561_);
lean_dec_ref(v___x_561_);
v___x_563_ = ((lean_object*)(l_Lean_UInt64_fromJson_x3f___closed__1));
v___x_564_ = lean_string_append(v___x_562_, v___x_563_);
v_tag_565_ = 0;
struct lean_results_1 _res = {v___x_564_, v_tag_565_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_UInt64_fromJson_x3f___boxed(lean_object* v_j_566_){
_start:
{
lean_object* v_res_567_; 
{
struct lean_results_1 _res = l_Lean_UInt64_fromJson_x3f(v_j_566_);
v_res_567_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_567_, 0, _res.v0);
}
return v_res_567_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonUInt64___lam__0(uint64_t v_v_570_){
_start:
{
lean_object* v___x_571_; lean_object* v___x_572_; 
v___x_571_ = lean_uint64_to_nat(v_v_570_);
v___x_572_ = l_Lean_bignumToJson(v___x_571_);
lean_dec(v___x_571_);
return v___x_572_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonUInt64___lam__0___boxed(lean_object* v_v_573_){
_start:
{
uint64_t v_v_boxed_574_; lean_object* v_res_575_; 
v_v_boxed_574_ = lean_unbox_uint64(v_v_573_);
lean_dec_ref(v_v_573_);
v_res_575_ = l_Lean_instToJsonUInt64___lam__0(v_v_boxed_574_);
return v_res_575_;
}
}
LEAN_EXPORT lean_object* l_Lean_Float_toJson(double v_x_578_){
_start:
{
lean_object* v___x_579_; 
v___x_579_ = l_Lean_JsonNumber_fromFloat_x3f(v_x_578_);
if (lean_ptr_tag(v___x_579_) == 0)
{
lean_object* v_val_580_; lean_object* v___x_582_; uint8_t v_isShared_583_; uint8_t v_isSharedCheck_587_; 
v_val_580_ = lean_ctor_get(v___x_579_, 0);
v_isSharedCheck_587_ = !lean_is_exclusive(v___x_579_);
if (v_isSharedCheck_587_ == 0)
{
v___x_582_ = v___x_579_;
v_isShared_583_ = v_isSharedCheck_587_;
goto v_resetjp_581_;
}
else
{
lean_inc(v_val_580_);
lean_dec(v___x_579_);
v___x_582_ = lean_box(0);
v_isShared_583_ = v_isSharedCheck_587_;
goto v_resetjp_581_;
}
v_resetjp_581_:
{
lean_object* v___x_585_; 
if (v_isShared_583_ == 0)
{
lean_ctor_set_tag(v___x_582_, 3);
v___x_585_ = v___x_582_;
goto v_reusejp_584_;
}
else
{
lean_object* v_reuseFailAlloc_586_; 
v_reuseFailAlloc_586_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_586_, 0, v_val_580_);
v___x_585_ = v_reuseFailAlloc_586_;
goto v_reusejp_584_;
}
v_reusejp_584_:
{
return v___x_585_;
}
}
}
else
{
lean_object* v_val_588_; lean_object* v___x_590_; uint8_t v_isShared_591_; uint8_t v_isSharedCheck_595_; 
v_val_588_ = lean_ctor_get(v___x_579_, 0);
v_isSharedCheck_595_ = !lean_is_exclusive(v___x_579_);
if (v_isSharedCheck_595_ == 0)
{
v___x_590_ = v___x_579_;
v_isShared_591_ = v_isSharedCheck_595_;
goto v_resetjp_589_;
}
else
{
lean_inc(v_val_588_);
lean_dec(v___x_579_);
v___x_590_ = lean_box(0);
v_isShared_591_ = v_isSharedCheck_595_;
goto v_resetjp_589_;
}
v_resetjp_589_:
{
lean_object* v___x_593_; 
if (v_isShared_591_ == 0)
{
lean_ctor_set_tag(v___x_590_, 2);
v___x_593_ = v___x_590_;
goto v_reusejp_592_;
}
else
{
lean_object* v_reuseFailAlloc_594_; 
v_reuseFailAlloc_594_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_594_, 0, v_val_588_);
v___x_593_ = v_reuseFailAlloc_594_;
goto v_reusejp_592_;
}
v_reusejp_592_:
{
return v___x_593_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Float_toJson___boxed(lean_object* v_x_596_){
_start:
{
double v_x_boxed_597_; lean_object* v_res_598_; 
v_x_boxed_597_ = lean_unbox_float(v_x_596_);
lean_dec_ref(v_x_596_);
v_res_598_ = l_Lean_Float_toJson(v_x_boxed_597_);
return v_res_598_;
}
}
static double _init_l_Lean_Float_fromJson_x3f___closed__5(void){
_start:
{
double v___x_607_; double v___x_608_; 
v___x_607_ = lean_float_of_bits(0ULL);
v___x_608_ = lean_float_div(v___x_607_, v___x_607_);
return v___x_608_;
}
}
static lean_object* _init_l_Lean_Float_fromJson_x3f___closed__6___boxed__const__1(void){
_start:
{
double v___x_609_; lean_object* v___x_610_; 
v___x_609_ = lean_float_once(&l_Lean_Float_fromJson_x3f___closed__5, &l_Lean_Float_fromJson_x3f___closed__5_once, _init_l_Lean_Float_fromJson_x3f___closed__5);
v___x_610_ = lean_box_float(v___x_609_);
return v___x_610_;
}
}
static lean_object* _init_l_Lean_Float_fromJson_x3f___closed__6(void){
_start:
{
lean_object* v___x_611_; lean_object* v___x_612_; 
v___x_611_ = l_Lean_Float_fromJson_x3f___closed__6___boxed__const__1;
v___x_612_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_612_, 0, v___x_611_);
return v___x_612_;
}
}
static double _init_l_Lean_Float_fromJson_x3f___closed__7(void){
_start:
{
double v___x_613_; double v___x_614_; double v___x_615_; 
v___x_613_ = lean_float_of_bits(0ULL);
v___x_614_ = lean_float_of_bits(13830554455654793216ULL);
v___x_615_ = lean_float_div(v___x_614_, v___x_613_);
return v___x_615_;
}
}
static lean_object* _init_l_Lean_Float_fromJson_x3f___closed__8___boxed__const__1(void){
_start:
{
double v___x_616_; lean_object* v___x_617_; 
v___x_616_ = lean_float_once(&l_Lean_Float_fromJson_x3f___closed__7, &l_Lean_Float_fromJson_x3f___closed__7_once, _init_l_Lean_Float_fromJson_x3f___closed__7);
v___x_617_ = lean_box_float(v___x_616_);
return v___x_617_;
}
}
static lean_object* _init_l_Lean_Float_fromJson_x3f___closed__8(void){
_start:
{
lean_object* v___x_618_; lean_object* v___x_619_; 
v___x_618_ = l_Lean_Float_fromJson_x3f___closed__8___boxed__const__1;
v___x_619_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_619_, 0, v___x_618_);
return v___x_619_;
}
}
static double _init_l_Lean_Float_fromJson_x3f___closed__9(void){
_start:
{
double v___x_620_; double v___x_621_; double v___x_622_; 
v___x_620_ = lean_float_of_bits(0ULL);
v___x_621_ = lean_float_of_bits(4607182418800017408ULL);
v___x_622_ = lean_float_div(v___x_621_, v___x_620_);
return v___x_622_;
}
}
static lean_object* _init_l_Lean_Float_fromJson_x3f___closed__10___boxed__const__1(void){
_start:
{
double v___x_623_; lean_object* v___x_624_; 
v___x_623_ = lean_float_once(&l_Lean_Float_fromJson_x3f___closed__9, &l_Lean_Float_fromJson_x3f___closed__9_once, _init_l_Lean_Float_fromJson_x3f___closed__9);
v___x_624_ = lean_box_float(v___x_623_);
return v___x_624_;
}
}
static lean_object* _init_l_Lean_Float_fromJson_x3f___closed__10(void){
_start:
{
lean_object* v___x_625_; lean_object* v___x_626_; 
v___x_625_ = l_Lean_Float_fromJson_x3f___closed__10___boxed__const__1;
v___x_626_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_626_, 0, v___x_625_);
return v___x_626_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Float_fromJson_x3f(lean_object* v_x_627_){
_start:
{
switch(lean_obj_tag(v_x_627_))
{
case 3:
{
lean_object* v_s_630_; lean_object* v___x_631_; uint8_t v___x_632_; 
v_s_630_ = lean_ctor_get(v_x_627_, 0);
lean_inc_ref(v_s_630_);
lean_dec_ref_known(v_x_627_, 1);
v___x_631_ = ((lean_object*)(l_Lean_Float_fromJson_x3f___closed__2));
v___x_632_ = lean_string_dec_eq(v_s_630_, v___x_631_);
if (v___x_632_ == 0)
{
lean_object* v___x_633_; uint8_t v___x_634_; 
v___x_633_ = ((lean_object*)(l_Lean_Float_fromJson_x3f___closed__3));
v___x_634_ = lean_string_dec_eq(v_s_630_, v___x_633_);
if (v___x_634_ == 0)
{
lean_object* v___x_635_; uint8_t v___x_636_; 
v___x_635_ = ((lean_object*)(l_Lean_Float_fromJson_x3f___closed__4));
v___x_636_ = lean_string_dec_eq(v_s_630_, v___x_635_);
lean_dec_ref(v_s_630_);
if (v___x_636_ == 0)
{
goto v___jp_628_;
}
else
{
lean_object* v___x_637_; 
v___x_637_ = lean_obj_once(&l_Lean_Float_fromJson_x3f___closed__6, &l_Lean_Float_fromJson_x3f___closed__6_once, _init_l_Lean_Float_fromJson_x3f___closed__6);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_637_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_637_);
lean_dec_ref(v___x_637_);
return _res;
}
}
else
{
lean_object* v___x_638_; 
lean_dec_ref(v_s_630_);
v___x_638_ = lean_obj_once(&l_Lean_Float_fromJson_x3f___closed__8, &l_Lean_Float_fromJson_x3f___closed__8_once, _init_l_Lean_Float_fromJson_x3f___closed__8);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_638_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_638_);
lean_dec_ref(v___x_638_);
return _res;
}
}
else
{
lean_object* v___x_639_; 
lean_dec_ref(v_s_630_);
v___x_639_ = lean_obj_once(&l_Lean_Float_fromJson_x3f___closed__10, &l_Lean_Float_fromJson_x3f___closed__10_once, _init_l_Lean_Float_fromJson_x3f___closed__10);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_639_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_639_);
lean_dec_ref(v___x_639_);
return _res;
}
}
case 2:
{
lean_object* v_n_640_; double v___x_641_; uint8_t v_tag_642_; lean_object* v___x_643_; 
v_n_640_ = lean_ctor_get(v_x_627_, 0);
lean_inc_ref(v_n_640_);
lean_dec_ref_known(v_x_627_, 1);
v___x_641_ = l_Lean_JsonNumber_toFloat(v_n_640_);
v_tag_642_ = 1;
v___x_643_ = lean_box_float(v___x_641_);
struct lean_results_1 _res = {v___x_643_, v_tag_642_};
return _res;
}
default: 
{
lean_dec(v_x_627_);
goto v___jp_628_;
}
}
v___jp_628_:
{
lean_object* v___x_629_; 
v___x_629_ = ((lean_object*)(l_Lean_Float_fromJson_x3f___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_629_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_629_);
lean_dec_ref(v___x_629_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Float_fromJson_x3f___boxed(lean_object* v_x_644_){
_start:
{
lean_object* v_res_645_; 
{
struct lean_results_1 _res = l_Lean_Float_fromJson_x3f(v_x_644_);
v_res_645_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_645_, 0, _res.v0);
}
return v_res_645_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_Structured_fromJson_x3f(lean_object* v_x_649_){
_start:
{
switch(lean_obj_tag(v_x_649_))
{
case 4:
{
lean_object* v_elems_650_; lean_object* v___x_652_; uint8_t v_isShared_653_; uint8_t v_isSharedCheck_658_; 
v_elems_650_ = lean_ctor_get(v_x_649_, 0);
v_isSharedCheck_658_ = !lean_is_exclusive(v_x_649_);
if (v_isSharedCheck_658_ == 0)
{
v___x_652_ = v_x_649_;
v_isShared_653_ = v_isSharedCheck_658_;
goto v_resetjp_651_;
}
else
{
lean_inc(v_elems_650_);
lean_dec(v_x_649_);
v___x_652_ = lean_box(0);
v_isShared_653_ = v_isSharedCheck_658_;
goto v_resetjp_651_;
}
v_resetjp_651_:
{
lean_object* v___x_655_; 
if (v_isShared_653_ == 0)
{
lean_ctor_set_tag(v___x_652_, 0);
v___x_655_ = v___x_652_;
goto v_reusejp_654_;
}
else
{
lean_object* v_reuseFailAlloc_657_; 
v_reuseFailAlloc_657_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_657_, 0, v_elems_650_);
v___x_655_ = v_reuseFailAlloc_657_;
goto v_reusejp_654_;
}
v_reusejp_654_:
{
uint8_t v_tag_656_; 
v_tag_656_ = 1;
struct lean_results_1 _res = {v___x_655_, v_tag_656_};
return _res;
}
}
}
case 5:
{
lean_object* v_kvPairs_659_; lean_object* v___x_661_; uint8_t v_isShared_662_; uint8_t v_isSharedCheck_667_; 
v_kvPairs_659_ = lean_ctor_get(v_x_649_, 0);
v_isSharedCheck_667_ = !lean_is_exclusive(v_x_649_);
if (v_isSharedCheck_667_ == 0)
{
v___x_661_ = v_x_649_;
v_isShared_662_ = v_isSharedCheck_667_;
goto v_resetjp_660_;
}
else
{
lean_inc(v_kvPairs_659_);
lean_dec(v_x_649_);
v___x_661_ = lean_box(0);
v_isShared_662_ = v_isSharedCheck_667_;
goto v_resetjp_660_;
}
v_resetjp_660_:
{
lean_object* v___x_664_; 
if (v_isShared_662_ == 0)
{
lean_ctor_set_tag(v___x_661_, 1);
v___x_664_ = v___x_661_;
goto v_reusejp_663_;
}
else
{
lean_object* v_reuseFailAlloc_666_; 
v_reuseFailAlloc_666_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_666_, 0, v_kvPairs_659_);
v___x_664_ = v_reuseFailAlloc_666_;
goto v_reusejp_663_;
}
v_reusejp_663_:
{
uint8_t v_tag_665_; 
v_tag_665_ = 1;
struct lean_results_1 _res = {v___x_664_, v_tag_665_};
return _res;
}
}
}
default: 
{
lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; uint8_t v_tag_674_; 
v___x_668_ = ((lean_object*)(l_Lean_Json_Structured_fromJson_x3f___closed__0));
v___x_669_ = lean_unsigned_to_nat(80u);
v___x_670_ = l_Lean_Json_pretty(v_x_649_, v___x_669_);
v___x_671_ = lean_string_append(v___x_668_, v___x_670_);
lean_dec_ref(v___x_670_);
v___x_672_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___redArg___closed__11));
v___x_673_ = lean_string_append(v___x_671_, v___x_672_);
v_tag_674_ = 0;
struct lean_results_1 _res = {v___x_673_, v_tag_674_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_fromJson_x3f___boxed(lean_object* v_x_675_){
_start:
{
lean_object* v_res_676_; 
{
struct lean_results_1 _res = l_Lean_Json_Structured_fromJson_x3f(v_x_675_);
v_res_676_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_676_, 0, _res.v0);
}
return v_res_676_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_Structured_toJson(lean_object* v_x_679_){
_start:
{
if (lean_ptr_tag(v_x_679_) == 0)
{
lean_object* v_elems_680_; lean_object* v___x_682_; uint8_t v_isShared_683_; uint8_t v_isSharedCheck_687_; 
v_elems_680_ = lean_ctor_get(v_x_679_, 0);
v_isSharedCheck_687_ = !lean_is_exclusive(v_x_679_);
if (v_isSharedCheck_687_ == 0)
{
v___x_682_ = v_x_679_;
v_isShared_683_ = v_isSharedCheck_687_;
goto v_resetjp_681_;
}
else
{
lean_inc(v_elems_680_);
lean_dec(v_x_679_);
v___x_682_ = lean_box(0);
v_isShared_683_ = v_isSharedCheck_687_;
goto v_resetjp_681_;
}
v_resetjp_681_:
{
lean_object* v___x_685_; 
if (v_isShared_683_ == 0)
{
lean_ctor_set_tag(v___x_682_, 4);
v___x_685_ = v___x_682_;
goto v_reusejp_684_;
}
else
{
lean_object* v_reuseFailAlloc_686_; 
v_reuseFailAlloc_686_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_686_, 0, v_elems_680_);
v___x_685_ = v_reuseFailAlloc_686_;
goto v_reusejp_684_;
}
v_reusejp_684_:
{
return v___x_685_;
}
}
}
else
{
lean_object* v_kvPairs_688_; lean_object* v___x_690_; uint8_t v_isShared_691_; uint8_t v_isSharedCheck_695_; 
v_kvPairs_688_ = lean_ctor_get(v_x_679_, 0);
v_isSharedCheck_695_ = !lean_is_exclusive(v_x_679_);
if (v_isSharedCheck_695_ == 0)
{
v___x_690_ = v_x_679_;
v_isShared_691_ = v_isSharedCheck_695_;
goto v_resetjp_689_;
}
else
{
lean_inc(v_kvPairs_688_);
lean_dec(v_x_679_);
v___x_690_ = lean_box(0);
v_isShared_691_ = v_isSharedCheck_695_;
goto v_resetjp_689_;
}
v_resetjp_689_:
{
lean_object* v___x_693_; 
if (v_isShared_691_ == 0)
{
lean_ctor_set_tag(v___x_690_, 5);
v___x_693_ = v___x_690_;
goto v_reusejp_692_;
}
else
{
lean_object* v_reuseFailAlloc_694_; 
v_reuseFailAlloc_694_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_694_, 0, v_kvPairs_688_);
v___x_693_ = v_reuseFailAlloc_694_;
goto v_reusejp_692_;
}
v_reusejp_692_:
{
return v___x_693_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_toStructured_x3f___redArg(lean_object* v_inst_698_, lean_object* v_v_699_){
_start:
{
lean_object* v___x_700_; 
v___x_700_ = lean_apply_1(v_inst_698_, v_v_699_);
return l_Lean_Json_Structured_fromJson_x3f(v___x_700_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_toStructured_x3f___redArg___boxed(lean_object* v_inst_703_, lean_object* v_v_704_){
_start:
{
lean_object* v_res_705_; 
{
struct lean_results_1 _res = l_Lean_Json_toStructured_x3f___redArg(v_inst_703_, v_v_704_);
v_res_705_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_705_, 0, _res.v0);
}
return v_res_705_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_toStructured_x3f(lean_object* v_00_u03b1_706_, lean_object* v_inst_707_, lean_object* v_v_708_){
_start:
{
return l_Lean_Json_toStructured_x3f___redArg(v_inst_707_, v_v_708_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_toStructured_x3f___boxed(lean_object* v_00_u03b1_711_, lean_object* v_inst_712_, lean_object* v_v_713_){
_start:
{
lean_object* v_res_714_; 
{
struct lean_results_1 _res = l_Lean_Json_toStructured_x3f(v_00_u03b1_711_, v_inst_712_, v_v_713_);
v_res_714_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_714_, 0, _res.v0);
}
return v_res_714_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___redArg(lean_object* v_j_715_, lean_object* v_inst_716_, lean_object* v_k_717_){
_start:
{
lean_object* v___x_718_; lean_object* v___x_719_; 
v___x_718_ = l_Lean_Json_getObjValD(v_j_715_, v_k_717_);
v___x_719_ = lean_apply_1(v_inst_716_, v___x_718_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_719_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_719_);
lean_dec_ref(v___x_719_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___redArg___boxed(lean_object* v_j_720_, lean_object* v_inst_721_, lean_object* v_k_722_){
_start:
{
lean_object* v_res_723_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___redArg(v_j_720_, v_inst_721_, v_k_722_);
v_res_723_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_723_, 0, _res.v0);
}
lean_dec_ref(v_k_722_);
lean_dec(v_j_720_);
return v_res_723_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f(lean_object* v_j_724_, lean_object* v_00_u03b1_725_, lean_object* v_inst_726_, lean_object* v_k_727_){
_start:
{
return l_Lean_Json_getObjValAs_x3f___redArg(v_j_724_, v_inst_726_, v_k_727_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___boxed(lean_object* v_j_730_, lean_object* v_00_u03b1_731_, lean_object* v_inst_732_, lean_object* v_k_733_){
_start:
{
lean_object* v_res_734_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f(v_j_730_, v_00_u03b1_731_, v_inst_732_, v_k_733_);
v_res_734_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_734_, 0, _res.v0);
}
lean_dec_ref(v_k_733_);
lean_dec(v_j_730_);
return v_res_734_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_setObjValAs_x21___redArg(lean_object* v_j_735_, lean_object* v_inst_736_, lean_object* v_k_737_, lean_object* v_v_738_){
_start:
{
lean_object* v___x_739_; lean_object* v___x_740_; 
v___x_739_ = lean_apply_1(v_inst_736_, v_v_738_);
v___x_740_ = l_Lean_Json_setObjVal_x21(v_j_735_, v_k_737_, v___x_739_);
return v___x_740_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_setObjValAs_x21(lean_object* v_j_741_, lean_object* v_00_u03b1_742_, lean_object* v_inst_743_, lean_object* v_k_744_, lean_object* v_v_745_){
_start:
{
lean_object* v___x_746_; 
v___x_746_ = l_Lean_Json_setObjValAs_x21___redArg(v_j_741_, v_inst_743_, v_k_744_, v_v_745_);
return v___x_746_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_opt___redArg(lean_object* v_inst_747_, lean_object* v_k_748_, lean_object* v_x_749_){
_start:
{
if (!lean_is_scalar(v_x_749_))
{
lean_object* v_val_751_; lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; 
v_val_751_ = lean_ctor_get(v_x_749_, 0);
lean_inc(v_val_751_);
lean_dec_ref_known(v_x_749_, 1);
v___x_752_ = lean_apply_1(v_inst_747_, v_val_751_);
v___x_753_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_753_, 0, v_k_748_);
lean_ctor_set(v___x_753_, 1, v___x_752_);
v___x_754_ = lean_box(0);
v___x_755_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_755_, 0, v___x_753_);
lean_ctor_set(v___x_755_, 1, v___x_754_);
return v___x_755_;
}
else
{
lean_object* v___x_750_; 
lean_dec_ref(v_k_748_);
lean_dec_ref(v_inst_747_);
v___x_750_ = lean_box(0);
return v___x_750_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_opt(lean_object* v_00_u03b1_756_, lean_object* v_inst_757_, lean_object* v_k_758_, lean_object* v_x_759_){
_start:
{
lean_object* v___x_760_; 
v___x_760_ = l_Lean_Json_opt___redArg(v_inst_757_, v_k_758_, v_x_759_);
return v___x_760_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getTag_x3f(lean_object* v_x_761_){
_start:
{
switch(lean_obj_tag(v_x_761_))
{
case 3:
{
lean_object* v_s_762_; lean_object* v___x_764_; uint8_t v_isShared_765_; uint8_t v_isSharedCheck_769_; 
v_s_762_ = lean_ctor_get(v_x_761_, 0);
v_isSharedCheck_769_ = !lean_is_exclusive(v_x_761_);
if (v_isSharedCheck_769_ == 0)
{
v___x_764_ = v_x_761_;
v_isShared_765_ = v_isSharedCheck_769_;
goto v_resetjp_763_;
}
else
{
lean_inc(v_s_762_);
lean_dec(v_x_761_);
v___x_764_ = lean_box(0);
v_isShared_765_ = v_isSharedCheck_769_;
goto v_resetjp_763_;
}
v_resetjp_763_:
{
lean_object* v___x_767_; 
if (v_isShared_765_ == 0)
{
lean_ctor_set_tag(v___x_764_, 1);
v___x_767_ = v___x_764_;
goto v_reusejp_766_;
}
else
{
lean_object* v_reuseFailAlloc_768_; 
v_reuseFailAlloc_768_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_768_, 0, v_s_762_);
v___x_767_ = v_reuseFailAlloc_768_;
goto v_reusejp_766_;
}
v_reusejp_766_:
{
return v___x_767_;
}
}
}
case 5:
{
lean_object* v_kvPairs_770_; lean_object* v___y_772_; 
v_kvPairs_770_ = lean_ctor_get(v_x_761_, 0);
lean_inc(v_kvPairs_770_);
lean_dec_ref_known(v_x_761_, 1);
if (!lean_is_scalar(v_kvPairs_770_))
{
lean_object* v_size_777_; 
v_size_777_ = lean_ctor_get(v_kvPairs_770_, 0);
lean_inc(v_size_777_);
v___y_772_ = v_size_777_;
goto v___jp_771_;
}
else
{
lean_object* v___x_778_; 
v___x_778_ = lean_unsigned_to_nat(0u);
v___y_772_ = v___x_778_;
goto v___jp_771_;
}
v___jp_771_:
{
lean_object* v___x_773_; uint8_t v___x_774_; 
v___x_773_ = lean_unsigned_to_nat(1u);
v___x_774_ = lean_nat_dec_eq(v___y_772_, v___x_773_);
lean_dec(v___y_772_);
if (v___x_774_ == 0)
{
lean_object* v___x_775_; 
lean_dec(v_kvPairs_770_);
v___x_775_ = lean_box(0);
return v___x_775_;
}
else
{
lean_object* v___x_776_; 
v___x_776_ = l_Std_DTreeMap_Internal_Impl_minKey_x3f___redArg(v_kvPairs_770_);
lean_dec(v_kvPairs_770_);
return v___x_776_;
}
}
}
default: 
{
lean_object* v___x_779_; 
lean_dec(v_x_761_);
v___x_779_ = lean_box(0);
return v___x_779_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Json_parseTagged_spec__0(lean_object* v_a_780_, lean_object* v_as_781_, size_t v_sz_782_, size_t v_i_783_, lean_object* v_b_784_){
_start:
{
uint8_t v___x_785_; 
v___x_785_ = lean_usize_dec_lt(v_i_783_, v_sz_782_);
if (v___x_785_ == 0)
{
uint8_t v_tag_786_; 
v_tag_786_ = 1;
struct lean_results_1 _res = {v_b_784_, v_tag_786_};
return _res;
}
else
{
lean_object* v_a_787_; lean_object* v___x_788_; lean_object* v___y_789_; uint8_t v___y_790_; 
v_a_787_ = lean_array_uget_borrowed(v_as_781_, v_i_783_);
v___x_788_ = l_Lean_Name_getString_x21(v_a_787_);
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v_a_780_, v___x_788_);
v___y_789_ = _res.v0;
v___y_790_ = _res.v1;
}
lean_dec_ref(v___x_788_);
if (v___y_790_ == 0)
{
uint8_t v_tag_791_; 
lean_dec_ref(v_b_784_);
v_tag_791_ = 0;
struct lean_results_1 _res = {v___y_789_, v_tag_791_};
return _res;
}
else
{
lean_object* v___x_792_; size_t v___x_793_; size_t v___x_794_; 
v___x_792_ = lean_array_push(v_b_784_, v___y_789_);
v___x_793_ = ((size_t)1ULL);
v___x_794_ = lean_usize_add(v_i_783_, v___x_793_);
v_i_783_ = v___x_794_;
v_b_784_ = v___x_792_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Json_parseTagged_spec__0___boxed(lean_object* v_a_797_, lean_object* v_as_798_, lean_object* v_sz_799_, lean_object* v_i_800_, lean_object* v_b_801_){
_start:
{
size_t v_sz_boxed_802_; size_t v_i_boxed_803_; lean_object* v_res_804_; 
v_sz_boxed_802_ = lean_unbox_usize(v_sz_799_);
lean_dec(v_sz_799_);
v_i_boxed_803_ = lean_unbox_usize(v_i_800_);
lean_dec(v_i_800_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Json_parseTagged_spec__0(v_a_797_, v_as_798_, v_sz_boxed_802_, v_i_boxed_803_, v_b_801_);
v_res_804_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_804_, 0, _res.v0);
}
lean_dec_ref(v_as_798_);
lean_dec(v_a_797_);
return v_res_804_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_parseTagged(lean_object* v_json_812_, lean_object* v_tag_813_, lean_object* v_nFields_814_, lean_object* v_fieldNames_x3f_815_){
_start:
{
lean_object* v___x_816_; uint8_t v___x_817_; 
v___x_816_ = lean_unsigned_to_nat(0u);
v___x_817_ = lean_nat_dec_eq(v_nFields_814_, v___x_816_);
if (v___x_817_ == 0)
{
lean_object* v___y_818_; uint8_t v___y_819_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v_json_812_, v_tag_813_);
v___y_818_ = _res.v0;
v___y_819_ = _res.v1;
}
if (v___y_819_ == 0)
{
uint8_t v_tag_820_; 
v_tag_820_ = 0;
struct lean_results_1 _res = {v___y_818_, v_tag_820_};
return _res;
}
else
{
if (!lean_is_scalar(v_fieldNames_x3f_815_))
{
lean_object* v_val_838_; lean_object* v_fields_839_; size_t v_sz_840_; size_t v___x_841_; lean_object* v___y_842_; uint8_t v___y_843_; 
v_val_838_ = lean_ctor_get(v_fieldNames_x3f_815_, 0);
v_fields_839_ = ((lean_object*)(l_Lean_Json_parseTagged___closed__2));
v_sz_840_ = lean_array_size(v_val_838_);
v___x_841_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Json_parseTagged_spec__0(v___y_818_, v_val_838_, v_sz_840_, v___x_841_, v_fields_839_);
v___y_842_ = _res.v0;
v___y_843_ = _res.v1;
}
lean_dec(v___y_818_);
struct lean_results_1 _res = {v___y_842_, v___y_843_};
return _res;
}
else
{
lean_object* v___x_821_; uint8_t v___x_822_; 
v___x_821_ = lean_unsigned_to_nat(1u);
v___x_822_ = lean_nat_dec_eq(v_nFields_814_, v___x_821_);
if (v___x_822_ == 0)
{
lean_object* v___y_823_; uint8_t v___y_824_; 
{
struct lean_results_1 _res = l_Lean_Json_getArr_x3f(v___y_818_);
v___y_823_ = _res.v0;
v___y_824_ = _res.v1;
}
lean_dec(v___y_818_);
if (v___y_824_ == 0)
{
struct lean_results_1 _res = {v___y_823_, v___y_824_};
return _res;
}
else
{
lean_object* v___x_825_; uint8_t v___x_826_; 
v___x_825_ = lean_array_get_size(v___y_823_);
v___x_826_ = lean_nat_dec_eq(v___x_825_, v_nFields_814_);
if (v___x_826_ == 0)
{
lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; uint8_t v_tag_834_; 
lean_dec(v___y_823_);
v___x_827_ = ((lean_object*)(l_Lean_Json_parseTagged___closed__0));
v___x_828_ = l_Nat_reprFast(v___x_825_);
v___x_829_ = lean_string_append(v___x_827_, v___x_828_);
lean_dec_ref(v___x_828_);
v___x_830_ = ((lean_object*)(l_Lean_Json_parseTagged___closed__1));
v___x_831_ = lean_string_append(v___x_829_, v___x_830_);
v___x_832_ = l_Nat_reprFast(v_nFields_814_);
v___x_833_ = lean_string_append(v___x_831_, v___x_832_);
lean_dec_ref(v___x_832_);
v_tag_834_ = 0;
struct lean_results_1 _res = {v___x_833_, v_tag_834_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_823_, v___y_824_};
return _res;
}
}
}
else
{
lean_object* v___x_835_; lean_object* v___x_836_; uint8_t v_tag_837_; 
v___x_835_ = lean_mk_empty_array_with_capacity(v___x_821_);
v___x_836_ = lean_array_push(v___x_835_, v___y_818_);
v_tag_837_ = 1;
struct lean_results_1 _res = {v___x_836_, v_tag_837_};
return _res;
}
}
}
}
else
{
lean_object* v___y_844_; uint8_t v___y_845_; 
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_json_812_);
v___y_844_ = _res.v0;
v___y_845_ = _res.v1;
}
if (v___y_845_ == 0)
{
uint8_t v_tag_846_; 
v_tag_846_ = 0;
struct lean_results_1 _res = {v___y_844_, v_tag_846_};
return _res;
}
else
{
uint8_t v___x_847_; 
v___x_847_ = lean_string_dec_eq(v___y_844_, v_tag_813_);
if (v___x_847_ == 0)
{
lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; uint8_t v_tag_853_; 
v___x_848_ = ((lean_object*)(l_Lean_Json_parseTagged___closed__3));
v___x_849_ = lean_string_append(v___x_848_, v___y_844_);
lean_dec(v___y_844_);
v___x_850_ = ((lean_object*)(l_Lean_Json_parseTagged___closed__1));
v___x_851_ = lean_string_append(v___x_849_, v___x_850_);
v___x_852_ = lean_string_append(v___x_851_, v_tag_813_);
v_tag_853_ = 0;
struct lean_results_1 _res = {v___x_852_, v_tag_853_};
return _res;
}
else
{
lean_object* v___x_854_; 
lean_dec(v___y_844_);
v___x_854_ = ((lean_object*)(l_Lean_Json_parseTagged___closed__4));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_854_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_854_);
lean_dec_ref(v___x_854_);
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_parseTagged___boxed(lean_object* v_json_855_, lean_object* v_tag_856_, lean_object* v_nFields_857_, lean_object* v_fieldNames_x3f_858_){
_start:
{
lean_object* v_res_859_; 
{
struct lean_results_1 _res = l_Lean_Json_parseTagged(v_json_855_, v_tag_856_, v_nFields_857_, v_fieldNames_x3f_858_);
v_res_859_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_859_, 0, _res.v0);
}
lean_dec(v_fieldNames_x3f_858_);
lean_dec(v_nFields_857_);
lean_dec_ref(v_tag_856_);
lean_dec(v_json_855_);
return v_res_859_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_parseCtorFields_spec__0(lean_object* v_a_860_, size_t v_sz_861_, size_t v_i_862_, lean_object* v_bs_863_){
_start:
{
uint8_t v___x_864_; 
v___x_864_ = lean_usize_dec_lt(v_i_862_, v_sz_861_);
if (v___x_864_ == 0)
{
uint8_t v_tag_865_; 
v_tag_865_ = 1;
struct lean_results_1 _res = {v_bs_863_, v_tag_865_};
return _res;
}
else
{
lean_object* v_v_866_; lean_object* v___x_867_; lean_object* v___y_868_; uint8_t v___y_869_; 
v_v_866_ = lean_array_uget_borrowed(v_bs_863_, v_i_862_);
v___x_867_ = l_Lean_Name_getString_x21(v_v_866_);
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v_a_860_, v___x_867_);
v___y_868_ = _res.v0;
v___y_869_ = _res.v1;
}
lean_dec_ref(v___x_867_);
if (v___y_869_ == 0)
{
uint8_t v_tag_870_; 
lean_dec_ref(v_bs_863_);
v_tag_870_ = 0;
struct lean_results_1 _res = {v___y_868_, v_tag_870_};
return _res;
}
else
{
lean_object* v___x_871_; lean_object* v_bs_x27_872_; size_t v___x_873_; size_t v___x_874_; lean_object* v___x_875_; 
v___x_871_ = lean_unsigned_to_nat(0u);
v_bs_x27_872_ = lean_array_uset(v_bs_863_, v_i_862_, v___x_871_);
v___x_873_ = ((size_t)1ULL);
v___x_874_ = lean_usize_add(v_i_862_, v___x_873_);
v___x_875_ = lean_array_uset(v_bs_x27_872_, v_i_862_, v___y_868_);
v_i_862_ = v___x_874_;
v_bs_863_ = v___x_875_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_parseCtorFields_spec__0___boxed(lean_object* v_a_878_, lean_object* v_sz_879_, lean_object* v_i_880_, lean_object* v_bs_881_){
_start:
{
size_t v_sz_boxed_882_; size_t v_i_boxed_883_; lean_object* v_res_884_; 
v_sz_boxed_882_ = lean_unbox_usize(v_sz_879_);
lean_dec(v_sz_879_);
v_i_boxed_883_ = lean_unbox_usize(v_i_880_);
lean_dec(v_i_880_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_parseCtorFields_spec__0(v_a_878_, v_sz_boxed_882_, v_i_boxed_883_, v_bs_881_);
v_res_884_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_884_, 0, _res.v0);
}
lean_dec(v_a_878_);
return v_res_884_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_parseCtorFields(lean_object* v_json_885_, lean_object* v_tag_886_, lean_object* v_nFields_887_, lean_object* v_fieldNames_x3f_888_){
_start:
{
lean_object* v___y_889_; uint8_t v___y_890_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v_json_885_, v_tag_886_);
v___y_889_ = _res.v0;
v___y_890_ = _res.v1;
}
if (v___y_890_ == 0)
{
uint8_t v_tag_891_; 
lean_dec(v_fieldNames_x3f_888_);
v_tag_891_ = 0;
struct lean_results_1 _res = {v___y_889_, v_tag_891_};
return _res;
}
else
{
if (!lean_is_scalar(v_fieldNames_x3f_888_))
{
lean_object* v_val_909_; size_t v_sz_910_; size_t v___x_911_; lean_object* v___y_912_; uint8_t v___y_913_; 
v_val_909_ = lean_ctor_get(v_fieldNames_x3f_888_, 0);
lean_inc(v_val_909_);
lean_dec_ref_known(v_fieldNames_x3f_888_, 1);
v_sz_910_ = lean_array_size(v_val_909_);
v___x_911_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_parseCtorFields_spec__0(v___y_889_, v_sz_910_, v___x_911_, v_val_909_);
v___y_912_ = _res.v0;
v___y_913_ = _res.v1;
}
lean_dec(v___y_889_);
struct lean_results_1 _res = {v___y_912_, v___y_913_};
return _res;
}
else
{
lean_object* v___x_892_; uint8_t v___x_893_; 
v___x_892_ = lean_unsigned_to_nat(1u);
v___x_893_ = lean_nat_dec_eq(v_nFields_887_, v___x_892_);
if (v___x_893_ == 0)
{
lean_object* v___y_894_; uint8_t v___y_895_; 
{
struct lean_results_1 _res = l_Lean_Json_getArr_x3f(v___y_889_);
v___y_894_ = _res.v0;
v___y_895_ = _res.v1;
}
lean_dec(v___y_889_);
if (v___y_895_ == 0)
{
struct lean_results_1 _res = {v___y_894_, v___y_895_};
return _res;
}
else
{
lean_object* v___x_896_; uint8_t v___x_897_; 
v___x_896_ = lean_array_get_size(v___y_894_);
v___x_897_ = lean_nat_dec_eq(v___x_896_, v_nFields_887_);
if (v___x_897_ == 0)
{
lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; uint8_t v_tag_905_; 
lean_dec(v___y_894_);
v___x_898_ = ((lean_object*)(l_Lean_Json_parseTagged___closed__0));
v___x_899_ = l_Nat_reprFast(v___x_896_);
v___x_900_ = lean_string_append(v___x_898_, v___x_899_);
lean_dec_ref(v___x_899_);
v___x_901_ = ((lean_object*)(l_Lean_Json_parseTagged___closed__1));
v___x_902_ = lean_string_append(v___x_900_, v___x_901_);
v___x_903_ = l_Nat_reprFast(v_nFields_887_);
v___x_904_ = lean_string_append(v___x_902_, v___x_903_);
lean_dec_ref(v___x_903_);
v_tag_905_ = 0;
struct lean_results_1 _res = {v___x_904_, v_tag_905_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_894_, v___y_895_};
return _res;
}
}
}
else
{
lean_object* v___x_906_; lean_object* v___x_907_; uint8_t v_tag_908_; 
v___x_906_ = lean_mk_empty_array_with_capacity(v___x_892_);
v___x_907_ = lean_array_push(v___x_906_, v___y_889_);
v_tag_908_ = 1;
struct lean_results_1 _res = {v___x_907_, v_tag_908_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_parseCtorFields___boxed(lean_object* v_json_914_, lean_object* v_tag_915_, lean_object* v_nFields_916_, lean_object* v_fieldNames_x3f_917_){
_start:
{
lean_object* v_res_918_; 
{
struct lean_results_1 _res = l_Lean_Json_parseCtorFields(v_json_914_, v_tag_915_, v_nFields_916_, v_fieldNames_x3f_917_);
v_res_918_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_918_, 0, _res.v0);
}
lean_dec(v_nFields_916_);
lean_dec_ref(v_tag_915_);
lean_dec(v_json_914_);
return v_res_918_;
}
}
lean_object* runtime_initialize_Lean_Data_Json_Printer(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_GetLit(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_Json_FromToJson_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Data_Json_Printer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_GetLit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Float_fromJson_x3f___closed__6___boxed__const__1 = _init_l_Lean_Float_fromJson_x3f___closed__6___boxed__const__1();
lean_mark_persistent(l_Lean_Float_fromJson_x3f___closed__6___boxed__const__1);
l_Lean_Float_fromJson_x3f___closed__8___boxed__const__1 = _init_l_Lean_Float_fromJson_x3f___closed__8___boxed__const__1();
lean_mark_persistent(l_Lean_Float_fromJson_x3f___closed__8___boxed__const__1);
l_Lean_Float_fromJson_x3f___closed__10___boxed__const__1 = _init_l_Lean_Float_fromJson_x3f___closed__10___boxed__const__1();
lean_mark_persistent(l_Lean_Float_fromJson_x3f___closed__10___boxed__const__1);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_Json_FromToJson_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_Json_Printer(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* initialize_Init_Data_Array_GetLit(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_Json_FromToJson_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_Json_Printer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_GetLit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Json_FromToJson_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_Json_FromToJson_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_Json_FromToJson_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
