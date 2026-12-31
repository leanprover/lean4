// Lean compiler output
// Module: Lean.Util.LeanOptions
// Imports: public import Lean.Data.Json.FromToJson.Basic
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
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_String_quote(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Bool_repr___redArg(uint8_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Name_reprPrec(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* l_Lean_JsonNumber_fromNat(lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_NameMap_fromJson_x3f___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_balance___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_array_get_size(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_NameMap_toJson___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_ofString_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_ofString_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_ofBool_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_ofBool_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_ofNat_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_ofNat_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_instInhabitedLeanOptionValue_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_instInhabitedLeanOptionValue_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedLeanOptionValue_default___closed__0_value;
static const lean_ctor_object l_Lean_instInhabitedLeanOptionValue_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_instInhabitedLeanOptionValue_default___closed__0_value)}};
static const lean_object* l_Lean_instInhabitedLeanOptionValue_default___closed__1 = (const lean_object*)&l_Lean_instInhabitedLeanOptionValue_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedLeanOptionValue_default = (const lean_object*)&l_Lean_instInhabitedLeanOptionValue_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedLeanOptionValue = (const lean_object*)&l_Lean_instInhabitedLeanOptionValue_default___closed__1_value;
static const lean_string_object l_Lean_instReprLeanOptionValue_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Lean.LeanOptionValue.ofString"};
static const lean_object* l_Lean_instReprLeanOptionValue_repr___closed__0 = (const lean_object*)&l_Lean_instReprLeanOptionValue_repr___closed__0_value;
static const lean_ctor_object l_Lean_instReprLeanOptionValue_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLeanOptionValue_repr___closed__0_value)}};
static const lean_object* l_Lean_instReprLeanOptionValue_repr___closed__1 = (const lean_object*)&l_Lean_instReprLeanOptionValue_repr___closed__1_value;
static const lean_ctor_object l_Lean_instReprLeanOptionValue_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprLeanOptionValue_repr___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprLeanOptionValue_repr___closed__2 = (const lean_object*)&l_Lean_instReprLeanOptionValue_repr___closed__2_value;
static lean_once_cell_t l_Lean_instReprLeanOptionValue_repr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprLeanOptionValue_repr___closed__3;
static lean_once_cell_t l_Lean_instReprLeanOptionValue_repr___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprLeanOptionValue_repr___closed__4;
static const lean_string_object l_Lean_instReprLeanOptionValue_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lean.LeanOptionValue.ofBool"};
static const lean_object* l_Lean_instReprLeanOptionValue_repr___closed__5 = (const lean_object*)&l_Lean_instReprLeanOptionValue_repr___closed__5_value;
static const lean_ctor_object l_Lean_instReprLeanOptionValue_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLeanOptionValue_repr___closed__5_value)}};
static const lean_object* l_Lean_instReprLeanOptionValue_repr___closed__6 = (const lean_object*)&l_Lean_instReprLeanOptionValue_repr___closed__6_value;
static const lean_ctor_object l_Lean_instReprLeanOptionValue_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprLeanOptionValue_repr___closed__6_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprLeanOptionValue_repr___closed__7 = (const lean_object*)&l_Lean_instReprLeanOptionValue_repr___closed__7_value;
static const lean_string_object l_Lean_instReprLeanOptionValue_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Lean.LeanOptionValue.ofNat"};
static const lean_object* l_Lean_instReprLeanOptionValue_repr___closed__8 = (const lean_object*)&l_Lean_instReprLeanOptionValue_repr___closed__8_value;
static const lean_ctor_object l_Lean_instReprLeanOptionValue_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLeanOptionValue_repr___closed__8_value)}};
static const lean_object* l_Lean_instReprLeanOptionValue_repr___closed__9 = (const lean_object*)&l_Lean_instReprLeanOptionValue_repr___closed__9_value;
static const lean_ctor_object l_Lean_instReprLeanOptionValue_repr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprLeanOptionValue_repr___closed__9_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprLeanOptionValue_repr___closed__10 = (const lean_object*)&l_Lean_instReprLeanOptionValue_repr___closed__10_value;
LEAN_EXPORT lean_object* l_Lean_instReprLeanOptionValue_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprLeanOptionValue_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprLeanOptionValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprLeanOptionValue_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprLeanOptionValue___closed__0 = (const lean_object*)&l_Lean_instReprLeanOptionValue___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprLeanOptionValue = (const lean_object*)&l_Lean_instReprLeanOptionValue___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_ofDataValue_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_toDataValue(lean_object*);
static const lean_closure_object l_Lean_instValueLeanOptionValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_LeanOptionValue_toDataValue, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instValueLeanOptionValue___closed__0 = (const lean_object*)&l_Lean_instValueLeanOptionValue___closed__0_value;
static const lean_closure_object l_Lean_instValueLeanOptionValue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_LeanOptionValue_ofDataValue_x3f, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instValueLeanOptionValue___closed__1 = (const lean_object*)&l_Lean_instValueLeanOptionValue___closed__1_value;
static const lean_ctor_object l_Lean_instValueLeanOptionValue___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_instValueLeanOptionValue___closed__0_value),((lean_object*)&l_Lean_instValueLeanOptionValue___closed__1_value)}};
static const lean_object* l_Lean_instValueLeanOptionValue___closed__2 = (const lean_object*)&l_Lean_instValueLeanOptionValue___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_instValueLeanOptionValue = (const lean_object*)&l_Lean_instValueLeanOptionValue___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_instCoeStringLeanOptionValue___lam__0(lean_object*);
static const lean_closure_object l_Lean_instCoeStringLeanOptionValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instCoeStringLeanOptionValue___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instCoeStringLeanOptionValue___closed__0 = (const lean_object*)&l_Lean_instCoeStringLeanOptionValue___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instCoeStringLeanOptionValue = (const lean_object*)&l_Lean_instCoeStringLeanOptionValue___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instCoeBoolLeanOptionValue___lam__0(uint8_t);
LEAN_EXPORT lean_object* l_Lean_instCoeBoolLeanOptionValue___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_instCoeBoolLeanOptionValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instCoeBoolLeanOptionValue___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instCoeBoolLeanOptionValue___closed__0 = (const lean_object*)&l_Lean_instCoeBoolLeanOptionValue___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instCoeBoolLeanOptionValue = (const lean_object*)&l_Lean_instCoeBoolLeanOptionValue___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instCoeNatLeanOptionValue___lam__0(lean_object*);
static const lean_closure_object l_Lean_instCoeNatLeanOptionValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instCoeNatLeanOptionValue___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instCoeNatLeanOptionValue___closed__0 = (const lean_object*)&l_Lean_instCoeNatLeanOptionValue___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instCoeNatLeanOptionValue = (const lean_object*)&l_Lean_instCoeNatLeanOptionValue___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instOfNatLeanOptionValue(lean_object*);
static const lean_string_object l_Lean_instFromJsonLeanOptionValue___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "invalid LeanOptionValue type"};
static const lean_object* l_Lean_instFromJsonLeanOptionValue___lam__0___closed__0 = (const lean_object*)&l_Lean_instFromJsonLeanOptionValue___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_instFromJsonLeanOptionValue___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_instFromJsonLeanOptionValue___lam__0___closed__0_value)}};
static const lean_object* l_Lean_instFromJsonLeanOptionValue___lam__0___closed__1 = (const lean_object*)&l_Lean_instFromJsonLeanOptionValue___lam__0___closed__1_value;
static lean_once_cell_t l_Lean_instFromJsonLeanOptionValue___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonLeanOptionValue___lam__0___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonLeanOptionValue___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonLeanOptionValue___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_instFromJsonLeanOptionValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instFromJsonLeanOptionValue___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instFromJsonLeanOptionValue___closed__0 = (const lean_object*)&l_Lean_instFromJsonLeanOptionValue___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instFromJsonLeanOptionValue = (const lean_object*)&l_Lean_instFromJsonLeanOptionValue___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instToJsonLeanOptionValue___lam__0(lean_object*);
static const lean_closure_object l_Lean_instToJsonLeanOptionValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToJsonLeanOptionValue___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToJsonLeanOptionValue___closed__0 = (const lean_object*)&l_Lean_instToJsonLeanOptionValue___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToJsonLeanOptionValue = (const lean_object*)&l_Lean_instToJsonLeanOptionValue___closed__0_value;
static const lean_string_object l_Lean_LeanOptionValue_asCliFlagValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\""};
static const lean_object* l_Lean_LeanOptionValue_asCliFlagValue___closed__0 = (const lean_object*)&l_Lean_LeanOptionValue_asCliFlagValue___closed__0_value;
static const lean_string_object l_Lean_LeanOptionValue_asCliFlagValue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Lean_LeanOptionValue_asCliFlagValue___closed__1 = (const lean_object*)&l_Lean_LeanOptionValue_asCliFlagValue___closed__1_value;
static const lean_string_object l_Lean_LeanOptionValue_asCliFlagValue___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lean_LeanOptionValue_asCliFlagValue___closed__2 = (const lean_object*)&l_Lean_LeanOptionValue_asCliFlagValue___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_asCliFlagValue(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_asCliFlagValue___boxed(lean_object*);
static const lean_ctor_object l_Lean_instInhabitedLeanOption_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instInhabitedLeanOptionValue_default___closed__1_value)}};
static const lean_object* l_Lean_instInhabitedLeanOption_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedLeanOption_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedLeanOption_default = (const lean_object*)&l_Lean_instInhabitedLeanOption_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedLeanOption = (const lean_object*)&l_Lean_instInhabitedLeanOption_default___closed__0_value;
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_instReprLeanOption_repr_spec__0(lean_object*);
static const lean_string_object l_Lean_instReprLeanOption_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Lean_instReprLeanOption_repr___redArg___closed__0 = (const lean_object*)&l_Lean_instReprLeanOption_repr___redArg___closed__0_value;
static const lean_string_object l_Lean_instReprLeanOption_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "name"};
static const lean_object* l_Lean_instReprLeanOption_repr___redArg___closed__1 = (const lean_object*)&l_Lean_instReprLeanOption_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_instReprLeanOption_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLeanOption_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_instReprLeanOption_repr___redArg___closed__2 = (const lean_object*)&l_Lean_instReprLeanOption_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_instReprLeanOption_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprLeanOption_repr___redArg___closed__2_value)}};
static const lean_object* l_Lean_instReprLeanOption_repr___redArg___closed__3 = (const lean_object*)&l_Lean_instReprLeanOption_repr___redArg___closed__3_value;
static const lean_string_object l_Lean_instReprLeanOption_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lean_instReprLeanOption_repr___redArg___closed__4 = (const lean_object*)&l_Lean_instReprLeanOption_repr___redArg___closed__4_value;
static const lean_ctor_object l_Lean_instReprLeanOption_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLeanOption_repr___redArg___closed__4_value)}};
static const lean_object* l_Lean_instReprLeanOption_repr___redArg___closed__5 = (const lean_object*)&l_Lean_instReprLeanOption_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_instReprLeanOption_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprLeanOption_repr___redArg___closed__3_value),((lean_object*)&l_Lean_instReprLeanOption_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_instReprLeanOption_repr___redArg___closed__6 = (const lean_object*)&l_Lean_instReprLeanOption_repr___redArg___closed__6_value;
static lean_once_cell_t l_Lean_instReprLeanOption_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprLeanOption_repr___redArg___closed__7;
static const lean_string_object l_Lean_instReprLeanOption_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_instReprLeanOption_repr___redArg___closed__8 = (const lean_object*)&l_Lean_instReprLeanOption_repr___redArg___closed__8_value;
static const lean_ctor_object l_Lean_instReprLeanOption_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLeanOption_repr___redArg___closed__8_value)}};
static const lean_object* l_Lean_instReprLeanOption_repr___redArg___closed__9 = (const lean_object*)&l_Lean_instReprLeanOption_repr___redArg___closed__9_value;
static const lean_string_object l_Lean_instReprLeanOption_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "value"};
static const lean_object* l_Lean_instReprLeanOption_repr___redArg___closed__10 = (const lean_object*)&l_Lean_instReprLeanOption_repr___redArg___closed__10_value;
static const lean_ctor_object l_Lean_instReprLeanOption_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLeanOption_repr___redArg___closed__10_value)}};
static const lean_object* l_Lean_instReprLeanOption_repr___redArg___closed__11 = (const lean_object*)&l_Lean_instReprLeanOption_repr___redArg___closed__11_value;
static lean_once_cell_t l_Lean_instReprLeanOption_repr___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprLeanOption_repr___redArg___closed__12;
static const lean_string_object l_Lean_instReprLeanOption_repr___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Lean_instReprLeanOption_repr___redArg___closed__13 = (const lean_object*)&l_Lean_instReprLeanOption_repr___redArg___closed__13_value;
static lean_once_cell_t l_Lean_instReprLeanOption_repr___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprLeanOption_repr___redArg___closed__14;
static lean_once_cell_t l_Lean_instReprLeanOption_repr___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprLeanOption_repr___redArg___closed__15;
static const lean_ctor_object l_Lean_instReprLeanOption_repr___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLeanOption_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_instReprLeanOption_repr___redArg___closed__16 = (const lean_object*)&l_Lean_instReprLeanOption_repr___redArg___closed__16_value;
static const lean_ctor_object l_Lean_instReprLeanOption_repr___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLeanOption_repr___redArg___closed__13_value)}};
static const lean_object* l_Lean_instReprLeanOption_repr___redArg___closed__17 = (const lean_object*)&l_Lean_instReprLeanOption_repr___redArg___closed__17_value;
LEAN_EXPORT lean_object* l_Lean_instReprLeanOption_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprLeanOption_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprLeanOption_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprLeanOption___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprLeanOption_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprLeanOption___closed__0 = (const lean_object*)&l_Lean_instReprLeanOption___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprLeanOption = (const lean_object*)&l_Lean_instReprLeanOption___closed__0_value;
static const lean_string_object l_Lean_LeanOption_asCliArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-D"};
static const lean_object* l_Lean_LeanOption_asCliArg___closed__0 = (const lean_object*)&l_Lean_LeanOption_asCliArg___closed__0_value;
static const lean_string_object l_Lean_LeanOption_asCliArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "="};
static const lean_object* l_Lean_LeanOption_asCliArg___closed__1 = (const lean_object*)&l_Lean_LeanOption_asCliArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_LeanOption_asCliArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedLeanOptions_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedLeanOptions;
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1_spec__2(lean_object*, lean_object*);
static const lean_string_object l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__0 = (const lean_object*)&l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__0_value;
static const lean_ctor_object l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprLeanOption_repr___redArg___closed__9_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__1 = (const lean_object*)&l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__1_value;
static const lean_string_object l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__2 = (const lean_object*)&l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__2_value;
static lean_once_cell_t l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__3;
static lean_once_cell_t l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__4;
static const lean_ctor_object l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__0_value)}};
static const lean_object* l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__5 = (const lean_object*)&l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__5_value;
static const lean_ctor_object l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__2_value)}};
static const lean_object* l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__6 = (const lean_object*)&l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__6_value;
LEAN_EXPORT lean_object* l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__2_spec__4_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__2(lean_object*, lean_object*);
static const lean_string_object l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[]"};
static const lean_object* l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__0 = (const lean_object*)&l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__0_value;
static const lean_ctor_object l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__0_value)}};
static const lean_object* l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__1 = (const lean_object*)&l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__1_value;
static const lean_string_object l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__2 = (const lean_object*)&l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__2_value;
static const lean_string_object l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__3 = (const lean_object*)&l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__3_value;
static lean_once_cell_t l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__4;
static lean_once_cell_t l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__5;
static const lean_ctor_object l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__2_value)}};
static const lean_object* l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__6 = (const lean_object*)&l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__6_value;
static const lean_ctor_object l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__3_value)}};
static const lean_object* l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__7 = (const lean_object*)&l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__7_value;
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_instReprLeanOptions_repr_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_instReprLeanOptions_repr_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_instReprLeanOptions_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "values"};
static const lean_object* l_Lean_instReprLeanOptions_repr___redArg___closed__0 = (const lean_object*)&l_Lean_instReprLeanOptions_repr___redArg___closed__0_value;
static const lean_ctor_object l_Lean_instReprLeanOptions_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLeanOptions_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_instReprLeanOptions_repr___redArg___closed__1 = (const lean_object*)&l_Lean_instReprLeanOptions_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_instReprLeanOptions_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instReprLeanOptions_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_instReprLeanOptions_repr___redArg___closed__2 = (const lean_object*)&l_Lean_instReprLeanOptions_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_instReprLeanOptions_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprLeanOptions_repr___redArg___closed__2_value),((lean_object*)&l_Lean_instReprLeanOption_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_instReprLeanOptions_repr___redArg___closed__3 = (const lean_object*)&l_Lean_instReprLeanOptions_repr___redArg___closed__3_value;
static lean_once_cell_t l_Lean_instReprLeanOptions_repr___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprLeanOptions_repr___redArg___closed__4;
static const lean_string_object l_Lean_instReprLeanOptions_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.TreeMap.ofList "};
static const lean_object* l_Lean_instReprLeanOptions_repr___redArg___closed__5 = (const lean_object*)&l_Lean_instReprLeanOptions_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_instReprLeanOptions_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLeanOptions_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_instReprLeanOptions_repr___redArg___closed__6 = (const lean_object*)&l_Lean_instReprLeanOptions_repr___redArg___closed__6_value;
LEAN_EXPORT lean_object* l_Lean_instReprLeanOptions_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprLeanOptions_repr___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprLeanOptions_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprLeanOptions_repr___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprLeanOptions___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprLeanOptions_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprLeanOptions___closed__0 = (const lean_object*)&l_Lean_instReprLeanOptions___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprLeanOptions = (const lean_object*)&l_Lean_instReprLeanOptions___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionLeanOptions;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_LeanOptions_ofArray_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_LeanOptions_ofArray_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LeanOptions_ofArray(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LeanOptions_ofArray___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_LeanOptions_append_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_LeanOptions_append_spec__1_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LeanOptions_append(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_LeanOptions_append_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_LeanOptions_append_spec__1(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instAppendLeanOptions___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_LeanOptions_append, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instAppendLeanOptions___closed__0 = (const lean_object*)&l_Lean_instAppendLeanOptions___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instAppendLeanOptions = (const lean_object*)&l_Lean_instAppendLeanOptions___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_LeanOptions_appendArray(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LeanOptions_appendArray___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instHAppendLeanOptionsArrayLeanOption___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_LeanOptions_appendArray___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instHAppendLeanOptionsArrayLeanOption___closed__0 = (const lean_object*)&l_Lean_instHAppendLeanOptionsArrayLeanOption___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instHAppendLeanOptionsArrayLeanOption = (const lean_object*)&l_Lean_instHAppendLeanOptionsArrayLeanOption___closed__0_value;
static const lean_string_object l_Lean_Options_set___at___00Lean_LeanOptions_toOptions_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_set___at___00Lean_LeanOptions_toOptions_spec__0___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00Lean_LeanOptions_toOptions_spec__0___closed__0_value;
static const lean_ctor_object l_Lean_Options_set___at___00Lean_LeanOptions_toOptions_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_set___at___00Lean_LeanOptions_toOptions_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00Lean_LeanOptions_toOptions_spec__0___closed__1 = (const lean_object*)&l_Lean_Options_set___at___00Lean_LeanOptions_toOptions_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_LeanOptions_toOptions_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_LeanOptions_toOptions_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LeanOptions_toOptions(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_LeanOptions_fromOptions_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_LeanOptions_fromOptions_x3f_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LeanOptions_fromOptions_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_LeanOptions_fromOptions_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonLeanOptions___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonLeanOptions___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instFromJsonLeanOptions___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instFromJsonLeanOptions___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_instFromJsonLeanOptionValue___closed__0_value)} };
static const lean_object* l_Lean_instFromJsonLeanOptions___closed__0 = (const lean_object*)&l_Lean_instFromJsonLeanOptions___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instFromJsonLeanOptions = (const lean_object*)&l_Lean_instFromJsonLeanOptions___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instToJsonLeanOptions___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instToJsonLeanOptions___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToJsonLeanOptions___lam__0, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_instToJsonLeanOptionValue___closed__0_value)} };
static const lean_object* l_Lean_instToJsonLeanOptions___closed__0 = (const lean_object*)&l_Lean_instToJsonLeanOptions___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToJsonLeanOptions = (const lean_object*)&l_Lean_instToJsonLeanOptions___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_LeanOptionValue_ctorIdx___impl(v_x_3_);
lean_dec_ref(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
switch(lean_ptr_tag(v_t_5_))
{
case 0:
{
lean_object* v_s_7_; lean_object* v___x_8_; 
v_s_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc_ref(v_s_7_);
lean_dec_ref_known(v_t_5_, 1);
v___x_8_ = lean_apply_1(v_k_6_, v_s_7_);
return v___x_8_;
}
case 1:
{
uint8_t v_b_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v_b_9_ = lean_ctor_get_uint8(v_t_5_, 0);
lean_dec_ref_known(v_t_5_, 0);
v___x_10_ = lean_box(v_b_9_);
v___x_11_ = lean_apply_1(v_k_6_, v___x_10_);
return v___x_11_;
}
case 2:
{
lean_object* v_n_12_; lean_object* v___x_13_; 
v_n_12_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_n_12_);
lean_dec_ref_known(v_t_5_, 1);
v___x_13_ = lean_apply_1(v_k_6_, v_n_12_);
return v___x_13_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_ctorElim(lean_object* v_motive_14_, lean_object* v_ctorIdx_15_, lean_object* v_t_16_, lean_object* v_h_17_, lean_object* v_k_18_){
_start:
{
lean_object* v___x_19_; 
v___x_19_ = l_Lean_LeanOptionValue_ctorElim___redArg(v_t_16_, v_k_18_);
return v___x_19_;
}
}
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_ctorElim___boxed(lean_object* v_motive_20_, lean_object* v_ctorIdx_21_, lean_object* v_t_22_, lean_object* v_h_23_, lean_object* v_k_24_){
_start:
{
lean_object* v_res_25_; 
v_res_25_ = l_Lean_LeanOptionValue_ctorElim(v_motive_20_, v_ctorIdx_21_, v_t_22_, v_h_23_, v_k_24_);
lean_dec(v_ctorIdx_21_);
return v_res_25_;
}
}
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_ofString_elim___redArg(lean_object* v_t_26_, lean_object* v_ofString_27_){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = l_Lean_LeanOptionValue_ctorElim___redArg(v_t_26_, v_ofString_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_ofString_elim(lean_object* v_motive_29_, lean_object* v_t_30_, lean_object* v_h_31_, lean_object* v_ofString_32_){
_start:
{
lean_object* v___x_33_; 
v___x_33_ = l_Lean_LeanOptionValue_ctorElim___redArg(v_t_30_, v_ofString_32_);
return v___x_33_;
}
}
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_ofBool_elim___redArg(lean_object* v_t_34_, lean_object* v_ofBool_35_){
_start:
{
lean_object* v___x_36_; 
v___x_36_ = l_Lean_LeanOptionValue_ctorElim___redArg(v_t_34_, v_ofBool_35_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_ofBool_elim(lean_object* v_motive_37_, lean_object* v_t_38_, lean_object* v_h_39_, lean_object* v_ofBool_40_){
_start:
{
lean_object* v___x_41_; 
v___x_41_ = l_Lean_LeanOptionValue_ctorElim___redArg(v_t_38_, v_ofBool_40_);
return v___x_41_;
}
}
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_ofNat_elim___redArg(lean_object* v_t_42_, lean_object* v_ofNat_43_){
_start:
{
lean_object* v___x_44_; 
v___x_44_ = l_Lean_LeanOptionValue_ctorElim___redArg(v_t_42_, v_ofNat_43_);
return v___x_44_;
}
}
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_ofNat_elim(lean_object* v_motive_45_, lean_object* v_t_46_, lean_object* v_h_47_, lean_object* v_ofNat_48_){
_start:
{
lean_object* v___x_49_; 
v___x_49_ = l_Lean_LeanOptionValue_ctorElim___redArg(v_t_46_, v_ofNat_48_);
return v___x_49_;
}
}
static lean_object* _init_l_Lean_instReprLeanOptionValue_repr___closed__3(void){
_start:
{
lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_61_ = lean_unsigned_to_nat(2u);
v___x_62_ = lean_nat_to_int(v___x_61_);
return v___x_62_;
}
}
static lean_object* _init_l_Lean_instReprLeanOptionValue_repr___closed__4(void){
_start:
{
lean_object* v___x_63_; lean_object* v___x_64_; 
v___x_63_ = lean_unsigned_to_nat(1u);
v___x_64_ = lean_nat_to_int(v___x_63_);
return v___x_64_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprLeanOptionValue_repr(lean_object* v_x_77_, lean_object* v_prec_78_){
_start:
{
switch(lean_ptr_tag(v_x_77_))
{
case 0:
{
lean_object* v_s_79_; lean_object* v___x_81_; uint8_t v_isShared_82_; uint8_t v_isSharedCheck_99_; 
v_s_79_ = lean_ctor_get(v_x_77_, 0);
v_isSharedCheck_99_ = !lean_is_exclusive(v_x_77_);
if (v_isSharedCheck_99_ == 0)
{
v___x_81_ = v_x_77_;
v_isShared_82_ = v_isSharedCheck_99_;
goto v_resetjp_80_;
}
else
{
lean_inc(v_s_79_);
lean_dec(v_x_77_);
v___x_81_ = lean_box(0);
v_isShared_82_ = v_isSharedCheck_99_;
goto v_resetjp_80_;
}
v_resetjp_80_:
{
lean_object* v___y_84_; lean_object* v___x_95_; uint8_t v___x_96_; 
v___x_95_ = lean_unsigned_to_nat(1024u);
v___x_96_ = lean_nat_dec_le(v___x_95_, v_prec_78_);
if (v___x_96_ == 0)
{
lean_object* v___x_97_; 
v___x_97_ = lean_obj_once(&l_Lean_instReprLeanOptionValue_repr___closed__3, &l_Lean_instReprLeanOptionValue_repr___closed__3_once, _init_l_Lean_instReprLeanOptionValue_repr___closed__3);
v___y_84_ = v___x_97_;
goto v___jp_83_;
}
else
{
lean_object* v___x_98_; 
v___x_98_ = lean_obj_once(&l_Lean_instReprLeanOptionValue_repr___closed__4, &l_Lean_instReprLeanOptionValue_repr___closed__4_once, _init_l_Lean_instReprLeanOptionValue_repr___closed__4);
v___y_84_ = v___x_98_;
goto v___jp_83_;
}
v___jp_83_:
{
lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_88_; 
v___x_85_ = ((lean_object*)(l_Lean_instReprLeanOptionValue_repr___closed__2));
v___x_86_ = l_String_quote(v_s_79_);
if (v_isShared_82_ == 0)
{
lean_ctor_set_tag(v___x_81_, 3);
lean_ctor_set(v___x_81_, 0, v___x_86_);
v___x_88_ = v___x_81_;
goto v_reusejp_87_;
}
else
{
lean_object* v_reuseFailAlloc_94_; 
v_reuseFailAlloc_94_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_94_, 0, v___x_86_);
v___x_88_ = v_reuseFailAlloc_94_;
goto v_reusejp_87_;
}
v_reusejp_87_:
{
lean_object* v___x_89_; lean_object* v___x_90_; uint8_t v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; 
v___x_89_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_89_, 0, v___x_85_);
lean_ctor_set(v___x_89_, 1, v___x_88_);
lean_inc(v___y_84_);
v___x_90_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_90_, 0, v___y_84_);
lean_ctor_set(v___x_90_, 1, v___x_89_);
v___x_91_ = 0;
v___x_92_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_92_, 0, v___x_90_);
lean_ctor_set_uint8(v___x_92_, sizeof(void*)*1, v___x_91_);
v___x_93_ = l_Repr_addAppParen(v___x_92_, v_prec_78_);
return v___x_93_;
}
}
}
}
case 1:
{
uint8_t v_b_100_; lean_object* v___y_102_; lean_object* v___x_110_; uint8_t v___x_111_; 
v_b_100_ = lean_ctor_get_uint8(v_x_77_, 0);
lean_dec_ref_known(v_x_77_, 0);
v___x_110_ = lean_unsigned_to_nat(1024u);
v___x_111_ = lean_nat_dec_le(v___x_110_, v_prec_78_);
if (v___x_111_ == 0)
{
lean_object* v___x_112_; 
v___x_112_ = lean_obj_once(&l_Lean_instReprLeanOptionValue_repr___closed__3, &l_Lean_instReprLeanOptionValue_repr___closed__3_once, _init_l_Lean_instReprLeanOptionValue_repr___closed__3);
v___y_102_ = v___x_112_;
goto v___jp_101_;
}
else
{
lean_object* v___x_113_; 
v___x_113_ = lean_obj_once(&l_Lean_instReprLeanOptionValue_repr___closed__4, &l_Lean_instReprLeanOptionValue_repr___closed__4_once, _init_l_Lean_instReprLeanOptionValue_repr___closed__4);
v___y_102_ = v___x_113_;
goto v___jp_101_;
}
v___jp_101_:
{
lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; uint8_t v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; 
v___x_103_ = ((lean_object*)(l_Lean_instReprLeanOptionValue_repr___closed__7));
v___x_104_ = l_Bool_repr___redArg(v_b_100_);
v___x_105_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_105_, 0, v___x_103_);
lean_ctor_set(v___x_105_, 1, v___x_104_);
lean_inc(v___y_102_);
v___x_106_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_106_, 0, v___y_102_);
lean_ctor_set(v___x_106_, 1, v___x_105_);
v___x_107_ = 0;
v___x_108_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_108_, 0, v___x_106_);
lean_ctor_set_uint8(v___x_108_, sizeof(void*)*1, v___x_107_);
v___x_109_ = l_Repr_addAppParen(v___x_108_, v_prec_78_);
return v___x_109_;
}
}
case 2:
{
lean_object* v_n_114_; lean_object* v___x_116_; uint8_t v_isShared_117_; uint8_t v_isSharedCheck_134_; 
v_n_114_ = lean_ctor_get(v_x_77_, 0);
v_isSharedCheck_134_ = !lean_is_exclusive(v_x_77_);
if (v_isSharedCheck_134_ == 0)
{
v___x_116_ = v_x_77_;
v_isShared_117_ = v_isSharedCheck_134_;
goto v_resetjp_115_;
}
else
{
lean_inc(v_n_114_);
lean_dec(v_x_77_);
v___x_116_ = lean_box(0);
v_isShared_117_ = v_isSharedCheck_134_;
goto v_resetjp_115_;
}
v_resetjp_115_:
{
lean_object* v___y_119_; lean_object* v___x_130_; uint8_t v___x_131_; 
v___x_130_ = lean_unsigned_to_nat(1024u);
v___x_131_ = lean_nat_dec_le(v___x_130_, v_prec_78_);
if (v___x_131_ == 0)
{
lean_object* v___x_132_; 
v___x_132_ = lean_obj_once(&l_Lean_instReprLeanOptionValue_repr___closed__3, &l_Lean_instReprLeanOptionValue_repr___closed__3_once, _init_l_Lean_instReprLeanOptionValue_repr___closed__3);
v___y_119_ = v___x_132_;
goto v___jp_118_;
}
else
{
lean_object* v___x_133_; 
v___x_133_ = lean_obj_once(&l_Lean_instReprLeanOptionValue_repr___closed__4, &l_Lean_instReprLeanOptionValue_repr___closed__4_once, _init_l_Lean_instReprLeanOptionValue_repr___closed__4);
v___y_119_ = v___x_133_;
goto v___jp_118_;
}
v___jp_118_:
{
lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_123_; 
v___x_120_ = ((lean_object*)(l_Lean_instReprLeanOptionValue_repr___closed__10));
v___x_121_ = l_Nat_reprFast(v_n_114_);
lean_dec(v_n_114_);
if (v_isShared_117_ == 0)
{
lean_ctor_set_tag(v___x_116_, 3);
lean_ctor_set(v___x_116_, 0, v___x_121_);
v___x_123_ = v___x_116_;
goto v_reusejp_122_;
}
else
{
lean_object* v_reuseFailAlloc_129_; 
v_reuseFailAlloc_129_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_129_, 0, v___x_121_);
v___x_123_ = v_reuseFailAlloc_129_;
goto v_reusejp_122_;
}
v_reusejp_122_:
{
lean_object* v___x_124_; lean_object* v___x_125_; uint8_t v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; 
v___x_124_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_124_, 0, v___x_120_);
lean_ctor_set(v___x_124_, 1, v___x_123_);
lean_inc(v___y_119_);
v___x_125_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_125_, 0, v___y_119_);
lean_ctor_set(v___x_125_, 1, v___x_124_);
v___x_126_ = 0;
v___x_127_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_127_, 0, v___x_125_);
lean_ctor_set_uint8(v___x_127_, sizeof(void*)*1, v___x_126_);
v___x_128_ = l_Repr_addAppParen(v___x_127_, v_prec_78_);
return v___x_128_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprLeanOptionValue_repr___boxed(lean_object* v_x_135_, lean_object* v_prec_136_){
_start:
{
lean_object* v_res_137_; 
v_res_137_ = l_Lean_instReprLeanOptionValue_repr(v_x_135_, v_prec_136_);
lean_dec(v_prec_136_);
return v_res_137_;
}
}
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_ofDataValue_x3f(lean_object* v_x_140_){
_start:
{
switch(lean_ptr_tag(v_x_140_))
{
case 0:
{
lean_object* v_v_141_; lean_object* v___x_143_; uint8_t v_isShared_144_; uint8_t v_isSharedCheck_149_; 
v_v_141_ = lean_ctor_get(v_x_140_, 0);
v_isSharedCheck_149_ = !lean_is_exclusive(v_x_140_);
if (v_isSharedCheck_149_ == 0)
{
v___x_143_ = v_x_140_;
v_isShared_144_ = v_isSharedCheck_149_;
goto v_resetjp_142_;
}
else
{
lean_inc(v_v_141_);
lean_dec(v_x_140_);
v___x_143_ = lean_box(0);
v_isShared_144_ = v_isSharedCheck_149_;
goto v_resetjp_142_;
}
v_resetjp_142_:
{
lean_object* v___x_146_; 
if (v_isShared_144_ == 0)
{
v___x_146_ = v___x_143_;
goto v_reusejp_145_;
}
else
{
lean_object* v_reuseFailAlloc_148_; 
v_reuseFailAlloc_148_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_148_, 0, v_v_141_);
v___x_146_ = v_reuseFailAlloc_148_;
goto v_reusejp_145_;
}
v_reusejp_145_:
{
lean_object* v___x_147_; 
v___x_147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_147_, 0, v___x_146_);
return v___x_147_;
}
}
}
case 1:
{
uint8_t v_v_150_; lean_object* v___x_152_; uint8_t v_isShared_153_; uint8_t v_isSharedCheck_158_; 
v_v_150_ = lean_ctor_get_uint8(v_x_140_, 0);
v_isSharedCheck_158_ = !lean_is_exclusive(v_x_140_);
if (v_isSharedCheck_158_ == 0)
{
v___x_152_ = v_x_140_;
v_isShared_153_ = v_isSharedCheck_158_;
goto v_resetjp_151_;
}
else
{
lean_dec(v_x_140_);
v___x_152_ = lean_box(0);
v_isShared_153_ = v_isSharedCheck_158_;
goto v_resetjp_151_;
}
v_resetjp_151_:
{
lean_object* v___x_155_; 
if (v_isShared_153_ == 0)
{
v___x_155_ = v___x_152_;
goto v_reusejp_154_;
}
else
{
lean_object* v_reuseFailAlloc_157_; 
v_reuseFailAlloc_157_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v_reuseFailAlloc_157_, 0, v_v_150_);
v___x_155_ = v_reuseFailAlloc_157_;
goto v_reusejp_154_;
}
v_reusejp_154_:
{
lean_object* v___x_156_; 
v___x_156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_156_, 0, v___x_155_);
return v___x_156_;
}
}
}
case 3:
{
lean_object* v_v_159_; lean_object* v___x_161_; uint8_t v_isShared_162_; uint8_t v_isSharedCheck_167_; 
v_v_159_ = lean_ctor_get(v_x_140_, 0);
v_isSharedCheck_167_ = !lean_is_exclusive(v_x_140_);
if (v_isSharedCheck_167_ == 0)
{
v___x_161_ = v_x_140_;
v_isShared_162_ = v_isSharedCheck_167_;
goto v_resetjp_160_;
}
else
{
lean_inc(v_v_159_);
lean_dec(v_x_140_);
v___x_161_ = lean_box(0);
v_isShared_162_ = v_isSharedCheck_167_;
goto v_resetjp_160_;
}
v_resetjp_160_:
{
lean_object* v___x_164_; 
if (v_isShared_162_ == 0)
{
lean_ctor_set_tag(v___x_161_, 2);
v___x_164_ = v___x_161_;
goto v_reusejp_163_;
}
else
{
lean_object* v_reuseFailAlloc_166_; 
v_reuseFailAlloc_166_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_166_, 0, v_v_159_);
v___x_164_ = v_reuseFailAlloc_166_;
goto v_reusejp_163_;
}
v_reusejp_163_:
{
lean_object* v___x_165_; 
v___x_165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_165_, 0, v___x_164_);
return v___x_165_;
}
}
}
default: 
{
lean_object* v___x_168_; 
lean_dec_ref(v_x_140_);
v___x_168_ = lean_box(0);
return v___x_168_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_toDataValue(lean_object* v_x_169_){
_start:
{
switch(lean_ptr_tag(v_x_169_))
{
case 0:
{
lean_object* v_s_170_; lean_object* v___x_172_; uint8_t v_isShared_173_; uint8_t v_isSharedCheck_177_; 
v_s_170_ = lean_ctor_get(v_x_169_, 0);
v_isSharedCheck_177_ = !lean_is_exclusive(v_x_169_);
if (v_isSharedCheck_177_ == 0)
{
v___x_172_ = v_x_169_;
v_isShared_173_ = v_isSharedCheck_177_;
goto v_resetjp_171_;
}
else
{
lean_inc(v_s_170_);
lean_dec(v_x_169_);
v___x_172_ = lean_box(0);
v_isShared_173_ = v_isSharedCheck_177_;
goto v_resetjp_171_;
}
v_resetjp_171_:
{
lean_object* v___x_175_; 
if (v_isShared_173_ == 0)
{
v___x_175_ = v___x_172_;
goto v_reusejp_174_;
}
else
{
lean_object* v_reuseFailAlloc_176_; 
v_reuseFailAlloc_176_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_176_, 0, v_s_170_);
v___x_175_ = v_reuseFailAlloc_176_;
goto v_reusejp_174_;
}
v_reusejp_174_:
{
return v___x_175_;
}
}
}
case 1:
{
uint8_t v_b_178_; lean_object* v___x_180_; uint8_t v_isShared_181_; uint8_t v_isSharedCheck_185_; 
v_b_178_ = lean_ctor_get_uint8(v_x_169_, 0);
v_isSharedCheck_185_ = !lean_is_exclusive(v_x_169_);
if (v_isSharedCheck_185_ == 0)
{
v___x_180_ = v_x_169_;
v_isShared_181_ = v_isSharedCheck_185_;
goto v_resetjp_179_;
}
else
{
lean_dec(v_x_169_);
v___x_180_ = lean_box(0);
v_isShared_181_ = v_isSharedCheck_185_;
goto v_resetjp_179_;
}
v_resetjp_179_:
{
lean_object* v___x_183_; 
if (v_isShared_181_ == 0)
{
v___x_183_ = v___x_180_;
goto v_reusejp_182_;
}
else
{
lean_object* v_reuseFailAlloc_184_; 
v_reuseFailAlloc_184_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v_reuseFailAlloc_184_, 0, v_b_178_);
v___x_183_ = v_reuseFailAlloc_184_;
goto v_reusejp_182_;
}
v_reusejp_182_:
{
return v___x_183_;
}
}
}
case 2:
{
lean_object* v_n_186_; lean_object* v___x_188_; uint8_t v_isShared_189_; uint8_t v_isSharedCheck_193_; 
v_n_186_ = lean_ctor_get(v_x_169_, 0);
v_isSharedCheck_193_ = !lean_is_exclusive(v_x_169_);
if (v_isSharedCheck_193_ == 0)
{
v___x_188_ = v_x_169_;
v_isShared_189_ = v_isSharedCheck_193_;
goto v_resetjp_187_;
}
else
{
lean_inc(v_n_186_);
lean_dec(v_x_169_);
v___x_188_ = lean_box(0);
v_isShared_189_ = v_isSharedCheck_193_;
goto v_resetjp_187_;
}
v_resetjp_187_:
{
lean_object* v___x_191_; 
if (v_isShared_189_ == 0)
{
lean_ctor_set_tag(v___x_188_, 3);
v___x_191_ = v___x_188_;
goto v_reusejp_190_;
}
else
{
lean_object* v_reuseFailAlloc_192_; 
v_reuseFailAlloc_192_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_192_, 0, v_n_186_);
v___x_191_ = v_reuseFailAlloc_192_;
goto v_reusejp_190_;
}
v_reusejp_190_:
{
return v___x_191_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_instCoeStringLeanOptionValue___lam__0(lean_object* v_s_200_){
_start:
{
lean_object* v___x_201_; 
v___x_201_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_201_, 0, v_s_200_);
return v___x_201_;
}
}
LEAN_EXPORT lean_object* l_Lean_instCoeBoolLeanOptionValue___lam__0(uint8_t v_b_204_){
_start:
{
lean_object* v___x_205_; 
v___x_205_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_205_, 0, v_b_204_);
return v___x_205_;
}
}
LEAN_EXPORT lean_object* l_Lean_instCoeBoolLeanOptionValue___lam__0___boxed(lean_object* v_b_206_){
_start:
{
uint8_t v_b_boxed_207_; lean_object* v_res_208_; 
v_b_boxed_207_ = lean_unbox(v_b_206_);
v_res_208_ = l_Lean_instCoeBoolLeanOptionValue___lam__0(v_b_boxed_207_);
return v_res_208_;
}
}
LEAN_EXPORT lean_object* l_Lean_instCoeNatLeanOptionValue___lam__0(lean_object* v_n_211_){
_start:
{
lean_object* v___x_212_; 
v___x_212_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_212_, 0, v_n_211_);
return v___x_212_;
}
}
LEAN_EXPORT lean_object* l_Lean_instOfNatLeanOptionValue(lean_object* v_n_215_){
_start:
{
lean_object* v___x_216_; 
v___x_216_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_216_, 0, v_n_215_);
return v___x_216_;
}
}
static lean_object* _init_l_Lean_instFromJsonLeanOptionValue___lam__0___closed__2(void){
_start:
{
lean_object* v_natZero_220_; lean_object* v_intZero_221_; 
v_natZero_220_ = lean_unsigned_to_nat(0u);
v_intZero_221_ = lean_nat_to_int(v_natZero_220_);
return v_intZero_221_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonLeanOptionValue___lam__0(lean_object* v_x_222_){
_start:
{
switch(lean_obj_tag(v_x_222_))
{
case 3:
{
lean_object* v_s_225_; lean_object* v___x_227_; uint8_t v_isShared_228_; uint8_t v_isSharedCheck_233_; 
v_s_225_ = lean_ctor_get(v_x_222_, 0);
v_isSharedCheck_233_ = !lean_is_exclusive(v_x_222_);
if (v_isSharedCheck_233_ == 0)
{
v___x_227_ = v_x_222_;
v_isShared_228_ = v_isSharedCheck_233_;
goto v_resetjp_226_;
}
else
{
lean_inc(v_s_225_);
lean_dec(v_x_222_);
v___x_227_ = lean_box(0);
v_isShared_228_ = v_isSharedCheck_233_;
goto v_resetjp_226_;
}
v_resetjp_226_:
{
lean_object* v___x_230_; 
if (v_isShared_228_ == 0)
{
lean_ctor_set_tag(v___x_227_, 0);
v___x_230_ = v___x_227_;
goto v_reusejp_229_;
}
else
{
lean_object* v_reuseFailAlloc_232_; 
v_reuseFailAlloc_232_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_232_, 0, v_s_225_);
v___x_230_ = v_reuseFailAlloc_232_;
goto v_reusejp_229_;
}
v_reusejp_229_:
{
uint8_t v_tag_231_; 
v_tag_231_ = 1;
struct lean_results_1 _res = {v___x_230_, v_tag_231_};
return _res;
}
}
}
case 1:
{
uint8_t v_b_234_; lean_object* v___x_236_; uint8_t v_isShared_237_; uint8_t v_isSharedCheck_242_; 
v_b_234_ = lean_ctor_get_uint8(v_x_222_, 0);
v_isSharedCheck_242_ = !lean_is_exclusive(v_x_222_);
if (v_isSharedCheck_242_ == 0)
{
v___x_236_ = v_x_222_;
v_isShared_237_ = v_isSharedCheck_242_;
goto v_resetjp_235_;
}
else
{
lean_dec(v_x_222_);
v___x_236_ = lean_box(0);
v_isShared_237_ = v_isSharedCheck_242_;
goto v_resetjp_235_;
}
v_resetjp_235_:
{
lean_object* v___x_239_; 
if (v_isShared_237_ == 0)
{
v___x_239_ = v___x_236_;
goto v_reusejp_238_;
}
else
{
lean_object* v_reuseFailAlloc_241_; 
v_reuseFailAlloc_241_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v_reuseFailAlloc_241_, 0, v_b_234_);
v___x_239_ = v_reuseFailAlloc_241_;
goto v_reusejp_238_;
}
v_reusejp_238_:
{
uint8_t v_tag_240_; 
v_tag_240_ = 1;
struct lean_results_1 _res = {v___x_239_, v_tag_240_};
return _res;
}
}
}
case 2:
{
lean_object* v_n_243_; lean_object* v___x_245_; uint8_t v_isShared_246_; uint8_t v_isSharedCheck_258_; 
v_n_243_ = lean_ctor_get(v_x_222_, 0);
v_isSharedCheck_258_ = !lean_is_exclusive(v_x_222_);
if (v_isSharedCheck_258_ == 0)
{
v___x_245_ = v_x_222_;
v_isShared_246_ = v_isSharedCheck_258_;
goto v_resetjp_244_;
}
else
{
lean_inc(v_n_243_);
lean_dec(v_x_222_);
v___x_245_ = lean_box(0);
v_isShared_246_ = v_isSharedCheck_258_;
goto v_resetjp_244_;
}
v_resetjp_244_:
{
lean_object* v_mantissa_247_; lean_object* v_exponent_248_; lean_object* v_natZero_249_; lean_object* v_intZero_250_; uint8_t v_isNeg_251_; 
v_mantissa_247_ = lean_ctor_get(v_n_243_, 0);
lean_inc(v_mantissa_247_);
v_exponent_248_ = lean_ctor_get(v_n_243_, 1);
lean_inc(v_exponent_248_);
lean_dec_ref(v_n_243_);
v_natZero_249_ = lean_unsigned_to_nat(0u);
v_intZero_250_ = lean_obj_once(&l_Lean_instFromJsonLeanOptionValue___lam__0___closed__2, &l_Lean_instFromJsonLeanOptionValue___lam__0___closed__2_once, _init_l_Lean_instFromJsonLeanOptionValue___lam__0___closed__2);
v_isNeg_251_ = lean_int_dec_lt(v_mantissa_247_, v_intZero_250_);
if (v_isNeg_251_ == 0)
{
uint8_t v___x_252_; 
v___x_252_ = lean_nat_dec_eq(v_exponent_248_, v_natZero_249_);
lean_dec(v_exponent_248_);
if (v___x_252_ == 0)
{
lean_dec(v_mantissa_247_);
lean_del_object(v___x_245_);
goto v___jp_223_;
}
else
{
lean_object* v_a_253_; lean_object* v___x_255_; 
v_a_253_ = lean_nat_abs(v_mantissa_247_);
lean_dec(v_mantissa_247_);
if (v_isShared_246_ == 0)
{
lean_ctor_set(v___x_245_, 0, v_a_253_);
v___x_255_ = v___x_245_;
goto v_reusejp_254_;
}
else
{
lean_object* v_reuseFailAlloc_257_; 
v_reuseFailAlloc_257_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_257_, 0, v_a_253_);
v___x_255_ = v_reuseFailAlloc_257_;
goto v_reusejp_254_;
}
v_reusejp_254_:
{
uint8_t v_tag_256_; 
v_tag_256_ = 1;
struct lean_results_1 _res = {v___x_255_, v_tag_256_};
return _res;
}
}
}
else
{
lean_dec(v_exponent_248_);
lean_dec(v_mantissa_247_);
lean_del_object(v___x_245_);
goto v___jp_223_;
}
}
}
default: 
{
lean_dec(v_x_222_);
goto v___jp_223_;
}
}
v___jp_223_:
{
lean_object* v___x_224_; 
v___x_224_ = ((lean_object*)(l_Lean_instFromJsonLeanOptionValue___lam__0___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_224_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_224_);
lean_dec_ref(v___x_224_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonLeanOptionValue___lam__0___boxed(lean_object* v_x_259_){
_start:
{
lean_object* v_res_260_; 
{
struct lean_results_1 _res = l_Lean_instFromJsonLeanOptionValue___lam__0(v_x_259_);
v_res_260_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_260_, 0, _res.v0);
}
return v_res_260_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonLeanOptionValue___lam__0(lean_object* v_x_263_){
_start:
{
switch(lean_ptr_tag(v_x_263_))
{
case 0:
{
lean_object* v_s_264_; lean_object* v___x_266_; uint8_t v_isShared_267_; uint8_t v_isSharedCheck_271_; 
v_s_264_ = lean_ctor_get(v_x_263_, 0);
v_isSharedCheck_271_ = !lean_is_exclusive(v_x_263_);
if (v_isSharedCheck_271_ == 0)
{
v___x_266_ = v_x_263_;
v_isShared_267_ = v_isSharedCheck_271_;
goto v_resetjp_265_;
}
else
{
lean_inc(v_s_264_);
lean_dec(v_x_263_);
v___x_266_ = lean_box(0);
v_isShared_267_ = v_isSharedCheck_271_;
goto v_resetjp_265_;
}
v_resetjp_265_:
{
lean_object* v___x_269_; 
if (v_isShared_267_ == 0)
{
lean_ctor_set_tag(v___x_266_, 3);
v___x_269_ = v___x_266_;
goto v_reusejp_268_;
}
else
{
lean_object* v_reuseFailAlloc_270_; 
v_reuseFailAlloc_270_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_270_, 0, v_s_264_);
v___x_269_ = v_reuseFailAlloc_270_;
goto v_reusejp_268_;
}
v_reusejp_268_:
{
return v___x_269_;
}
}
}
case 1:
{
uint8_t v_b_272_; lean_object* v___x_274_; uint8_t v_isShared_275_; uint8_t v_isSharedCheck_279_; 
v_b_272_ = lean_ctor_get_uint8(v_x_263_, 0);
v_isSharedCheck_279_ = !lean_is_exclusive(v_x_263_);
if (v_isSharedCheck_279_ == 0)
{
v___x_274_ = v_x_263_;
v_isShared_275_ = v_isSharedCheck_279_;
goto v_resetjp_273_;
}
else
{
lean_dec(v_x_263_);
v___x_274_ = lean_box(0);
v_isShared_275_ = v_isSharedCheck_279_;
goto v_resetjp_273_;
}
v_resetjp_273_:
{
lean_object* v___x_277_; 
if (v_isShared_275_ == 0)
{
v___x_277_ = v___x_274_;
goto v_reusejp_276_;
}
else
{
lean_object* v_reuseFailAlloc_278_; 
v_reuseFailAlloc_278_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v_reuseFailAlloc_278_, 0, v_b_272_);
v___x_277_ = v_reuseFailAlloc_278_;
goto v_reusejp_276_;
}
v_reusejp_276_:
{
return v___x_277_;
}
}
}
case 2:
{
lean_object* v_n_280_; lean_object* v___x_282_; uint8_t v_isShared_283_; uint8_t v_isSharedCheck_288_; 
v_n_280_ = lean_ctor_get(v_x_263_, 0);
v_isSharedCheck_288_ = !lean_is_exclusive(v_x_263_);
if (v_isSharedCheck_288_ == 0)
{
v___x_282_ = v_x_263_;
v_isShared_283_ = v_isSharedCheck_288_;
goto v_resetjp_281_;
}
else
{
lean_inc(v_n_280_);
lean_dec(v_x_263_);
v___x_282_ = lean_box(0);
v_isShared_283_ = v_isSharedCheck_288_;
goto v_resetjp_281_;
}
v_resetjp_281_:
{
lean_object* v___x_284_; lean_object* v___x_286_; 
v___x_284_ = l_Lean_JsonNumber_fromNat(v_n_280_);
if (v_isShared_283_ == 0)
{
lean_ctor_set(v___x_282_, 0, v___x_284_);
v___x_286_ = v___x_282_;
goto v_reusejp_285_;
}
else
{
lean_object* v_reuseFailAlloc_287_; 
v_reuseFailAlloc_287_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_287_, 0, v___x_284_);
v___x_286_ = v_reuseFailAlloc_287_;
goto v_reusejp_285_;
}
v_reusejp_285_:
{
return v___x_286_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_asCliFlagValue(lean_object* v_x_294_){
_start:
{
switch(lean_ptr_tag(v_x_294_))
{
case 0:
{
lean_object* v_s_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; 
v_s_295_ = lean_ctor_get(v_x_294_, 0);
v___x_296_ = ((lean_object*)(l_Lean_LeanOptionValue_asCliFlagValue___closed__0));
v___x_297_ = lean_string_append(v___x_296_, v_s_295_);
v___x_298_ = lean_string_append(v___x_297_, v___x_296_);
return v___x_298_;
}
case 1:
{
uint8_t v_b_299_; 
v_b_299_ = lean_ctor_get_uint8(v_x_294_, 0);
if (v_b_299_ == 0)
{
lean_object* v___x_300_; 
v___x_300_ = ((lean_object*)(l_Lean_LeanOptionValue_asCliFlagValue___closed__1));
return v___x_300_;
}
else
{
lean_object* v___x_301_; 
v___x_301_ = ((lean_object*)(l_Lean_LeanOptionValue_asCliFlagValue___closed__2));
return v___x_301_;
}
}
case 2:
{
lean_object* v_n_302_; lean_object* v___x_303_; 
v_n_302_ = lean_ctor_get(v_x_294_, 0);
v___x_303_ = l_Nat_reprFast(v_n_302_);
return v___x_303_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_LeanOptionValue_asCliFlagValue___boxed(lean_object* v_x_304_){
_start:
{
lean_object* v_res_305_; 
v_res_305_ = l_Lean_LeanOptionValue_asCliFlagValue(v_x_304_);
lean_dec_ref(v_x_304_);
return v_res_305_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_instReprLeanOption_repr_spec__0(lean_object* v_a_311_){
_start:
{
lean_object* v___x_312_; 
v___x_312_ = lean_nat_to_int(v_a_311_);
return v___x_312_;
}
}
static lean_object* _init_l_Lean_instReprLeanOption_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_326_; lean_object* v___x_327_; 
v___x_326_ = lean_unsigned_to_nat(8u);
v___x_327_ = lean_nat_to_int(v___x_326_);
return v___x_327_;
}
}
static lean_object* _init_l_Lean_instReprLeanOption_repr___redArg___closed__12(void){
_start:
{
lean_object* v___x_334_; lean_object* v___x_335_; 
v___x_334_ = lean_unsigned_to_nat(9u);
v___x_335_ = lean_nat_to_int(v___x_334_);
return v___x_335_;
}
}
static lean_object* _init_l_Lean_instReprLeanOption_repr___redArg___closed__14(void){
_start:
{
lean_object* v___x_337_; lean_object* v___x_338_; 
v___x_337_ = ((lean_object*)(l_Lean_instReprLeanOption_repr___redArg___closed__0));
v___x_338_ = lean_string_length(v___x_337_);
return v___x_338_;
}
}
static lean_object* _init_l_Lean_instReprLeanOption_repr___redArg___closed__15(void){
_start:
{
lean_object* v___x_339_; lean_object* v___x_340_; 
v___x_339_ = lean_obj_once(&l_Lean_instReprLeanOption_repr___redArg___closed__14, &l_Lean_instReprLeanOption_repr___redArg___closed__14_once, _init_l_Lean_instReprLeanOption_repr___redArg___closed__14);
v___x_340_ = lean_nat_to_int(v___x_339_);
return v___x_340_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprLeanOption_repr___redArg(lean_object* v_x_345_){
_start:
{
lean_object* v_name_346_; lean_object* v_value_347_; lean_object* v___x_349_; uint8_t v_isShared_350_; uint8_t v_isSharedCheck_381_; 
v_name_346_ = lean_ctor_get(v_x_345_, 0);
v_value_347_ = lean_ctor_get(v_x_345_, 1);
v_isSharedCheck_381_ = !lean_is_exclusive(v_x_345_);
if (v_isSharedCheck_381_ == 0)
{
v___x_349_ = v_x_345_;
v_isShared_350_ = v_isSharedCheck_381_;
goto v_resetjp_348_;
}
else
{
lean_inc(v_value_347_);
lean_inc(v_name_346_);
lean_dec(v_x_345_);
v___x_349_ = lean_box(0);
v_isShared_350_ = v_isSharedCheck_381_;
goto v_resetjp_348_;
}
v_resetjp_348_:
{
lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_357_; 
v___x_351_ = ((lean_object*)(l_Lean_instReprLeanOption_repr___redArg___closed__5));
v___x_352_ = ((lean_object*)(l_Lean_instReprLeanOption_repr___redArg___closed__6));
v___x_353_ = lean_obj_once(&l_Lean_instReprLeanOption_repr___redArg___closed__7, &l_Lean_instReprLeanOption_repr___redArg___closed__7_once, _init_l_Lean_instReprLeanOption_repr___redArg___closed__7);
v___x_354_ = lean_unsigned_to_nat(0u);
v___x_355_ = l_Lean_Name_reprPrec(v_name_346_, v___x_354_);
if (v_isShared_350_ == 0)
{
lean_ctor_set_tag(v___x_349_, 4);
lean_ctor_set(v___x_349_, 1, v___x_355_);
lean_ctor_set(v___x_349_, 0, v___x_353_);
v___x_357_ = v___x_349_;
goto v_reusejp_356_;
}
else
{
lean_object* v_reuseFailAlloc_380_; 
v_reuseFailAlloc_380_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_380_, 0, v___x_353_);
lean_ctor_set(v_reuseFailAlloc_380_, 1, v___x_355_);
v___x_357_ = v_reuseFailAlloc_380_;
goto v_reusejp_356_;
}
v_reusejp_356_:
{
uint8_t v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; 
v___x_358_ = 0;
v___x_359_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_359_, 0, v___x_357_);
lean_ctor_set_uint8(v___x_359_, sizeof(void*)*1, v___x_358_);
v___x_360_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_360_, 0, v___x_352_);
lean_ctor_set(v___x_360_, 1, v___x_359_);
v___x_361_ = ((lean_object*)(l_Lean_instReprLeanOption_repr___redArg___closed__9));
v___x_362_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_362_, 0, v___x_360_);
lean_ctor_set(v___x_362_, 1, v___x_361_);
v___x_363_ = lean_box(1);
v___x_364_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_364_, 0, v___x_362_);
lean_ctor_set(v___x_364_, 1, v___x_363_);
v___x_365_ = ((lean_object*)(l_Lean_instReprLeanOption_repr___redArg___closed__11));
v___x_366_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_366_, 0, v___x_364_);
lean_ctor_set(v___x_366_, 1, v___x_365_);
v___x_367_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_367_, 0, v___x_366_);
lean_ctor_set(v___x_367_, 1, v___x_351_);
v___x_368_ = lean_obj_once(&l_Lean_instReprLeanOption_repr___redArg___closed__12, &l_Lean_instReprLeanOption_repr___redArg___closed__12_once, _init_l_Lean_instReprLeanOption_repr___redArg___closed__12);
v___x_369_ = l_Lean_instReprLeanOptionValue_repr(v_value_347_, v___x_354_);
v___x_370_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_370_, 0, v___x_368_);
lean_ctor_set(v___x_370_, 1, v___x_369_);
v___x_371_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_371_, 0, v___x_370_);
lean_ctor_set_uint8(v___x_371_, sizeof(void*)*1, v___x_358_);
v___x_372_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_372_, 0, v___x_367_);
lean_ctor_set(v___x_372_, 1, v___x_371_);
v___x_373_ = lean_obj_once(&l_Lean_instReprLeanOption_repr___redArg___closed__15, &l_Lean_instReprLeanOption_repr___redArg___closed__15_once, _init_l_Lean_instReprLeanOption_repr___redArg___closed__15);
v___x_374_ = ((lean_object*)(l_Lean_instReprLeanOption_repr___redArg___closed__16));
v___x_375_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_375_, 0, v___x_374_);
lean_ctor_set(v___x_375_, 1, v___x_372_);
v___x_376_ = ((lean_object*)(l_Lean_instReprLeanOption_repr___redArg___closed__17));
v___x_377_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_377_, 0, v___x_375_);
lean_ctor_set(v___x_377_, 1, v___x_376_);
v___x_378_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_378_, 0, v___x_373_);
lean_ctor_set(v___x_378_, 1, v___x_377_);
v___x_379_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_379_, 0, v___x_378_);
lean_ctor_set_uint8(v___x_379_, sizeof(void*)*1, v___x_358_);
return v___x_379_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprLeanOption_repr(lean_object* v_x_382_, lean_object* v_prec_383_){
_start:
{
lean_object* v___x_384_; 
v___x_384_ = l_Lean_instReprLeanOption_repr___redArg(v_x_382_);
return v___x_384_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprLeanOption_repr___boxed(lean_object* v_x_385_, lean_object* v_prec_386_){
_start:
{
lean_object* v_res_387_; 
v_res_387_ = l_Lean_instReprLeanOption_repr(v_x_385_, v_prec_386_);
lean_dec(v_prec_386_);
return v_res_387_;
}
}
LEAN_EXPORT lean_object* l_Lean_LeanOption_asCliArg(lean_object* v_o_392_){
_start:
{
lean_object* v_name_393_; lean_object* v_value_394_; lean_object* v___x_395_; uint8_t v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; 
v_name_393_ = lean_ctor_get(v_o_392_, 0);
lean_inc(v_name_393_);
v_value_394_ = lean_ctor_get(v_o_392_, 1);
lean_inc_ref(v_value_394_);
lean_dec_ref(v_o_392_);
v___x_395_ = ((lean_object*)(l_Lean_LeanOption_asCliArg___closed__0));
v___x_396_ = 1;
v___x_397_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_393_, v___x_396_);
v___x_398_ = lean_string_append(v___x_395_, v___x_397_);
lean_dec_ref(v___x_397_);
v___x_399_ = ((lean_object*)(l_Lean_LeanOption_asCliArg___closed__1));
v___x_400_ = lean_string_append(v___x_398_, v___x_399_);
v___x_401_ = l_Lean_LeanOptionValue_asCliFlagValue(v_value_394_);
lean_dec_ref(v_value_394_);
v___x_402_ = lean_string_append(v___x_400_, v___x_401_);
lean_dec_ref(v___x_401_);
return v___x_402_;
}
}
static lean_object* _init_l_Lean_instInhabitedLeanOptions_default(void){
_start:
{
lean_object* v___x_403_; 
v___x_403_ = lean_box(1);
return v___x_403_;
}
}
static lean_object* _init_l_Lean_instInhabitedLeanOptions(void){
_start:
{
lean_object* v___x_404_; 
v___x_404_ = lean_box(1);
return v___x_404_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1_spec__2_spec__3(lean_object* v_x_405_, lean_object* v_x_406_, lean_object* v_x_407_){
_start:
{
if (!lean_is_scalar(v_x_407_))
{
lean_object* v_head_408_; lean_object* v_tail_409_; lean_object* v___x_411_; uint8_t v_isShared_412_; uint8_t v_isSharedCheck_418_; 
v_head_408_ = lean_ctor_get(v_x_407_, 0);
v_tail_409_ = lean_ctor_get(v_x_407_, 1);
v_isSharedCheck_418_ = !lean_is_exclusive(v_x_407_);
if (v_isSharedCheck_418_ == 0)
{
v___x_411_ = v_x_407_;
v_isShared_412_ = v_isSharedCheck_418_;
goto v_resetjp_410_;
}
else
{
lean_inc(v_tail_409_);
lean_inc(v_head_408_);
lean_dec(v_x_407_);
v___x_411_ = lean_box(0);
v_isShared_412_ = v_isSharedCheck_418_;
goto v_resetjp_410_;
}
v_resetjp_410_:
{
lean_object* v___x_414_; 
lean_inc(v_x_405_);
if (v_isShared_412_ == 0)
{
lean_ctor_set_tag(v___x_411_, 5);
lean_ctor_set(v___x_411_, 1, v_x_405_);
lean_ctor_set(v___x_411_, 0, v_x_406_);
v___x_414_ = v___x_411_;
goto v_reusejp_413_;
}
else
{
lean_object* v_reuseFailAlloc_417_; 
v_reuseFailAlloc_417_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_417_, 0, v_x_406_);
lean_ctor_set(v_reuseFailAlloc_417_, 1, v_x_405_);
v___x_414_ = v_reuseFailAlloc_417_;
goto v_reusejp_413_;
}
v_reusejp_413_:
{
lean_object* v___x_415_; 
v___x_415_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_415_, 0, v___x_414_);
lean_ctor_set(v___x_415_, 1, v_head_408_);
v_x_406_ = v___x_415_;
v_x_407_ = v_tail_409_;
goto _start;
}
}
}
else
{
lean_dec(v_x_405_);
return v_x_406_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1_spec__2(lean_object* v_x_419_, lean_object* v_x_420_){
_start:
{
if (!lean_is_scalar(v_x_419_))
{
lean_object* v_tail_422_; 
v_tail_422_ = lean_ctor_get(v_x_419_, 1);
if (!lean_is_scalar(v_tail_422_))
{
lean_object* v_head_424_; lean_object* v___x_425_; 
lean_inc_ref(v_tail_422_);
v_head_424_ = lean_ctor_get(v_x_419_, 0);
lean_inc(v_head_424_);
lean_dec_ref_known(v_x_419_, 2);
v___x_425_ = l_List_foldl___at___00Std_Format_joinSep___at___00Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1_spec__2_spec__3(v_x_420_, v_head_424_, v_tail_422_);
return v___x_425_;
}
else
{
lean_object* v_head_423_; 
lean_dec(v_x_420_);
v_head_423_ = lean_ctor_get(v_x_419_, 0);
lean_inc(v_head_423_);
lean_dec_ref_known(v_x_419_, 2);
return v_head_423_;
}
}
else
{
lean_object* v___x_421_; 
lean_dec(v_x_420_);
v___x_421_ = lean_box(0);
return v___x_421_;
}
}
}
static lean_object* _init_l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_431_; lean_object* v___x_432_; 
v___x_431_ = ((lean_object*)(l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__0));
v___x_432_ = lean_string_length(v___x_431_);
return v___x_432_;
}
}
static lean_object* _init_l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__4(void){
_start:
{
lean_object* v___x_433_; lean_object* v___x_434_; 
v___x_433_ = lean_obj_once(&l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__3, &l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__3_once, _init_l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__3);
v___x_434_ = lean_nat_to_int(v___x_433_);
return v___x_434_;
}
}
LEAN_EXPORT lean_object* l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg(lean_object* v_x_439_){
_start:
{
lean_object* v_fst_440_; lean_object* v_snd_441_; lean_object* v___x_443_; uint8_t v_isShared_444_; uint8_t v_isSharedCheck_464_; 
v_fst_440_ = lean_ctor_get(v_x_439_, 0);
v_snd_441_ = lean_ctor_get(v_x_439_, 1);
v_isSharedCheck_464_ = !lean_is_exclusive(v_x_439_);
if (v_isSharedCheck_464_ == 0)
{
v___x_443_ = v_x_439_;
v_isShared_444_ = v_isSharedCheck_464_;
goto v_resetjp_442_;
}
else
{
lean_inc(v_snd_441_);
lean_inc(v_fst_440_);
lean_dec(v_x_439_);
v___x_443_ = lean_box(0);
v_isShared_444_ = v_isSharedCheck_464_;
goto v_resetjp_442_;
}
v_resetjp_442_:
{
lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_449_; 
v___x_445_ = lean_unsigned_to_nat(0u);
v___x_446_ = l_Lean_Name_reprPrec(v_fst_440_, v___x_445_);
v___x_447_ = lean_box(0);
if (v_isShared_444_ == 0)
{
lean_ctor_set_tag(v___x_443_, 1);
lean_ctor_set(v___x_443_, 1, v___x_447_);
lean_ctor_set(v___x_443_, 0, v___x_446_);
v___x_449_ = v___x_443_;
goto v_reusejp_448_;
}
else
{
lean_object* v_reuseFailAlloc_463_; 
v_reuseFailAlloc_463_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_463_, 0, v___x_446_);
lean_ctor_set(v_reuseFailAlloc_463_, 1, v___x_447_);
v___x_449_ = v_reuseFailAlloc_463_;
goto v_reusejp_448_;
}
v_reusejp_448_:
{
lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; uint8_t v___x_461_; lean_object* v___x_462_; 
v___x_450_ = l_Lean_instReprLeanOptionValue_repr(v_snd_441_, v___x_445_);
v___x_451_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_451_, 0, v___x_450_);
lean_ctor_set(v___x_451_, 1, v___x_449_);
v___x_452_ = l_List_reverse___redArg(v___x_451_);
v___x_453_ = ((lean_object*)(l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__1));
v___x_454_ = l_Std_Format_joinSep___at___00Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1_spec__2(v___x_452_, v___x_453_);
v___x_455_ = lean_obj_once(&l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__4, &l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__4_once, _init_l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__4);
v___x_456_ = ((lean_object*)(l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__5));
v___x_457_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_457_, 0, v___x_456_);
lean_ctor_set(v___x_457_, 1, v___x_454_);
v___x_458_ = ((lean_object*)(l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__6));
v___x_459_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_459_, 0, v___x_457_);
lean_ctor_set(v___x_459_, 1, v___x_458_);
v___x_460_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_460_, 0, v___x_455_);
lean_ctor_set(v___x_460_, 1, v___x_459_);
v___x_461_ = 0;
v___x_462_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_462_, 0, v___x_460_);
lean_ctor_set_uint8(v___x_462_, sizeof(void*)*1, v___x_461_);
return v___x_462_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__2_spec__4_spec__6(lean_object* v_x_465_, lean_object* v_x_466_, lean_object* v_x_467_){
_start:
{
if (!lean_is_scalar(v_x_467_))
{
lean_object* v_head_468_; lean_object* v_tail_469_; lean_object* v___x_471_; uint8_t v_isShared_472_; uint8_t v_isSharedCheck_479_; 
v_head_468_ = lean_ctor_get(v_x_467_, 0);
v_tail_469_ = lean_ctor_get(v_x_467_, 1);
v_isSharedCheck_479_ = !lean_is_exclusive(v_x_467_);
if (v_isSharedCheck_479_ == 0)
{
v___x_471_ = v_x_467_;
v_isShared_472_ = v_isSharedCheck_479_;
goto v_resetjp_470_;
}
else
{
lean_inc(v_tail_469_);
lean_inc(v_head_468_);
lean_dec(v_x_467_);
v___x_471_ = lean_box(0);
v_isShared_472_ = v_isSharedCheck_479_;
goto v_resetjp_470_;
}
v_resetjp_470_:
{
lean_object* v___x_474_; 
lean_inc(v_x_465_);
if (v_isShared_472_ == 0)
{
lean_ctor_set_tag(v___x_471_, 5);
lean_ctor_set(v___x_471_, 1, v_x_465_);
lean_ctor_set(v___x_471_, 0, v_x_466_);
v___x_474_ = v___x_471_;
goto v_reusejp_473_;
}
else
{
lean_object* v_reuseFailAlloc_478_; 
v_reuseFailAlloc_478_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_478_, 0, v_x_466_);
lean_ctor_set(v_reuseFailAlloc_478_, 1, v_x_465_);
v___x_474_ = v_reuseFailAlloc_478_;
goto v_reusejp_473_;
}
v_reusejp_473_:
{
lean_object* v___x_475_; lean_object* v___x_476_; 
v___x_475_ = l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg(v_head_468_);
v___x_476_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_476_, 0, v___x_474_);
lean_ctor_set(v___x_476_, 1, v___x_475_);
v_x_466_ = v___x_476_;
v_x_467_ = v_tail_469_;
goto _start;
}
}
}
else
{
lean_dec(v_x_465_);
return v_x_466_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__2_spec__4(lean_object* v_x_480_, lean_object* v_x_481_, lean_object* v_x_482_){
_start:
{
if (!lean_is_scalar(v_x_482_))
{
lean_object* v_head_483_; lean_object* v_tail_484_; lean_object* v___x_486_; uint8_t v_isShared_487_; uint8_t v_isSharedCheck_494_; 
v_head_483_ = lean_ctor_get(v_x_482_, 0);
v_tail_484_ = lean_ctor_get(v_x_482_, 1);
v_isSharedCheck_494_ = !lean_is_exclusive(v_x_482_);
if (v_isSharedCheck_494_ == 0)
{
v___x_486_ = v_x_482_;
v_isShared_487_ = v_isSharedCheck_494_;
goto v_resetjp_485_;
}
else
{
lean_inc(v_tail_484_);
lean_inc(v_head_483_);
lean_dec(v_x_482_);
v___x_486_ = lean_box(0);
v_isShared_487_ = v_isSharedCheck_494_;
goto v_resetjp_485_;
}
v_resetjp_485_:
{
lean_object* v___x_489_; 
lean_inc(v_x_480_);
if (v_isShared_487_ == 0)
{
lean_ctor_set_tag(v___x_486_, 5);
lean_ctor_set(v___x_486_, 1, v_x_480_);
lean_ctor_set(v___x_486_, 0, v_x_481_);
v___x_489_ = v___x_486_;
goto v_reusejp_488_;
}
else
{
lean_object* v_reuseFailAlloc_493_; 
v_reuseFailAlloc_493_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_493_, 0, v_x_481_);
lean_ctor_set(v_reuseFailAlloc_493_, 1, v_x_480_);
v___x_489_ = v_reuseFailAlloc_493_;
goto v_reusejp_488_;
}
v_reusejp_488_:
{
lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; 
v___x_490_ = l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg(v_head_483_);
v___x_491_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_491_, 0, v___x_489_);
lean_ctor_set(v___x_491_, 1, v___x_490_);
v___x_492_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__2_spec__4_spec__6(v_x_480_, v___x_491_, v_tail_484_);
return v___x_492_;
}
}
}
else
{
lean_dec(v_x_480_);
return v_x_481_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__2(lean_object* v_x_495_, lean_object* v_x_496_){
_start:
{
if (!lean_is_scalar(v_x_495_))
{
lean_object* v_tail_498_; 
v_tail_498_ = lean_ctor_get(v_x_495_, 1);
if (!lean_is_scalar(v_tail_498_))
{
lean_object* v_head_501_; lean_object* v___x_502_; lean_object* v___x_503_; 
lean_inc_ref(v_tail_498_);
v_head_501_ = lean_ctor_get(v_x_495_, 0);
lean_inc(v_head_501_);
lean_dec_ref_known(v_x_495_, 2);
v___x_502_ = l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg(v_head_501_);
v___x_503_ = l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__2_spec__4(v_x_496_, v___x_502_, v_tail_498_);
return v___x_503_;
}
else
{
lean_object* v_head_499_; lean_object* v___x_500_; 
lean_dec(v_x_496_);
v_head_499_ = lean_ctor_get(v_x_495_, 0);
lean_inc(v_head_499_);
lean_dec_ref_known(v_x_495_, 2);
v___x_500_ = l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg(v_head_499_);
return v___x_500_;
}
}
else
{
lean_object* v___x_497_; 
lean_dec(v_x_496_);
v___x_497_ = lean_box(0);
return v___x_497_;
}
}
}
static lean_object* _init_l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__4(void){
_start:
{
lean_object* v___x_509_; lean_object* v___x_510_; 
v___x_509_ = ((lean_object*)(l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__2));
v___x_510_ = lean_string_length(v___x_509_);
return v___x_510_;
}
}
static lean_object* _init_l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__5(void){
_start:
{
lean_object* v___x_511_; lean_object* v___x_512_; 
v___x_511_ = lean_obj_once(&l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__4, &l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__4_once, _init_l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__4);
v___x_512_ = lean_nat_to_int(v___x_511_);
return v___x_512_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg(lean_object* v_a_517_){
_start:
{
if (!lean_is_scalar(v_a_517_))
{
lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; uint8_t v___x_527_; lean_object* v___x_528_; 
v___x_519_ = ((lean_object*)(l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg___closed__1));
v___x_520_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__2(v_a_517_, v___x_519_);
v___x_521_ = lean_obj_once(&l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__5, &l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__5_once, _init_l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__5);
v___x_522_ = ((lean_object*)(l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__6));
v___x_523_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_523_, 0, v___x_522_);
lean_ctor_set(v___x_523_, 1, v___x_520_);
v___x_524_ = ((lean_object*)(l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__7));
v___x_525_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_525_, 0, v___x_523_);
lean_ctor_set(v___x_525_, 1, v___x_524_);
v___x_526_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_526_, 0, v___x_521_);
lean_ctor_set(v___x_526_, 1, v___x_525_);
v___x_527_ = 0;
v___x_528_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_528_, 0, v___x_526_);
lean_ctor_set_uint8(v___x_528_, sizeof(void*)*1, v___x_527_);
return v___x_528_;
}
else
{
lean_object* v___x_518_; 
v___x_518_ = ((lean_object*)(l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg___closed__1));
return v___x_518_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_instReprLeanOptions_repr_spec__0(lean_object* v_init_529_, lean_object* v_x_530_){
_start:
{
if (!lean_is_scalar(v_x_530_))
{
lean_object* v_k_531_; lean_object* v_v_532_; lean_object* v_l_533_; lean_object* v_r_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; 
v_k_531_ = lean_ctor_get(v_x_530_, 1);
v_v_532_ = lean_ctor_get(v_x_530_, 2);
v_l_533_ = lean_ctor_get(v_x_530_, 3);
v_r_534_ = lean_ctor_get(v_x_530_, 4);
v___x_535_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_instReprLeanOptions_repr_spec__0(v_init_529_, v_r_534_);
lean_inc(v_v_532_);
lean_inc(v_k_531_);
v___x_536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_536_, 0, v_k_531_);
lean_ctor_set(v___x_536_, 1, v_v_532_);
v___x_537_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_537_, 0, v___x_536_);
lean_ctor_set(v___x_537_, 1, v___x_535_);
v_init_529_ = v___x_537_;
v_x_530_ = v_l_533_;
goto _start;
}
else
{
return v_init_529_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_instReprLeanOptions_repr_spec__0___boxed(lean_object* v_init_539_, lean_object* v_x_540_){
_start:
{
lean_object* v_res_541_; 
v_res_541_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_instReprLeanOptions_repr_spec__0(v_init_539_, v_x_540_);
lean_dec(v_x_540_);
return v_res_541_;
}
}
static lean_object* _init_l_Lean_instReprLeanOptions_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_551_; lean_object* v___x_552_; 
v___x_551_ = lean_unsigned_to_nat(10u);
v___x_552_ = lean_nat_to_int(v___x_551_);
return v___x_552_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprLeanOptions_repr___redArg(lean_object* v_x_556_){
_start:
{
lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; uint8_t v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; 
v___x_557_ = ((lean_object*)(l_Lean_instReprLeanOptions_repr___redArg___closed__3));
v___x_558_ = lean_obj_once(&l_Lean_instReprLeanOptions_repr___redArg___closed__4, &l_Lean_instReprLeanOptions_repr___redArg___closed__4_once, _init_l_Lean_instReprLeanOptions_repr___redArg___closed__4);
v___x_559_ = lean_unsigned_to_nat(0u);
v___x_560_ = ((lean_object*)(l_Lean_instReprLeanOptions_repr___redArg___closed__6));
v___x_561_ = lean_box(0);
v___x_562_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_instReprLeanOptions_repr_spec__0(v___x_561_, v_x_556_);
v___x_563_ = l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg(v___x_562_);
v___x_564_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_564_, 0, v___x_560_);
lean_ctor_set(v___x_564_, 1, v___x_563_);
v___x_565_ = l_Repr_addAppParen(v___x_564_, v___x_559_);
v___x_566_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_566_, 0, v___x_558_);
lean_ctor_set(v___x_566_, 1, v___x_565_);
v___x_567_ = 0;
v___x_568_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_568_, 0, v___x_566_);
lean_ctor_set_uint8(v___x_568_, sizeof(void*)*1, v___x_567_);
v___x_569_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_569_, 0, v___x_557_);
lean_ctor_set(v___x_569_, 1, v___x_568_);
v___x_570_ = lean_obj_once(&l_Lean_instReprLeanOption_repr___redArg___closed__15, &l_Lean_instReprLeanOption_repr___redArg___closed__15_once, _init_l_Lean_instReprLeanOption_repr___redArg___closed__15);
v___x_571_ = ((lean_object*)(l_Lean_instReprLeanOption_repr___redArg___closed__16));
v___x_572_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_572_, 0, v___x_571_);
lean_ctor_set(v___x_572_, 1, v___x_569_);
v___x_573_ = ((lean_object*)(l_Lean_instReprLeanOption_repr___redArg___closed__17));
v___x_574_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_574_, 0, v___x_572_);
lean_ctor_set(v___x_574_, 1, v___x_573_);
v___x_575_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_575_, 0, v___x_570_);
lean_ctor_set(v___x_575_, 1, v___x_574_);
v___x_576_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_576_, 0, v___x_575_);
lean_ctor_set_uint8(v___x_576_, sizeof(void*)*1, v___x_567_);
return v___x_576_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprLeanOptions_repr___redArg___boxed(lean_object* v_x_577_){
_start:
{
lean_object* v_res_578_; 
v_res_578_ = l_Lean_instReprLeanOptions_repr___redArg(v_x_577_);
lean_dec(v_x_577_);
return v_res_578_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprLeanOptions_repr(lean_object* v_x_579_, lean_object* v_prec_580_){
_start:
{
lean_object* v___x_581_; 
v___x_581_ = l_Lean_instReprLeanOptions_repr___redArg(v_x_579_);
return v___x_581_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprLeanOptions_repr___boxed(lean_object* v_x_582_, lean_object* v_prec_583_){
_start:
{
lean_object* v_res_584_; 
v_res_584_ = l_Lean_instReprLeanOptions_repr(v_x_582_, v_prec_583_);
lean_dec(v_prec_583_);
lean_dec(v_x_582_);
return v_res_584_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1(lean_object* v_a_585_, lean_object* v_n_586_){
_start:
{
lean_object* v___x_587_; 
v___x_587_ = l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___redArg(v_a_585_);
return v___x_587_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1___boxed(lean_object* v_a_588_, lean_object* v_n_589_){
_start:
{
lean_object* v_res_590_; 
v_res_590_ = l_List_repr___at___00Lean_instReprLeanOptions_repr_spec__1(v_a_588_, v_n_589_);
lean_dec(v_n_589_);
return v_res_590_;
}
}
LEAN_EXPORT lean_object* l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1(lean_object* v_x_591_, lean_object* v_x_592_){
_start:
{
lean_object* v___x_593_; 
v___x_593_ = l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___redArg(v_x_591_);
return v___x_593_;
}
}
LEAN_EXPORT lean_object* l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1___boxed(lean_object* v_x_594_, lean_object* v_x_595_){
_start:
{
lean_object* v_res_596_; 
v_res_596_ = l_Prod_repr___at___00List_repr___at___00Lean_instReprLeanOptions_repr_spec__1_spec__1(v_x_594_, v_x_595_);
lean_dec(v_x_595_);
return v_res_596_;
}
}
static lean_object* _init_l_Lean_instEmptyCollectionLeanOptions(void){
_start:
{
lean_object* v___x_599_; 
v___x_599_ = lean_box(1);
return v___x_599_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_LeanOptions_ofArray_spec__0(lean_object* v_as_600_, size_t v_i_601_, size_t v_stop_602_, lean_object* v_b_603_){
_start:
{
uint8_t v___x_604_; 
v___x_604_ = lean_usize_dec_eq(v_i_601_, v_stop_602_);
if (v___x_604_ == 0)
{
lean_object* v___x_605_; lean_object* v_name_606_; lean_object* v_value_607_; lean_object* v___x_608_; size_t v___x_609_; size_t v___x_610_; 
v___x_605_ = lean_array_uget_borrowed(v_as_600_, v_i_601_);
v_name_606_ = lean_ctor_get(v___x_605_, 0);
v_value_607_ = lean_ctor_get(v___x_605_, 1);
lean_inc_ref(v_value_607_);
lean_inc(v_name_606_);
v___x_608_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_name_606_, v_value_607_, v_b_603_);
v___x_609_ = ((size_t)1ULL);
v___x_610_ = lean_usize_add(v_i_601_, v___x_609_);
v_i_601_ = v___x_610_;
v_b_603_ = v___x_608_;
goto _start;
}
else
{
return v_b_603_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_LeanOptions_ofArray_spec__0___boxed(lean_object* v_as_612_, lean_object* v_i_613_, lean_object* v_stop_614_, lean_object* v_b_615_){
_start:
{
size_t v_i_boxed_616_; size_t v_stop_boxed_617_; lean_object* v_res_618_; 
v_i_boxed_616_ = lean_unbox_usize(v_i_613_);
lean_dec(v_i_613_);
v_stop_boxed_617_ = lean_unbox_usize(v_stop_614_);
lean_dec(v_stop_614_);
v_res_618_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_LeanOptions_ofArray_spec__0(v_as_612_, v_i_boxed_616_, v_stop_boxed_617_, v_b_615_);
lean_dec_ref(v_as_612_);
return v_res_618_;
}
}
LEAN_EXPORT lean_object* l_Lean_LeanOptions_ofArray(lean_object* v_opts_619_){
_start:
{
lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; uint8_t v___x_623_; 
v___x_620_ = lean_box(1);
v___x_621_ = lean_unsigned_to_nat(0u);
v___x_622_ = lean_array_get_size(v_opts_619_);
v___x_623_ = lean_nat_dec_lt(v___x_621_, v___x_622_);
if (v___x_623_ == 0)
{
return v___x_620_;
}
else
{
size_t v___x_624_; size_t v___x_625_; lean_object* v___x_626_; 
v___x_624_ = ((size_t)0ULL);
v___x_625_ = lean_usize_of_nat(v___x_622_);
v___x_626_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_LeanOptions_ofArray_spec__0(v_opts_619_, v___x_624_, v___x_625_, v___x_620_);
return v___x_626_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LeanOptions_ofArray___boxed(lean_object* v_opts_627_){
_start:
{
lean_object* v_res_628_; 
v_res_628_ = l_Lean_LeanOptions_ofArray(v_opts_627_);
lean_dec_ref(v_opts_627_);
return v_res_628_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_LeanOptions_append_spec__0___redArg(lean_object* v_b_u2082_629_, lean_object* v_k_630_, lean_object* v_t_631_){
_start:
{
if (!lean_is_scalar(v_t_631_))
{
lean_object* v_size_632_; lean_object* v_k_633_; lean_object* v_v_634_; lean_object* v_l_635_; lean_object* v_r_636_; lean_object* v___x_638_; uint8_t v_isShared_639_; uint8_t v_isSharedCheck_648_; 
v_size_632_ = lean_ctor_get(v_t_631_, 0);
v_k_633_ = lean_ctor_get(v_t_631_, 1);
v_v_634_ = lean_ctor_get(v_t_631_, 2);
v_l_635_ = lean_ctor_get(v_t_631_, 3);
v_r_636_ = lean_ctor_get(v_t_631_, 4);
v_isSharedCheck_648_ = !lean_is_exclusive(v_t_631_);
if (v_isSharedCheck_648_ == 0)
{
v___x_638_ = v_t_631_;
v_isShared_639_ = v_isSharedCheck_648_;
goto v_resetjp_637_;
}
else
{
lean_inc(v_r_636_);
lean_inc(v_l_635_);
lean_inc(v_v_634_);
lean_inc(v_k_633_);
lean_inc(v_size_632_);
lean_dec(v_t_631_);
v___x_638_ = lean_box(0);
v_isShared_639_ = v_isSharedCheck_648_;
goto v_resetjp_637_;
}
v_resetjp_637_:
{
uint8_t v___x_640_; 
v___x_640_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_630_, v_k_633_);
switch(v___x_640_)
{
case 0:
{
lean_object* v_impl_641_; lean_object* v___x_642_; 
lean_del_object(v___x_638_);
lean_dec(v_size_632_);
v_impl_641_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_LeanOptions_append_spec__0___redArg(v_b_u2082_629_, v_k_630_, v_l_635_);
v___x_642_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_633_, v_v_634_, v_impl_641_, v_r_636_);
return v___x_642_;
}
case 1:
{
lean_object* v___x_644_; 
lean_dec(v_v_634_);
lean_dec(v_k_633_);
if (v_isShared_639_ == 0)
{
lean_ctor_set(v___x_638_, 2, v_b_u2082_629_);
lean_ctor_set(v___x_638_, 1, v_k_630_);
v___x_644_ = v___x_638_;
goto v_reusejp_643_;
}
else
{
lean_object* v_reuseFailAlloc_645_; 
v_reuseFailAlloc_645_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_645_, 0, v_size_632_);
lean_ctor_set(v_reuseFailAlloc_645_, 1, v_k_630_);
lean_ctor_set(v_reuseFailAlloc_645_, 2, v_b_u2082_629_);
lean_ctor_set(v_reuseFailAlloc_645_, 3, v_l_635_);
lean_ctor_set(v_reuseFailAlloc_645_, 4, v_r_636_);
v___x_644_ = v_reuseFailAlloc_645_;
goto v_reusejp_643_;
}
v_reusejp_643_:
{
return v___x_644_;
}
}
case 2:
{
lean_object* v_impl_646_; lean_object* v___x_647_; 
lean_del_object(v___x_638_);
lean_dec(v_size_632_);
v_impl_646_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_LeanOptions_append_spec__0___redArg(v_b_u2082_629_, v_k_630_, v_r_636_);
v___x_647_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_633_, v_v_634_, v_l_635_, v_impl_646_);
return v___x_647_;
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_649_; lean_object* v___x_650_; 
v___x_649_ = lean_unsigned_to_nat(1u);
v___x_650_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_650_, 0, v___x_649_);
lean_ctor_set(v___x_650_, 1, v_k_630_);
lean_ctor_set(v___x_650_, 2, v_b_u2082_629_);
lean_ctor_set(v___x_650_, 3, v_t_631_);
lean_ctor_set(v___x_650_, 4, v_t_631_);
return v___x_650_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_LeanOptions_append_spec__1_spec__1(lean_object* v_init_651_, lean_object* v_x_652_){
_start:
{
if (!lean_is_scalar(v_x_652_))
{
lean_object* v_k_653_; lean_object* v_v_654_; lean_object* v_l_655_; lean_object* v_r_656_; lean_object* v___x_657_; lean_object* v___x_658_; 
v_k_653_ = lean_ctor_get(v_x_652_, 1);
lean_inc(v_k_653_);
v_v_654_ = lean_ctor_get(v_x_652_, 2);
lean_inc(v_v_654_);
v_l_655_ = lean_ctor_get(v_x_652_, 3);
lean_inc(v_l_655_);
v_r_656_ = lean_ctor_get(v_x_652_, 4);
lean_inc(v_r_656_);
lean_dec_ref_known(v_x_652_, 5);
v___x_657_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_LeanOptions_append_spec__1_spec__1(v_init_651_, v_l_655_);
v___x_658_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_LeanOptions_append_spec__0___redArg(v_v_654_, v_k_653_, v___x_657_);
v_init_651_ = v___x_658_;
v_x_652_ = v_r_656_;
goto _start;
}
else
{
return v_init_651_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LeanOptions_append(lean_object* v_self_660_, lean_object* v_new_661_){
_start:
{
lean_object* v___x_662_; 
v___x_662_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_LeanOptions_append_spec__1_spec__1(v_self_660_, v_new_661_);
return v___x_662_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_LeanOptions_append_spec__0(lean_object* v_b_u2082_663_, lean_object* v_k_664_, lean_object* v_t_665_, lean_object* v_hl_666_){
_start:
{
lean_object* v___x_667_; 
v___x_667_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_LeanOptions_append_spec__0___redArg(v_b_u2082_663_, v_k_664_, v_t_665_);
return v___x_667_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_LeanOptions_append_spec__1(lean_object* v_init_668_, lean_object* v_t_669_){
_start:
{
lean_object* v___x_670_; 
v___x_670_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_LeanOptions_append_spec__1_spec__1(v_init_668_, v_t_669_);
return v___x_670_;
}
}
LEAN_EXPORT lean_object* l_Lean_LeanOptions_appendArray(lean_object* v_self_673_, lean_object* v_new_674_){
_start:
{
lean_object* v___x_675_; lean_object* v___x_676_; uint8_t v___x_677_; 
v___x_675_ = lean_unsigned_to_nat(0u);
v___x_676_ = lean_array_get_size(v_new_674_);
v___x_677_ = lean_nat_dec_lt(v___x_675_, v___x_676_);
if (v___x_677_ == 0)
{
return v_self_673_;
}
else
{
size_t v___x_678_; size_t v___x_679_; lean_object* v___x_680_; 
v___x_678_ = ((size_t)0ULL);
v___x_679_ = lean_usize_of_nat(v___x_676_);
v___x_680_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_LeanOptions_ofArray_spec__0(v_new_674_, v___x_678_, v___x_679_, v_self_673_);
return v___x_680_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LeanOptions_appendArray___boxed(lean_object* v_self_681_, lean_object* v_new_682_){
_start:
{
lean_object* v_res_683_; 
v_res_683_ = l_Lean_LeanOptions_appendArray(v_self_681_, v_new_682_);
lean_dec_ref(v_new_682_);
return v_res_683_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_LeanOptions_toOptions_spec__0(lean_object* v_o_689_, lean_object* v_k_690_, lean_object* v_v_691_){
_start:
{
lean_object* v_map_692_; uint8_t v_hasTrace_693_; lean_object* v___x_695_; uint8_t v_isShared_696_; uint8_t v_isSharedCheck_706_; 
v_map_692_ = lean_ctor_get(v_o_689_, 0);
v_hasTrace_693_ = lean_ctor_get_uint8(v_o_689_, sizeof(void*)*1);
v_isSharedCheck_706_ = !lean_is_exclusive(v_o_689_);
if (v_isSharedCheck_706_ == 0)
{
v___x_695_ = v_o_689_;
v_isShared_696_ = v_isSharedCheck_706_;
goto v_resetjp_694_;
}
else
{
lean_inc(v_map_692_);
lean_dec(v_o_689_);
v___x_695_ = lean_box(0);
v_isShared_696_ = v_isSharedCheck_706_;
goto v_resetjp_694_;
}
v_resetjp_694_:
{
lean_object* v___x_697_; 
lean_inc(v_k_690_);
v___x_697_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_690_, v_v_691_, v_map_692_);
if (v_hasTrace_693_ == 0)
{
lean_object* v___x_698_; uint8_t v___x_699_; lean_object* v___x_701_; 
v___x_698_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_LeanOptions_toOptions_spec__0___closed__1));
v___x_699_ = l_Lean_Name_isPrefixOf(v___x_698_, v_k_690_);
lean_dec(v_k_690_);
if (v_isShared_696_ == 0)
{
lean_ctor_set(v___x_695_, 0, v___x_697_);
v___x_701_ = v___x_695_;
goto v_reusejp_700_;
}
else
{
lean_object* v_reuseFailAlloc_702_; 
v_reuseFailAlloc_702_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_702_, 0, v___x_697_);
v___x_701_ = v_reuseFailAlloc_702_;
goto v_reusejp_700_;
}
v_reusejp_700_:
{
lean_ctor_set_uint8(v___x_701_, sizeof(void*)*1, v___x_699_);
return v___x_701_;
}
}
else
{
lean_object* v___x_704_; 
lean_dec(v_k_690_);
if (v_isShared_696_ == 0)
{
lean_ctor_set(v___x_695_, 0, v___x_697_);
v___x_704_ = v___x_695_;
goto v_reusejp_703_;
}
else
{
lean_object* v_reuseFailAlloc_705_; 
v_reuseFailAlloc_705_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_705_, 0, v___x_697_);
lean_ctor_set_uint8(v_reuseFailAlloc_705_, sizeof(void*)*1, v_hasTrace_693_);
v___x_704_ = v_reuseFailAlloc_705_;
goto v_reusejp_703_;
}
v_reusejp_703_:
{
return v___x_704_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_LeanOptions_toOptions_spec__1(lean_object* v_init_707_, lean_object* v_x_708_){
_start:
{
if (!lean_is_scalar(v_x_708_))
{
lean_object* v_k_709_; lean_object* v_v_710_; lean_object* v_l_711_; lean_object* v_r_712_; lean_object* v___x_713_; lean_object* v_a_714_; lean_object* v___x_715_; lean_object* v___x_716_; 
v_k_709_ = lean_ctor_get(v_x_708_, 1);
lean_inc(v_k_709_);
v_v_710_ = lean_ctor_get(v_x_708_, 2);
lean_inc(v_v_710_);
v_l_711_ = lean_ctor_get(v_x_708_, 3);
lean_inc(v_l_711_);
v_r_712_ = lean_ctor_get(v_x_708_, 4);
lean_inc(v_r_712_);
lean_dec_ref_known(v_x_708_, 5);
v___x_713_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_LeanOptions_toOptions_spec__1(v_init_707_, v_l_711_);
v_a_714_ = lean_ctor_get(v___x_713_, 0);
lean_inc(v_a_714_);
lean_dec_ref(v___x_713_);
v___x_715_ = l_Lean_LeanOptionValue_toDataValue(v_v_710_);
v___x_716_ = l_Lean_Options_set___at___00Lean_LeanOptions_toOptions_spec__0(v_a_714_, v_k_709_, v___x_715_);
v_init_707_ = v___x_716_;
v_x_708_ = v_r_712_;
goto _start;
}
else
{
lean_object* v___x_718_; 
v___x_718_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_718_, 0, v_init_707_);
return v___x_718_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LeanOptions_toOptions(lean_object* v_leanOptions_719_){
_start:
{
lean_object* v_options_720_; lean_object* v___x_721_; lean_object* v_a_722_; 
v_options_720_ = l_Lean_Options_empty;
v___x_721_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_LeanOptions_toOptions_spec__1(v_options_720_, v_leanOptions_719_);
v_a_722_ = lean_ctor_get(v___x_721_, 0);
lean_inc(v_a_722_);
lean_dec_ref(v___x_721_);
return v_a_722_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_LeanOptions_fromOptions_x3f_spec__0___redArg(lean_object* v_k_723_, lean_object* v_v_724_, lean_object* v_t_725_){
_start:
{
if (!lean_is_scalar(v_t_725_))
{
lean_object* v_size_726_; lean_object* v_k_727_; lean_object* v_v_728_; lean_object* v_l_729_; lean_object* v_r_730_; lean_object* v___x_732_; uint8_t v_isShared_733_; uint8_t v_isSharedCheck_992_; 
v_size_726_ = lean_ctor_get(v_t_725_, 0);
v_k_727_ = lean_ctor_get(v_t_725_, 1);
v_v_728_ = lean_ctor_get(v_t_725_, 2);
v_l_729_ = lean_ctor_get(v_t_725_, 3);
v_r_730_ = lean_ctor_get(v_t_725_, 4);
v_isSharedCheck_992_ = !lean_is_exclusive(v_t_725_);
if (v_isSharedCheck_992_ == 0)
{
v___x_732_ = v_t_725_;
v_isShared_733_ = v_isSharedCheck_992_;
goto v_resetjp_731_;
}
else
{
lean_inc(v_r_730_);
lean_inc(v_l_729_);
lean_inc(v_v_728_);
lean_inc(v_k_727_);
lean_inc(v_size_726_);
lean_dec(v_t_725_);
v___x_732_ = lean_box(0);
v_isShared_733_ = v_isSharedCheck_992_;
goto v_resetjp_731_;
}
v_resetjp_731_:
{
uint8_t v___x_734_; 
v___x_734_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_723_, v_k_727_);
switch(v___x_734_)
{
case 0:
{
lean_object* v_impl_735_; lean_object* v___x_736_; 
lean_dec(v_size_726_);
v_impl_735_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_LeanOptions_fromOptions_x3f_spec__0___redArg(v_k_723_, v_v_724_, v_l_729_);
v___x_736_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_730_))
{
lean_object* v_size_737_; lean_object* v_size_738_; lean_object* v_k_739_; lean_object* v_v_740_; lean_object* v_l_741_; lean_object* v_r_742_; lean_object* v___x_743_; lean_object* v___x_744_; uint8_t v___x_745_; 
v_size_737_ = lean_ctor_get(v_r_730_, 0);
v_size_738_ = lean_ctor_get(v_impl_735_, 0);
v_k_739_ = lean_ctor_get(v_impl_735_, 1);
v_v_740_ = lean_ctor_get(v_impl_735_, 2);
v_l_741_ = lean_ctor_get(v_impl_735_, 3);
v_r_742_ = lean_ctor_get(v_impl_735_, 4);
lean_inc(v_r_742_);
v___x_743_ = lean_unsigned_to_nat(3u);
v___x_744_ = lean_nat_mul(v___x_743_, v_size_737_);
v___x_745_ = lean_nat_dec_lt(v___x_744_, v_size_738_);
lean_dec(v___x_744_);
if (v___x_745_ == 0)
{
lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_749_; 
lean_dec(v_r_742_);
v___x_746_ = lean_nat_add(v___x_736_, v_size_738_);
v___x_747_ = lean_nat_add(v___x_746_, v_size_737_);
lean_dec(v___x_746_);
if (v_isShared_733_ == 0)
{
lean_ctor_set(v___x_732_, 3, v_impl_735_);
lean_ctor_set(v___x_732_, 0, v___x_747_);
v___x_749_ = v___x_732_;
goto v_reusejp_748_;
}
else
{
lean_object* v_reuseFailAlloc_750_; 
v_reuseFailAlloc_750_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_750_, 0, v___x_747_);
lean_ctor_set(v_reuseFailAlloc_750_, 1, v_k_727_);
lean_ctor_set(v_reuseFailAlloc_750_, 2, v_v_728_);
lean_ctor_set(v_reuseFailAlloc_750_, 3, v_impl_735_);
lean_ctor_set(v_reuseFailAlloc_750_, 4, v_r_730_);
v___x_749_ = v_reuseFailAlloc_750_;
goto v_reusejp_748_;
}
v_reusejp_748_:
{
return v___x_749_;
}
}
else
{
lean_object* v___x_752_; uint8_t v_isShared_753_; uint8_t v_isSharedCheck_807_; 
lean_inc(v_l_741_);
lean_inc(v_v_740_);
lean_inc(v_k_739_);
lean_inc(v_size_738_);
v_isSharedCheck_807_ = !lean_is_exclusive(v_impl_735_);
if (v_isSharedCheck_807_ == 0)
{
lean_object* v_unused_808_; lean_object* v_unused_809_; lean_object* v_unused_810_; lean_object* v_unused_811_; lean_object* v_unused_812_; 
v_unused_808_ = lean_ctor_get(v_impl_735_, 4);
lean_dec(v_unused_808_);
v_unused_809_ = lean_ctor_get(v_impl_735_, 3);
lean_dec(v_unused_809_);
v_unused_810_ = lean_ctor_get(v_impl_735_, 2);
lean_dec(v_unused_810_);
v_unused_811_ = lean_ctor_get(v_impl_735_, 1);
lean_dec(v_unused_811_);
v_unused_812_ = lean_ctor_get(v_impl_735_, 0);
lean_dec(v_unused_812_);
v___x_752_ = v_impl_735_;
v_isShared_753_ = v_isSharedCheck_807_;
goto v_resetjp_751_;
}
else
{
lean_dec(v_impl_735_);
v___x_752_ = lean_box(0);
v_isShared_753_ = v_isSharedCheck_807_;
goto v_resetjp_751_;
}
v_resetjp_751_:
{
lean_object* v_size_754_; lean_object* v_size_755_; lean_object* v_k_756_; lean_object* v_v_757_; lean_object* v_l_758_; lean_object* v_r_759_; lean_object* v___x_760_; lean_object* v___x_761_; uint8_t v___x_762_; 
v_size_754_ = lean_ctor_get(v_l_741_, 0);
v_size_755_ = lean_ctor_get(v_r_742_, 0);
v_k_756_ = lean_ctor_get(v_r_742_, 1);
v_v_757_ = lean_ctor_get(v_r_742_, 2);
v_l_758_ = lean_ctor_get(v_r_742_, 3);
v_r_759_ = lean_ctor_get(v_r_742_, 4);
v___x_760_ = lean_unsigned_to_nat(2u);
v___x_761_ = lean_nat_mul(v___x_760_, v_size_754_);
v___x_762_ = lean_nat_dec_lt(v_size_755_, v___x_761_);
lean_dec(v___x_761_);
if (v___x_762_ == 0)
{
lean_object* v___x_764_; uint8_t v_isShared_765_; uint8_t v_isSharedCheck_791_; 
lean_inc(v_r_759_);
lean_inc(v_l_758_);
lean_inc(v_v_757_);
lean_inc(v_k_756_);
v_isSharedCheck_791_ = !lean_is_exclusive(v_r_742_);
if (v_isSharedCheck_791_ == 0)
{
lean_object* v_unused_792_; lean_object* v_unused_793_; lean_object* v_unused_794_; lean_object* v_unused_795_; lean_object* v_unused_796_; 
v_unused_792_ = lean_ctor_get(v_r_742_, 4);
lean_dec(v_unused_792_);
v_unused_793_ = lean_ctor_get(v_r_742_, 3);
lean_dec(v_unused_793_);
v_unused_794_ = lean_ctor_get(v_r_742_, 2);
lean_dec(v_unused_794_);
v_unused_795_ = lean_ctor_get(v_r_742_, 1);
lean_dec(v_unused_795_);
v_unused_796_ = lean_ctor_get(v_r_742_, 0);
lean_dec(v_unused_796_);
v___x_764_ = v_r_742_;
v_isShared_765_ = v_isSharedCheck_791_;
goto v_resetjp_763_;
}
else
{
lean_dec(v_r_742_);
v___x_764_ = lean_box(0);
v_isShared_765_ = v_isSharedCheck_791_;
goto v_resetjp_763_;
}
v_resetjp_763_:
{
lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___y_769_; lean_object* v___y_770_; lean_object* v___y_771_; lean_object* v___x_779_; lean_object* v___y_781_; 
v___x_766_ = lean_nat_add(v___x_736_, v_size_738_);
lean_dec(v_size_738_);
v___x_767_ = lean_nat_add(v___x_766_, v_size_737_);
lean_dec(v___x_766_);
v___x_779_ = lean_nat_add(v___x_736_, v_size_754_);
if (!lean_is_scalar(v_l_758_))
{
lean_object* v_size_789_; 
v_size_789_ = lean_ctor_get(v_l_758_, 0);
lean_inc(v_size_789_);
v___y_781_ = v_size_789_;
goto v___jp_780_;
}
else
{
lean_object* v___x_790_; 
v___x_790_ = lean_unsigned_to_nat(0u);
v___y_781_ = v___x_790_;
goto v___jp_780_;
}
v___jp_768_:
{
lean_object* v___x_772_; lean_object* v___x_774_; 
v___x_772_ = lean_nat_add(v___y_769_, v___y_771_);
lean_dec(v___y_771_);
lean_dec(v___y_769_);
if (v_isShared_765_ == 0)
{
lean_ctor_set(v___x_764_, 4, v_r_730_);
lean_ctor_set(v___x_764_, 3, v_r_759_);
lean_ctor_set(v___x_764_, 2, v_v_728_);
lean_ctor_set(v___x_764_, 1, v_k_727_);
lean_ctor_set(v___x_764_, 0, v___x_772_);
v___x_774_ = v___x_764_;
goto v_reusejp_773_;
}
else
{
lean_object* v_reuseFailAlloc_778_; 
v_reuseFailAlloc_778_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_778_, 0, v___x_772_);
lean_ctor_set(v_reuseFailAlloc_778_, 1, v_k_727_);
lean_ctor_set(v_reuseFailAlloc_778_, 2, v_v_728_);
lean_ctor_set(v_reuseFailAlloc_778_, 3, v_r_759_);
lean_ctor_set(v_reuseFailAlloc_778_, 4, v_r_730_);
v___x_774_ = v_reuseFailAlloc_778_;
goto v_reusejp_773_;
}
v_reusejp_773_:
{
lean_object* v___x_776_; 
if (v_isShared_753_ == 0)
{
lean_ctor_set(v___x_752_, 4, v___x_774_);
lean_ctor_set(v___x_752_, 3, v___y_770_);
lean_ctor_set(v___x_752_, 2, v_v_757_);
lean_ctor_set(v___x_752_, 1, v_k_756_);
lean_ctor_set(v___x_752_, 0, v___x_767_);
v___x_776_ = v___x_752_;
goto v_reusejp_775_;
}
else
{
lean_object* v_reuseFailAlloc_777_; 
v_reuseFailAlloc_777_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_777_, 0, v___x_767_);
lean_ctor_set(v_reuseFailAlloc_777_, 1, v_k_756_);
lean_ctor_set(v_reuseFailAlloc_777_, 2, v_v_757_);
lean_ctor_set(v_reuseFailAlloc_777_, 3, v___y_770_);
lean_ctor_set(v_reuseFailAlloc_777_, 4, v___x_774_);
v___x_776_ = v_reuseFailAlloc_777_;
goto v_reusejp_775_;
}
v_reusejp_775_:
{
return v___x_776_;
}
}
}
v___jp_780_:
{
lean_object* v___x_782_; lean_object* v___x_784_; 
v___x_782_ = lean_nat_add(v___x_779_, v___y_781_);
lean_dec(v___y_781_);
lean_dec(v___x_779_);
if (v_isShared_733_ == 0)
{
lean_ctor_set(v___x_732_, 4, v_l_758_);
lean_ctor_set(v___x_732_, 3, v_l_741_);
lean_ctor_set(v___x_732_, 2, v_v_740_);
lean_ctor_set(v___x_732_, 1, v_k_739_);
lean_ctor_set(v___x_732_, 0, v___x_782_);
v___x_784_ = v___x_732_;
goto v_reusejp_783_;
}
else
{
lean_object* v_reuseFailAlloc_788_; 
v_reuseFailAlloc_788_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_788_, 0, v___x_782_);
lean_ctor_set(v_reuseFailAlloc_788_, 1, v_k_739_);
lean_ctor_set(v_reuseFailAlloc_788_, 2, v_v_740_);
lean_ctor_set(v_reuseFailAlloc_788_, 3, v_l_741_);
lean_ctor_set(v_reuseFailAlloc_788_, 4, v_l_758_);
v___x_784_ = v_reuseFailAlloc_788_;
goto v_reusejp_783_;
}
v_reusejp_783_:
{
lean_object* v___x_785_; 
v___x_785_ = lean_nat_add(v___x_736_, v_size_737_);
if (!lean_is_scalar(v_r_759_))
{
lean_object* v_size_786_; 
v_size_786_ = lean_ctor_get(v_r_759_, 0);
lean_inc(v_size_786_);
v___y_769_ = v___x_785_;
v___y_770_ = v___x_784_;
v___y_771_ = v_size_786_;
goto v___jp_768_;
}
else
{
lean_object* v___x_787_; 
v___x_787_ = lean_unsigned_to_nat(0u);
v___y_769_ = v___x_785_;
v___y_770_ = v___x_784_;
v___y_771_ = v___x_787_;
goto v___jp_768_;
}
}
}
}
}
else
{
lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_802_; 
v___x_797_ = lean_nat_add(v___x_736_, v_size_738_);
lean_dec(v_size_738_);
v___x_798_ = lean_nat_add(v___x_797_, v_size_737_);
lean_dec(v___x_797_);
v___x_799_ = lean_nat_add(v___x_736_, v_size_737_);
v___x_800_ = lean_nat_add(v___x_799_, v_size_755_);
lean_dec(v___x_799_);
if (v_isShared_753_ == 0)
{
lean_ctor_set(v___x_752_, 4, v_r_730_);
lean_ctor_set(v___x_752_, 3, v_r_742_);
lean_ctor_set(v___x_752_, 2, v_v_728_);
lean_ctor_set(v___x_752_, 1, v_k_727_);
lean_ctor_set(v___x_752_, 0, v___x_800_);
v___x_802_ = v___x_752_;
goto v_reusejp_801_;
}
else
{
lean_object* v_reuseFailAlloc_806_; 
v_reuseFailAlloc_806_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_806_, 0, v___x_800_);
lean_ctor_set(v_reuseFailAlloc_806_, 1, v_k_727_);
lean_ctor_set(v_reuseFailAlloc_806_, 2, v_v_728_);
lean_ctor_set(v_reuseFailAlloc_806_, 3, v_r_742_);
lean_ctor_set(v_reuseFailAlloc_806_, 4, v_r_730_);
v___x_802_ = v_reuseFailAlloc_806_;
goto v_reusejp_801_;
}
v_reusejp_801_:
{
lean_object* v___x_804_; 
if (v_isShared_733_ == 0)
{
lean_ctor_set(v___x_732_, 4, v___x_802_);
lean_ctor_set(v___x_732_, 3, v_l_741_);
lean_ctor_set(v___x_732_, 2, v_v_740_);
lean_ctor_set(v___x_732_, 1, v_k_739_);
lean_ctor_set(v___x_732_, 0, v___x_798_);
v___x_804_ = v___x_732_;
goto v_reusejp_803_;
}
else
{
lean_object* v_reuseFailAlloc_805_; 
v_reuseFailAlloc_805_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_805_, 0, v___x_798_);
lean_ctor_set(v_reuseFailAlloc_805_, 1, v_k_739_);
lean_ctor_set(v_reuseFailAlloc_805_, 2, v_v_740_);
lean_ctor_set(v_reuseFailAlloc_805_, 3, v_l_741_);
lean_ctor_set(v_reuseFailAlloc_805_, 4, v___x_802_);
v___x_804_ = v_reuseFailAlloc_805_;
goto v_reusejp_803_;
}
v_reusejp_803_:
{
return v___x_804_;
}
}
}
}
}
}
else
{
lean_object* v_l_813_; 
v_l_813_ = lean_ctor_get(v_impl_735_, 3);
if (!lean_is_scalar(v_l_813_))
{
lean_object* v_r_814_; lean_object* v_k_815_; lean_object* v_v_816_; lean_object* v___x_818_; uint8_t v_isShared_819_; uint8_t v_isSharedCheck_827_; 
lean_inc_ref(v_l_813_);
v_r_814_ = lean_ctor_get(v_impl_735_, 4);
v_k_815_ = lean_ctor_get(v_impl_735_, 1);
v_v_816_ = lean_ctor_get(v_impl_735_, 2);
v_isSharedCheck_827_ = !lean_is_exclusive(v_impl_735_);
if (v_isSharedCheck_827_ == 0)
{
lean_object* v_unused_828_; lean_object* v_unused_829_; 
v_unused_828_ = lean_ctor_get(v_impl_735_, 3);
lean_dec(v_unused_828_);
v_unused_829_ = lean_ctor_get(v_impl_735_, 0);
lean_dec(v_unused_829_);
v___x_818_ = v_impl_735_;
v_isShared_819_ = v_isSharedCheck_827_;
goto v_resetjp_817_;
}
else
{
lean_inc(v_r_814_);
lean_inc(v_v_816_);
lean_inc(v_k_815_);
lean_dec(v_impl_735_);
v___x_818_ = lean_box(0);
v_isShared_819_ = v_isSharedCheck_827_;
goto v_resetjp_817_;
}
v_resetjp_817_:
{
lean_object* v___x_820_; lean_object* v___x_822_; 
v___x_820_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_814_);
if (v_isShared_819_ == 0)
{
lean_ctor_set(v___x_818_, 3, v_r_814_);
lean_ctor_set(v___x_818_, 2, v_v_728_);
lean_ctor_set(v___x_818_, 1, v_k_727_);
lean_ctor_set(v___x_818_, 0, v___x_736_);
v___x_822_ = v___x_818_;
goto v_reusejp_821_;
}
else
{
lean_object* v_reuseFailAlloc_826_; 
v_reuseFailAlloc_826_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_826_, 0, v___x_736_);
lean_ctor_set(v_reuseFailAlloc_826_, 1, v_k_727_);
lean_ctor_set(v_reuseFailAlloc_826_, 2, v_v_728_);
lean_ctor_set(v_reuseFailAlloc_826_, 3, v_r_814_);
lean_ctor_set(v_reuseFailAlloc_826_, 4, v_r_814_);
v___x_822_ = v_reuseFailAlloc_826_;
goto v_reusejp_821_;
}
v_reusejp_821_:
{
lean_object* v___x_824_; 
if (v_isShared_733_ == 0)
{
lean_ctor_set(v___x_732_, 4, v___x_822_);
lean_ctor_set(v___x_732_, 3, v_l_813_);
lean_ctor_set(v___x_732_, 2, v_v_816_);
lean_ctor_set(v___x_732_, 1, v_k_815_);
lean_ctor_set(v___x_732_, 0, v___x_820_);
v___x_824_ = v___x_732_;
goto v_reusejp_823_;
}
else
{
lean_object* v_reuseFailAlloc_825_; 
v_reuseFailAlloc_825_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_825_, 0, v___x_820_);
lean_ctor_set(v_reuseFailAlloc_825_, 1, v_k_815_);
lean_ctor_set(v_reuseFailAlloc_825_, 2, v_v_816_);
lean_ctor_set(v_reuseFailAlloc_825_, 3, v_l_813_);
lean_ctor_set(v_reuseFailAlloc_825_, 4, v___x_822_);
v___x_824_ = v_reuseFailAlloc_825_;
goto v_reusejp_823_;
}
v_reusejp_823_:
{
return v___x_824_;
}
}
}
}
else
{
lean_object* v_r_830_; 
v_r_830_ = lean_ctor_get(v_impl_735_, 4);
lean_inc(v_r_830_);
if (!lean_is_scalar(v_r_830_))
{
lean_object* v_k_831_; lean_object* v_v_832_; lean_object* v___x_834_; uint8_t v_isShared_835_; uint8_t v_isSharedCheck_855_; 
lean_inc(v_l_813_);
v_k_831_ = lean_ctor_get(v_impl_735_, 1);
v_v_832_ = lean_ctor_get(v_impl_735_, 2);
v_isSharedCheck_855_ = !lean_is_exclusive(v_impl_735_);
if (v_isSharedCheck_855_ == 0)
{
lean_object* v_unused_856_; lean_object* v_unused_857_; lean_object* v_unused_858_; 
v_unused_856_ = lean_ctor_get(v_impl_735_, 4);
lean_dec(v_unused_856_);
v_unused_857_ = lean_ctor_get(v_impl_735_, 3);
lean_dec(v_unused_857_);
v_unused_858_ = lean_ctor_get(v_impl_735_, 0);
lean_dec(v_unused_858_);
v___x_834_ = v_impl_735_;
v_isShared_835_ = v_isSharedCheck_855_;
goto v_resetjp_833_;
}
else
{
lean_inc(v_v_832_);
lean_inc(v_k_831_);
lean_dec(v_impl_735_);
v___x_834_ = lean_box(0);
v_isShared_835_ = v_isSharedCheck_855_;
goto v_resetjp_833_;
}
v_resetjp_833_:
{
lean_object* v_k_836_; lean_object* v_v_837_; lean_object* v___x_839_; uint8_t v_isShared_840_; uint8_t v_isSharedCheck_851_; 
v_k_836_ = lean_ctor_get(v_r_830_, 1);
v_v_837_ = lean_ctor_get(v_r_830_, 2);
v_isSharedCheck_851_ = !lean_is_exclusive(v_r_830_);
if (v_isSharedCheck_851_ == 0)
{
lean_object* v_unused_852_; lean_object* v_unused_853_; lean_object* v_unused_854_; 
v_unused_852_ = lean_ctor_get(v_r_830_, 4);
lean_dec(v_unused_852_);
v_unused_853_ = lean_ctor_get(v_r_830_, 3);
lean_dec(v_unused_853_);
v_unused_854_ = lean_ctor_get(v_r_830_, 0);
lean_dec(v_unused_854_);
v___x_839_ = v_r_830_;
v_isShared_840_ = v_isSharedCheck_851_;
goto v_resetjp_838_;
}
else
{
lean_inc(v_v_837_);
lean_inc(v_k_836_);
lean_dec(v_r_830_);
v___x_839_ = lean_box(0);
v_isShared_840_ = v_isSharedCheck_851_;
goto v_resetjp_838_;
}
v_resetjp_838_:
{
lean_object* v___x_841_; lean_object* v___x_843_; 
v___x_841_ = lean_unsigned_to_nat(3u);
if (v_isShared_840_ == 0)
{
lean_ctor_set(v___x_839_, 4, v_l_813_);
lean_ctor_set(v___x_839_, 3, v_l_813_);
lean_ctor_set(v___x_839_, 2, v_v_832_);
lean_ctor_set(v___x_839_, 1, v_k_831_);
lean_ctor_set(v___x_839_, 0, v___x_736_);
v___x_843_ = v___x_839_;
goto v_reusejp_842_;
}
else
{
lean_object* v_reuseFailAlloc_850_; 
v_reuseFailAlloc_850_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_850_, 0, v___x_736_);
lean_ctor_set(v_reuseFailAlloc_850_, 1, v_k_831_);
lean_ctor_set(v_reuseFailAlloc_850_, 2, v_v_832_);
lean_ctor_set(v_reuseFailAlloc_850_, 3, v_l_813_);
lean_ctor_set(v_reuseFailAlloc_850_, 4, v_l_813_);
v___x_843_ = v_reuseFailAlloc_850_;
goto v_reusejp_842_;
}
v_reusejp_842_:
{
lean_object* v___x_845_; 
if (v_isShared_835_ == 0)
{
lean_ctor_set(v___x_834_, 4, v_l_813_);
lean_ctor_set(v___x_834_, 2, v_v_728_);
lean_ctor_set(v___x_834_, 1, v_k_727_);
lean_ctor_set(v___x_834_, 0, v___x_736_);
v___x_845_ = v___x_834_;
goto v_reusejp_844_;
}
else
{
lean_object* v_reuseFailAlloc_849_; 
v_reuseFailAlloc_849_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_849_, 0, v___x_736_);
lean_ctor_set(v_reuseFailAlloc_849_, 1, v_k_727_);
lean_ctor_set(v_reuseFailAlloc_849_, 2, v_v_728_);
lean_ctor_set(v_reuseFailAlloc_849_, 3, v_l_813_);
lean_ctor_set(v_reuseFailAlloc_849_, 4, v_l_813_);
v___x_845_ = v_reuseFailAlloc_849_;
goto v_reusejp_844_;
}
v_reusejp_844_:
{
lean_object* v___x_847_; 
if (v_isShared_733_ == 0)
{
lean_ctor_set(v___x_732_, 4, v___x_845_);
lean_ctor_set(v___x_732_, 3, v___x_843_);
lean_ctor_set(v___x_732_, 2, v_v_837_);
lean_ctor_set(v___x_732_, 1, v_k_836_);
lean_ctor_set(v___x_732_, 0, v___x_841_);
v___x_847_ = v___x_732_;
goto v_reusejp_846_;
}
else
{
lean_object* v_reuseFailAlloc_848_; 
v_reuseFailAlloc_848_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_848_, 0, v___x_841_);
lean_ctor_set(v_reuseFailAlloc_848_, 1, v_k_836_);
lean_ctor_set(v_reuseFailAlloc_848_, 2, v_v_837_);
lean_ctor_set(v_reuseFailAlloc_848_, 3, v___x_843_);
lean_ctor_set(v_reuseFailAlloc_848_, 4, v___x_845_);
v___x_847_ = v_reuseFailAlloc_848_;
goto v_reusejp_846_;
}
v_reusejp_846_:
{
return v___x_847_;
}
}
}
}
}
}
else
{
lean_object* v___x_859_; lean_object* v___x_861_; 
v___x_859_ = lean_unsigned_to_nat(2u);
if (v_isShared_733_ == 0)
{
lean_ctor_set(v___x_732_, 4, v_r_830_);
lean_ctor_set(v___x_732_, 3, v_impl_735_);
lean_ctor_set(v___x_732_, 0, v___x_859_);
v___x_861_ = v___x_732_;
goto v_reusejp_860_;
}
else
{
lean_object* v_reuseFailAlloc_862_; 
v_reuseFailAlloc_862_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_862_, 0, v___x_859_);
lean_ctor_set(v_reuseFailAlloc_862_, 1, v_k_727_);
lean_ctor_set(v_reuseFailAlloc_862_, 2, v_v_728_);
lean_ctor_set(v_reuseFailAlloc_862_, 3, v_impl_735_);
lean_ctor_set(v_reuseFailAlloc_862_, 4, v_r_830_);
v___x_861_ = v_reuseFailAlloc_862_;
goto v_reusejp_860_;
}
v_reusejp_860_:
{
return v___x_861_;
}
}
}
}
}
case 1:
{
lean_object* v___x_864_; 
lean_dec(v_v_728_);
lean_dec(v_k_727_);
if (v_isShared_733_ == 0)
{
lean_ctor_set(v___x_732_, 2, v_v_724_);
lean_ctor_set(v___x_732_, 1, v_k_723_);
v___x_864_ = v___x_732_;
goto v_reusejp_863_;
}
else
{
lean_object* v_reuseFailAlloc_865_; 
v_reuseFailAlloc_865_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_865_, 0, v_size_726_);
lean_ctor_set(v_reuseFailAlloc_865_, 1, v_k_723_);
lean_ctor_set(v_reuseFailAlloc_865_, 2, v_v_724_);
lean_ctor_set(v_reuseFailAlloc_865_, 3, v_l_729_);
lean_ctor_set(v_reuseFailAlloc_865_, 4, v_r_730_);
v___x_864_ = v_reuseFailAlloc_865_;
goto v_reusejp_863_;
}
v_reusejp_863_:
{
return v___x_864_;
}
}
case 2:
{
lean_object* v_impl_866_; lean_object* v___x_867_; 
lean_dec(v_size_726_);
v_impl_866_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_LeanOptions_fromOptions_x3f_spec__0___redArg(v_k_723_, v_v_724_, v_r_730_);
v___x_867_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_729_))
{
lean_object* v_size_868_; lean_object* v_size_869_; lean_object* v_k_870_; lean_object* v_v_871_; lean_object* v_l_872_; lean_object* v_r_873_; lean_object* v___x_874_; lean_object* v___x_875_; uint8_t v___x_876_; 
v_size_868_ = lean_ctor_get(v_l_729_, 0);
v_size_869_ = lean_ctor_get(v_impl_866_, 0);
v_k_870_ = lean_ctor_get(v_impl_866_, 1);
v_v_871_ = lean_ctor_get(v_impl_866_, 2);
v_l_872_ = lean_ctor_get(v_impl_866_, 3);
lean_inc(v_l_872_);
v_r_873_ = lean_ctor_get(v_impl_866_, 4);
v___x_874_ = lean_unsigned_to_nat(3u);
v___x_875_ = lean_nat_mul(v___x_874_, v_size_868_);
v___x_876_ = lean_nat_dec_lt(v___x_875_, v_size_869_);
lean_dec(v___x_875_);
if (v___x_876_ == 0)
{
lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_880_; 
lean_dec(v_l_872_);
v___x_877_ = lean_nat_add(v___x_867_, v_size_868_);
v___x_878_ = lean_nat_add(v___x_877_, v_size_869_);
lean_dec(v___x_877_);
if (v_isShared_733_ == 0)
{
lean_ctor_set(v___x_732_, 4, v_impl_866_);
lean_ctor_set(v___x_732_, 0, v___x_878_);
v___x_880_ = v___x_732_;
goto v_reusejp_879_;
}
else
{
lean_object* v_reuseFailAlloc_881_; 
v_reuseFailAlloc_881_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_881_, 0, v___x_878_);
lean_ctor_set(v_reuseFailAlloc_881_, 1, v_k_727_);
lean_ctor_set(v_reuseFailAlloc_881_, 2, v_v_728_);
lean_ctor_set(v_reuseFailAlloc_881_, 3, v_l_729_);
lean_ctor_set(v_reuseFailAlloc_881_, 4, v_impl_866_);
v___x_880_ = v_reuseFailAlloc_881_;
goto v_reusejp_879_;
}
v_reusejp_879_:
{
return v___x_880_;
}
}
else
{
lean_object* v___x_883_; uint8_t v_isShared_884_; uint8_t v_isSharedCheck_936_; 
lean_inc(v_r_873_);
lean_inc(v_v_871_);
lean_inc(v_k_870_);
lean_inc(v_size_869_);
v_isSharedCheck_936_ = !lean_is_exclusive(v_impl_866_);
if (v_isSharedCheck_936_ == 0)
{
lean_object* v_unused_937_; lean_object* v_unused_938_; lean_object* v_unused_939_; lean_object* v_unused_940_; lean_object* v_unused_941_; 
v_unused_937_ = lean_ctor_get(v_impl_866_, 4);
lean_dec(v_unused_937_);
v_unused_938_ = lean_ctor_get(v_impl_866_, 3);
lean_dec(v_unused_938_);
v_unused_939_ = lean_ctor_get(v_impl_866_, 2);
lean_dec(v_unused_939_);
v_unused_940_ = lean_ctor_get(v_impl_866_, 1);
lean_dec(v_unused_940_);
v_unused_941_ = lean_ctor_get(v_impl_866_, 0);
lean_dec(v_unused_941_);
v___x_883_ = v_impl_866_;
v_isShared_884_ = v_isSharedCheck_936_;
goto v_resetjp_882_;
}
else
{
lean_dec(v_impl_866_);
v___x_883_ = lean_box(0);
v_isShared_884_ = v_isSharedCheck_936_;
goto v_resetjp_882_;
}
v_resetjp_882_:
{
lean_object* v_size_885_; lean_object* v_k_886_; lean_object* v_v_887_; lean_object* v_l_888_; lean_object* v_r_889_; lean_object* v_size_890_; lean_object* v___x_891_; lean_object* v___x_892_; uint8_t v___x_893_; 
v_size_885_ = lean_ctor_get(v_l_872_, 0);
v_k_886_ = lean_ctor_get(v_l_872_, 1);
v_v_887_ = lean_ctor_get(v_l_872_, 2);
v_l_888_ = lean_ctor_get(v_l_872_, 3);
v_r_889_ = lean_ctor_get(v_l_872_, 4);
v_size_890_ = lean_ctor_get(v_r_873_, 0);
v___x_891_ = lean_unsigned_to_nat(2u);
v___x_892_ = lean_nat_mul(v___x_891_, v_size_890_);
v___x_893_ = lean_nat_dec_lt(v_size_885_, v___x_892_);
lean_dec(v___x_892_);
if (v___x_893_ == 0)
{
lean_object* v___x_895_; uint8_t v_isShared_896_; uint8_t v_isSharedCheck_921_; 
lean_inc(v_r_889_);
lean_inc(v_l_888_);
lean_inc(v_v_887_);
lean_inc(v_k_886_);
v_isSharedCheck_921_ = !lean_is_exclusive(v_l_872_);
if (v_isSharedCheck_921_ == 0)
{
lean_object* v_unused_922_; lean_object* v_unused_923_; lean_object* v_unused_924_; lean_object* v_unused_925_; lean_object* v_unused_926_; 
v_unused_922_ = lean_ctor_get(v_l_872_, 4);
lean_dec(v_unused_922_);
v_unused_923_ = lean_ctor_get(v_l_872_, 3);
lean_dec(v_unused_923_);
v_unused_924_ = lean_ctor_get(v_l_872_, 2);
lean_dec(v_unused_924_);
v_unused_925_ = lean_ctor_get(v_l_872_, 1);
lean_dec(v_unused_925_);
v_unused_926_ = lean_ctor_get(v_l_872_, 0);
lean_dec(v_unused_926_);
v___x_895_ = v_l_872_;
v_isShared_896_ = v_isSharedCheck_921_;
goto v_resetjp_894_;
}
else
{
lean_dec(v_l_872_);
v___x_895_ = lean_box(0);
v_isShared_896_ = v_isSharedCheck_921_;
goto v_resetjp_894_;
}
v_resetjp_894_:
{
lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___y_900_; lean_object* v___y_901_; lean_object* v___y_902_; lean_object* v___y_911_; 
v___x_897_ = lean_nat_add(v___x_867_, v_size_868_);
v___x_898_ = lean_nat_add(v___x_897_, v_size_869_);
lean_dec(v_size_869_);
if (!lean_is_scalar(v_l_888_))
{
lean_object* v_size_919_; 
v_size_919_ = lean_ctor_get(v_l_888_, 0);
lean_inc(v_size_919_);
v___y_911_ = v_size_919_;
goto v___jp_910_;
}
else
{
lean_object* v___x_920_; 
v___x_920_ = lean_unsigned_to_nat(0u);
v___y_911_ = v___x_920_;
goto v___jp_910_;
}
v___jp_899_:
{
lean_object* v___x_903_; lean_object* v___x_905_; 
v___x_903_ = lean_nat_add(v___y_901_, v___y_902_);
lean_dec(v___y_902_);
lean_dec(v___y_901_);
if (v_isShared_896_ == 0)
{
lean_ctor_set(v___x_895_, 4, v_r_873_);
lean_ctor_set(v___x_895_, 3, v_r_889_);
lean_ctor_set(v___x_895_, 2, v_v_871_);
lean_ctor_set(v___x_895_, 1, v_k_870_);
lean_ctor_set(v___x_895_, 0, v___x_903_);
v___x_905_ = v___x_895_;
goto v_reusejp_904_;
}
else
{
lean_object* v_reuseFailAlloc_909_; 
v_reuseFailAlloc_909_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_909_, 0, v___x_903_);
lean_ctor_set(v_reuseFailAlloc_909_, 1, v_k_870_);
lean_ctor_set(v_reuseFailAlloc_909_, 2, v_v_871_);
lean_ctor_set(v_reuseFailAlloc_909_, 3, v_r_889_);
lean_ctor_set(v_reuseFailAlloc_909_, 4, v_r_873_);
v___x_905_ = v_reuseFailAlloc_909_;
goto v_reusejp_904_;
}
v_reusejp_904_:
{
lean_object* v___x_907_; 
if (v_isShared_884_ == 0)
{
lean_ctor_set(v___x_883_, 4, v___x_905_);
lean_ctor_set(v___x_883_, 3, v___y_900_);
lean_ctor_set(v___x_883_, 2, v_v_887_);
lean_ctor_set(v___x_883_, 1, v_k_886_);
lean_ctor_set(v___x_883_, 0, v___x_898_);
v___x_907_ = v___x_883_;
goto v_reusejp_906_;
}
else
{
lean_object* v_reuseFailAlloc_908_; 
v_reuseFailAlloc_908_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_908_, 0, v___x_898_);
lean_ctor_set(v_reuseFailAlloc_908_, 1, v_k_886_);
lean_ctor_set(v_reuseFailAlloc_908_, 2, v_v_887_);
lean_ctor_set(v_reuseFailAlloc_908_, 3, v___y_900_);
lean_ctor_set(v_reuseFailAlloc_908_, 4, v___x_905_);
v___x_907_ = v_reuseFailAlloc_908_;
goto v_reusejp_906_;
}
v_reusejp_906_:
{
return v___x_907_;
}
}
}
v___jp_910_:
{
lean_object* v___x_912_; lean_object* v___x_914_; 
v___x_912_ = lean_nat_add(v___x_897_, v___y_911_);
lean_dec(v___y_911_);
lean_dec(v___x_897_);
if (v_isShared_733_ == 0)
{
lean_ctor_set(v___x_732_, 4, v_l_888_);
lean_ctor_set(v___x_732_, 0, v___x_912_);
v___x_914_ = v___x_732_;
goto v_reusejp_913_;
}
else
{
lean_object* v_reuseFailAlloc_918_; 
v_reuseFailAlloc_918_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_918_, 0, v___x_912_);
lean_ctor_set(v_reuseFailAlloc_918_, 1, v_k_727_);
lean_ctor_set(v_reuseFailAlloc_918_, 2, v_v_728_);
lean_ctor_set(v_reuseFailAlloc_918_, 3, v_l_729_);
lean_ctor_set(v_reuseFailAlloc_918_, 4, v_l_888_);
v___x_914_ = v_reuseFailAlloc_918_;
goto v_reusejp_913_;
}
v_reusejp_913_:
{
lean_object* v___x_915_; 
v___x_915_ = lean_nat_add(v___x_867_, v_size_890_);
if (!lean_is_scalar(v_r_889_))
{
lean_object* v_size_916_; 
v_size_916_ = lean_ctor_get(v_r_889_, 0);
lean_inc(v_size_916_);
v___y_900_ = v___x_914_;
v___y_901_ = v___x_915_;
v___y_902_ = v_size_916_;
goto v___jp_899_;
}
else
{
lean_object* v___x_917_; 
v___x_917_ = lean_unsigned_to_nat(0u);
v___y_900_ = v___x_914_;
v___y_901_ = v___x_915_;
v___y_902_ = v___x_917_;
goto v___jp_899_;
}
}
}
}
}
else
{
lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_931_; 
v___x_927_ = lean_nat_add(v___x_867_, v_size_868_);
v___x_928_ = lean_nat_add(v___x_927_, v_size_869_);
lean_dec(v_size_869_);
v___x_929_ = lean_nat_add(v___x_927_, v_size_885_);
lean_dec(v___x_927_);
if (v_isShared_884_ == 0)
{
lean_ctor_set(v___x_883_, 4, v_l_872_);
lean_ctor_set(v___x_883_, 3, v_l_729_);
lean_ctor_set(v___x_883_, 2, v_v_728_);
lean_ctor_set(v___x_883_, 1, v_k_727_);
lean_ctor_set(v___x_883_, 0, v___x_929_);
v___x_931_ = v___x_883_;
goto v_reusejp_930_;
}
else
{
lean_object* v_reuseFailAlloc_935_; 
v_reuseFailAlloc_935_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_935_, 0, v___x_929_);
lean_ctor_set(v_reuseFailAlloc_935_, 1, v_k_727_);
lean_ctor_set(v_reuseFailAlloc_935_, 2, v_v_728_);
lean_ctor_set(v_reuseFailAlloc_935_, 3, v_l_729_);
lean_ctor_set(v_reuseFailAlloc_935_, 4, v_l_872_);
v___x_931_ = v_reuseFailAlloc_935_;
goto v_reusejp_930_;
}
v_reusejp_930_:
{
lean_object* v___x_933_; 
if (v_isShared_733_ == 0)
{
lean_ctor_set(v___x_732_, 4, v_r_873_);
lean_ctor_set(v___x_732_, 3, v___x_931_);
lean_ctor_set(v___x_732_, 2, v_v_871_);
lean_ctor_set(v___x_732_, 1, v_k_870_);
lean_ctor_set(v___x_732_, 0, v___x_928_);
v___x_933_ = v___x_732_;
goto v_reusejp_932_;
}
else
{
lean_object* v_reuseFailAlloc_934_; 
v_reuseFailAlloc_934_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_934_, 0, v___x_928_);
lean_ctor_set(v_reuseFailAlloc_934_, 1, v_k_870_);
lean_ctor_set(v_reuseFailAlloc_934_, 2, v_v_871_);
lean_ctor_set(v_reuseFailAlloc_934_, 3, v___x_931_);
lean_ctor_set(v_reuseFailAlloc_934_, 4, v_r_873_);
v___x_933_ = v_reuseFailAlloc_934_;
goto v_reusejp_932_;
}
v_reusejp_932_:
{
return v___x_933_;
}
}
}
}
}
}
else
{
lean_object* v_l_942_; 
v_l_942_ = lean_ctor_get(v_impl_866_, 3);
lean_inc(v_l_942_);
if (!lean_is_scalar(v_l_942_))
{
lean_object* v_r_943_; lean_object* v_k_944_; lean_object* v_v_945_; lean_object* v___x_947_; uint8_t v_isShared_948_; uint8_t v_isSharedCheck_968_; 
v_r_943_ = lean_ctor_get(v_impl_866_, 4);
v_k_944_ = lean_ctor_get(v_impl_866_, 1);
v_v_945_ = lean_ctor_get(v_impl_866_, 2);
v_isSharedCheck_968_ = !lean_is_exclusive(v_impl_866_);
if (v_isSharedCheck_968_ == 0)
{
lean_object* v_unused_969_; lean_object* v_unused_970_; 
v_unused_969_ = lean_ctor_get(v_impl_866_, 3);
lean_dec(v_unused_969_);
v_unused_970_ = lean_ctor_get(v_impl_866_, 0);
lean_dec(v_unused_970_);
v___x_947_ = v_impl_866_;
v_isShared_948_ = v_isSharedCheck_968_;
goto v_resetjp_946_;
}
else
{
lean_inc(v_r_943_);
lean_inc(v_v_945_);
lean_inc(v_k_944_);
lean_dec(v_impl_866_);
v___x_947_ = lean_box(0);
v_isShared_948_ = v_isSharedCheck_968_;
goto v_resetjp_946_;
}
v_resetjp_946_:
{
lean_object* v_k_949_; lean_object* v_v_950_; lean_object* v___x_952_; uint8_t v_isShared_953_; uint8_t v_isSharedCheck_964_; 
v_k_949_ = lean_ctor_get(v_l_942_, 1);
v_v_950_ = lean_ctor_get(v_l_942_, 2);
v_isSharedCheck_964_ = !lean_is_exclusive(v_l_942_);
if (v_isSharedCheck_964_ == 0)
{
lean_object* v_unused_965_; lean_object* v_unused_966_; lean_object* v_unused_967_; 
v_unused_965_ = lean_ctor_get(v_l_942_, 4);
lean_dec(v_unused_965_);
v_unused_966_ = lean_ctor_get(v_l_942_, 3);
lean_dec(v_unused_966_);
v_unused_967_ = lean_ctor_get(v_l_942_, 0);
lean_dec(v_unused_967_);
v___x_952_ = v_l_942_;
v_isShared_953_ = v_isSharedCheck_964_;
goto v_resetjp_951_;
}
else
{
lean_inc(v_v_950_);
lean_inc(v_k_949_);
lean_dec(v_l_942_);
v___x_952_ = lean_box(0);
v_isShared_953_ = v_isSharedCheck_964_;
goto v_resetjp_951_;
}
v_resetjp_951_:
{
lean_object* v___x_954_; lean_object* v___x_956_; 
v___x_954_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_943_, 2);
if (v_isShared_953_ == 0)
{
lean_ctor_set(v___x_952_, 4, v_r_943_);
lean_ctor_set(v___x_952_, 3, v_r_943_);
lean_ctor_set(v___x_952_, 2, v_v_728_);
lean_ctor_set(v___x_952_, 1, v_k_727_);
lean_ctor_set(v___x_952_, 0, v___x_867_);
v___x_956_ = v___x_952_;
goto v_reusejp_955_;
}
else
{
lean_object* v_reuseFailAlloc_963_; 
v_reuseFailAlloc_963_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_963_, 0, v___x_867_);
lean_ctor_set(v_reuseFailAlloc_963_, 1, v_k_727_);
lean_ctor_set(v_reuseFailAlloc_963_, 2, v_v_728_);
lean_ctor_set(v_reuseFailAlloc_963_, 3, v_r_943_);
lean_ctor_set(v_reuseFailAlloc_963_, 4, v_r_943_);
v___x_956_ = v_reuseFailAlloc_963_;
goto v_reusejp_955_;
}
v_reusejp_955_:
{
lean_object* v___x_958_; 
lean_inc(v_r_943_);
if (v_isShared_948_ == 0)
{
lean_ctor_set(v___x_947_, 3, v_r_943_);
lean_ctor_set(v___x_947_, 0, v___x_867_);
v___x_958_ = v___x_947_;
goto v_reusejp_957_;
}
else
{
lean_object* v_reuseFailAlloc_962_; 
v_reuseFailAlloc_962_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_962_, 0, v___x_867_);
lean_ctor_set(v_reuseFailAlloc_962_, 1, v_k_944_);
lean_ctor_set(v_reuseFailAlloc_962_, 2, v_v_945_);
lean_ctor_set(v_reuseFailAlloc_962_, 3, v_r_943_);
lean_ctor_set(v_reuseFailAlloc_962_, 4, v_r_943_);
v___x_958_ = v_reuseFailAlloc_962_;
goto v_reusejp_957_;
}
v_reusejp_957_:
{
lean_object* v___x_960_; 
if (v_isShared_733_ == 0)
{
lean_ctor_set(v___x_732_, 4, v___x_958_);
lean_ctor_set(v___x_732_, 3, v___x_956_);
lean_ctor_set(v___x_732_, 2, v_v_950_);
lean_ctor_set(v___x_732_, 1, v_k_949_);
lean_ctor_set(v___x_732_, 0, v___x_954_);
v___x_960_ = v___x_732_;
goto v_reusejp_959_;
}
else
{
lean_object* v_reuseFailAlloc_961_; 
v_reuseFailAlloc_961_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_961_, 0, v___x_954_);
lean_ctor_set(v_reuseFailAlloc_961_, 1, v_k_949_);
lean_ctor_set(v_reuseFailAlloc_961_, 2, v_v_950_);
lean_ctor_set(v_reuseFailAlloc_961_, 3, v___x_956_);
lean_ctor_set(v_reuseFailAlloc_961_, 4, v___x_958_);
v___x_960_ = v_reuseFailAlloc_961_;
goto v_reusejp_959_;
}
v_reusejp_959_:
{
return v___x_960_;
}
}
}
}
}
}
else
{
lean_object* v_r_971_; 
v_r_971_ = lean_ctor_get(v_impl_866_, 4);
lean_inc(v_r_971_);
if (!lean_is_scalar(v_r_971_))
{
lean_object* v_k_972_; lean_object* v_v_973_; lean_object* v___x_975_; uint8_t v_isShared_976_; uint8_t v_isSharedCheck_984_; 
v_k_972_ = lean_ctor_get(v_impl_866_, 1);
v_v_973_ = lean_ctor_get(v_impl_866_, 2);
v_isSharedCheck_984_ = !lean_is_exclusive(v_impl_866_);
if (v_isSharedCheck_984_ == 0)
{
lean_object* v_unused_985_; lean_object* v_unused_986_; lean_object* v_unused_987_; 
v_unused_985_ = lean_ctor_get(v_impl_866_, 4);
lean_dec(v_unused_985_);
v_unused_986_ = lean_ctor_get(v_impl_866_, 3);
lean_dec(v_unused_986_);
v_unused_987_ = lean_ctor_get(v_impl_866_, 0);
lean_dec(v_unused_987_);
v___x_975_ = v_impl_866_;
v_isShared_976_ = v_isSharedCheck_984_;
goto v_resetjp_974_;
}
else
{
lean_inc(v_v_973_);
lean_inc(v_k_972_);
lean_dec(v_impl_866_);
v___x_975_ = lean_box(0);
v_isShared_976_ = v_isSharedCheck_984_;
goto v_resetjp_974_;
}
v_resetjp_974_:
{
lean_object* v___x_977_; lean_object* v___x_979_; 
v___x_977_ = lean_unsigned_to_nat(3u);
if (v_isShared_976_ == 0)
{
lean_ctor_set(v___x_975_, 4, v_l_942_);
lean_ctor_set(v___x_975_, 2, v_v_728_);
lean_ctor_set(v___x_975_, 1, v_k_727_);
lean_ctor_set(v___x_975_, 0, v___x_867_);
v___x_979_ = v___x_975_;
goto v_reusejp_978_;
}
else
{
lean_object* v_reuseFailAlloc_983_; 
v_reuseFailAlloc_983_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_983_, 0, v___x_867_);
lean_ctor_set(v_reuseFailAlloc_983_, 1, v_k_727_);
lean_ctor_set(v_reuseFailAlloc_983_, 2, v_v_728_);
lean_ctor_set(v_reuseFailAlloc_983_, 3, v_l_942_);
lean_ctor_set(v_reuseFailAlloc_983_, 4, v_l_942_);
v___x_979_ = v_reuseFailAlloc_983_;
goto v_reusejp_978_;
}
v_reusejp_978_:
{
lean_object* v___x_981_; 
if (v_isShared_733_ == 0)
{
lean_ctor_set(v___x_732_, 4, v_r_971_);
lean_ctor_set(v___x_732_, 3, v___x_979_);
lean_ctor_set(v___x_732_, 2, v_v_973_);
lean_ctor_set(v___x_732_, 1, v_k_972_);
lean_ctor_set(v___x_732_, 0, v___x_977_);
v___x_981_ = v___x_732_;
goto v_reusejp_980_;
}
else
{
lean_object* v_reuseFailAlloc_982_; 
v_reuseFailAlloc_982_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_982_, 0, v___x_977_);
lean_ctor_set(v_reuseFailAlloc_982_, 1, v_k_972_);
lean_ctor_set(v_reuseFailAlloc_982_, 2, v_v_973_);
lean_ctor_set(v_reuseFailAlloc_982_, 3, v___x_979_);
lean_ctor_set(v_reuseFailAlloc_982_, 4, v_r_971_);
v___x_981_ = v_reuseFailAlloc_982_;
goto v_reusejp_980_;
}
v_reusejp_980_:
{
return v___x_981_;
}
}
}
}
else
{
lean_object* v___x_988_; lean_object* v___x_990_; 
v___x_988_ = lean_unsigned_to_nat(2u);
if (v_isShared_733_ == 0)
{
lean_ctor_set(v___x_732_, 4, v_impl_866_);
lean_ctor_set(v___x_732_, 3, v_r_971_);
lean_ctor_set(v___x_732_, 0, v___x_988_);
v___x_990_ = v___x_732_;
goto v_reusejp_989_;
}
else
{
lean_object* v_reuseFailAlloc_991_; 
v_reuseFailAlloc_991_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_991_, 0, v___x_988_);
lean_ctor_set(v_reuseFailAlloc_991_, 1, v_k_727_);
lean_ctor_set(v_reuseFailAlloc_991_, 2, v_v_728_);
lean_ctor_set(v_reuseFailAlloc_991_, 3, v_r_971_);
lean_ctor_set(v_reuseFailAlloc_991_, 4, v_impl_866_);
v___x_990_ = v_reuseFailAlloc_991_;
goto v_reusejp_989_;
}
v_reusejp_989_:
{
return v___x_990_;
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
lean_object* v___x_993_; lean_object* v___x_994_; 
v___x_993_ = lean_unsigned_to_nat(1u);
v___x_994_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_994_, 0, v___x_993_);
lean_ctor_set(v___x_994_, 1, v_k_723_);
lean_ctor_set(v___x_994_, 2, v_v_724_);
lean_ctor_set(v___x_994_, 3, v_t_725_);
lean_ctor_set(v___x_994_, 4, v_t_725_);
return v___x_994_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_LeanOptions_fromOptions_x3f_spec__1(lean_object* v_init_995_, lean_object* v_x_996_){
_start:
{
if (!lean_is_scalar(v_x_996_))
{
lean_object* v_k_997_; lean_object* v_v_998_; lean_object* v_l_999_; lean_object* v_r_1000_; lean_object* v___x_1001_; 
v_k_997_ = lean_ctor_get(v_x_996_, 1);
lean_inc(v_k_997_);
v_v_998_ = lean_ctor_get(v_x_996_, 2);
lean_inc(v_v_998_);
v_l_999_ = lean_ctor_get(v_x_996_, 3);
lean_inc(v_l_999_);
v_r_1000_ = lean_ctor_get(v_x_996_, 4);
lean_inc(v_r_1000_);
lean_dec_ref_known(v_x_996_, 5);
v___x_1001_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_LeanOptions_fromOptions_x3f_spec__1(v_init_995_, v_l_999_);
if (!lean_is_scalar(v___x_1001_))
{
lean_object* v_val_1002_; lean_object* v_a_1003_; lean_object* v___x_1004_; 
v_val_1002_ = lean_ctor_get(v___x_1001_, 0);
lean_inc(v_val_1002_);
lean_dec_ref_known(v___x_1001_, 1);
v_a_1003_ = lean_ctor_get(v_val_1002_, 0);
lean_inc(v_a_1003_);
lean_dec(v_val_1002_);
v___x_1004_ = l_Lean_LeanOptionValue_ofDataValue_x3f(v_v_998_);
if (!lean_is_scalar(v___x_1004_))
{
lean_object* v_val_1006_; lean_object* v___x_1007_; 
v_val_1006_ = lean_ctor_get(v___x_1004_, 0);
lean_inc(v_val_1006_);
lean_dec_ref_known(v___x_1004_, 1);
v___x_1007_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_LeanOptions_fromOptions_x3f_spec__0___redArg(v_k_997_, v_val_1006_, v_a_1003_);
v_init_995_ = v___x_1007_;
v_x_996_ = v_r_1000_;
goto _start;
}
else
{
lean_object* v___x_1005_; 
lean_dec(v_a_1003_);
lean_dec(v_r_1000_);
lean_dec(v_k_997_);
v___x_1005_ = lean_box(0);
return v___x_1005_;
}
}
else
{
lean_dec(v_r_1000_);
lean_dec(v_v_998_);
lean_dec(v_k_997_);
return v___x_1001_;
}
}
else
{
lean_object* v___x_1009_; lean_object* v___x_1010_; 
v___x_1009_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1009_, 0, v_init_995_);
v___x_1010_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1010_, 0, v___x_1009_);
return v___x_1010_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LeanOptions_fromOptions_x3f(lean_object* v_options_1011_){
_start:
{
lean_object* v_map_1012_; lean_object* v_values_1013_; lean_object* v___x_1014_; 
v_map_1012_ = lean_ctor_get(v_options_1011_, 0);
lean_inc(v_map_1012_);
lean_dec_ref(v_options_1011_);
v_values_1013_ = lean_box(1);
v___x_1014_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_LeanOptions_fromOptions_x3f_spec__1(v_values_1013_, v_map_1012_);
if (!lean_is_scalar(v___x_1014_))
{
lean_object* v_val_1016_; lean_object* v___x_1018_; uint8_t v_isShared_1019_; uint8_t v_isSharedCheck_1024_; 
v_val_1016_ = lean_ctor_get(v___x_1014_, 0);
v_isSharedCheck_1024_ = !lean_is_exclusive(v___x_1014_);
if (v_isSharedCheck_1024_ == 0)
{
v___x_1018_ = v___x_1014_;
v_isShared_1019_ = v_isSharedCheck_1024_;
goto v_resetjp_1017_;
}
else
{
lean_inc(v_val_1016_);
lean_dec(v___x_1014_);
v___x_1018_ = lean_box(0);
v_isShared_1019_ = v_isSharedCheck_1024_;
goto v_resetjp_1017_;
}
v_resetjp_1017_:
{
lean_object* v_a_1020_; lean_object* v___x_1022_; 
v_a_1020_ = lean_ctor_get(v_val_1016_, 0);
lean_inc(v_a_1020_);
lean_dec(v_val_1016_);
if (v_isShared_1019_ == 0)
{
lean_ctor_set(v___x_1018_, 0, v_a_1020_);
v___x_1022_ = v___x_1018_;
goto v_reusejp_1021_;
}
else
{
lean_object* v_reuseFailAlloc_1023_; 
v_reuseFailAlloc_1023_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1023_, 0, v_a_1020_);
v___x_1022_ = v_reuseFailAlloc_1023_;
goto v_reusejp_1021_;
}
v_reusejp_1021_:
{
return v___x_1022_;
}
}
}
else
{
lean_object* v___x_1015_; 
v___x_1015_ = lean_box(0);
return v___x_1015_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_LeanOptions_fromOptions_x3f_spec__0(lean_object* v_00_u03b2_1025_, lean_object* v_k_1026_, lean_object* v_v_1027_, lean_object* v_t_1028_, lean_object* v_hl_1029_){
_start:
{
lean_object* v___x_1030_; 
v___x_1030_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_LeanOptions_fromOptions_x3f_spec__0___redArg(v_k_1026_, v_v_1027_, v_t_1028_);
return v___x_1030_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonLeanOptions___lam__0(lean_object* v___f_1031_, lean_object* v_j_1032_){
_start:
{
lean_object* v___y_1033_; uint8_t v___y_1034_; 
{
struct lean_results_1 _res = l_Lean_NameMap_fromJson_x3f___redArg(v___f_1031_, v_j_1032_);
v___y_1033_ = _res.v0;
v___y_1034_ = _res.v1;
}
if (v___y_1034_ == 0)
{
uint8_t v_tag_1035_; 
v_tag_1035_ = 0;
struct lean_results_1 _res = {v___y_1033_, v_tag_1035_};
return _res;
}
else
{
uint8_t v_tag_1036_; 
v_tag_1036_ = 1;
struct lean_results_1 _res = {v___y_1033_, v_tag_1036_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonLeanOptions___lam__0___boxed(lean_object* v___f_1037_, lean_object* v_j_1038_){
_start:
{
lean_object* v_res_1039_; 
{
struct lean_results_1 _res = l_Lean_instFromJsonLeanOptions___lam__0(v___f_1037_, v_j_1038_);
v_res_1039_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1039_, 0, _res.v0);
}
return v_res_1039_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonLeanOptions___lam__0(lean_object* v___f_1043_, lean_object* v_options_1044_){
_start:
{
lean_object* v___x_1045_; 
v___x_1045_ = l_Lean_NameMap_toJson___redArg(v___f_1043_, v_options_1044_);
return v___x_1045_;
}
}
lean_object* runtime_initialize_Lean_Data_Json_FromToJson_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Util_LeanOptions(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Data_Json_FromToJson_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_instInhabitedLeanOptions_default = _init_l_Lean_instInhabitedLeanOptions_default();
lean_mark_persistent(l_Lean_instInhabitedLeanOptions_default);
l_Lean_instInhabitedLeanOptions = _init_l_Lean_instInhabitedLeanOptions();
lean_mark_persistent(l_Lean_instInhabitedLeanOptions);
l_Lean_instEmptyCollectionLeanOptions = _init_l_Lean_instEmptyCollectionLeanOptions();
lean_mark_persistent(l_Lean_instEmptyCollectionLeanOptions);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Util_LeanOptions(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_Json_FromToJson_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Util_LeanOptions(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_Json_FromToJson_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_LeanOptions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Util_LeanOptions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Util_LeanOptions(builtin);
}
#ifdef __cplusplus
}
#endif
