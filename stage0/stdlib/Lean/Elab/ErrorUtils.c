// Lean compiler output
// Module: Lean.Elab.ErrorUtils
// Imports: public import Lean.Message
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
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
extern lean_object* l_Lean_MessageData_nil;
static const lean_string_object l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "th"};
static const lean_object* l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__0 = (const lean_object*)&l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__0_value;
static const lean_string_object l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "rd"};
static const lean_object* l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__1 = (const lean_object*)&l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__1_value;
static const lean_string_object l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "nd"};
static const lean_object* l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__2 = (const lean_object*)&l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__2_value;
static const lean_string_object l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "tenth"};
static const lean_object* l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__3 = (const lean_object*)&l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__3_value;
static const lean_string_object l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ninth"};
static const lean_object* l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__4 = (const lean_object*)&l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__4_value;
static const lean_string_object l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "eighth"};
static const lean_object* l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__5 = (const lean_object*)&l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__5_value;
static const lean_string_object l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "seventh"};
static const lean_object* l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__6 = (const lean_object*)&l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__6_value;
static const lean_string_object l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "sixth"};
static const lean_object* l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__7 = (const lean_object*)&l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__7_value;
static const lean_string_object l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "fifth"};
static const lean_object* l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__8 = (const lean_object*)&l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__8_value;
static const lean_string_object l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "fourth"};
static const lean_object* l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__9 = (const lean_object*)&l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__9_value;
static const lean_string_object l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "third"};
static const lean_object* l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__10 = (const lean_object*)&l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__10_value;
static const lean_string_object l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "second"};
static const lean_object* l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__11 = (const lean_object*)&l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__11_value;
static const lean_string_object l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "first"};
static const lean_object* l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__12 = (const lean_object*)&l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__12_value;
static const lean_string_object l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "zeroth"};
static const lean_object* l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__13 = (const lean_object*)&l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__13_value;
LEAN_EXPORT lean_object* l_Lean_Internal_ErrorUtils_Nat_toOrdinal(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Internal_ErrorUtils_Nat_toOrdinal___boxed(lean_object*);
static const lean_string_object l_Lean_Internal_ErrorUtils_instHasOxfordStringsString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Internal_ErrorUtils_instHasOxfordStringsString___closed__0 = (const lean_object*)&l_Lean_Internal_ErrorUtils_instHasOxfordStringsString___closed__0_value;
static const lean_string_object l_Lean_Internal_ErrorUtils_instHasOxfordStringsString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " and "};
static const lean_object* l_Lean_Internal_ErrorUtils_instHasOxfordStringsString___closed__1 = (const lean_object*)&l_Lean_Internal_ErrorUtils_instHasOxfordStringsString___closed__1_value;
static const lean_string_object l_Lean_Internal_ErrorUtils_instHasOxfordStringsString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_Lean_Internal_ErrorUtils_instHasOxfordStringsString___closed__2 = (const lean_object*)&l_Lean_Internal_ErrorUtils_instHasOxfordStringsString___closed__2_value;
static const lean_string_object l_Lean_Internal_ErrorUtils_instHasOxfordStringsString___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = ", and "};
static const lean_object* l_Lean_Internal_ErrorUtils_instHasOxfordStringsString___closed__3 = (const lean_object*)&l_Lean_Internal_ErrorUtils_instHasOxfordStringsString___closed__3_value;
static const lean_ctor_object l_Lean_Internal_ErrorUtils_instHasOxfordStringsString___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Internal_ErrorUtils_instHasOxfordStringsString___closed__0_value),((lean_object*)&l_Lean_Internal_ErrorUtils_instHasOxfordStringsString___closed__1_value),((lean_object*)&l_Lean_Internal_ErrorUtils_instHasOxfordStringsString___closed__2_value),((lean_object*)&l_Lean_Internal_ErrorUtils_instHasOxfordStringsString___closed__3_value)}};
static const lean_object* l_Lean_Internal_ErrorUtils_instHasOxfordStringsString___closed__4 = (const lean_object*)&l_Lean_Internal_ErrorUtils_instHasOxfordStringsString___closed__4_value;
LEAN_EXPORT const lean_object* l_Lean_Internal_ErrorUtils_instHasOxfordStringsString = (const lean_object*)&l_Lean_Internal_ErrorUtils_instHasOxfordStringsString___closed__4_value;
static const lean_ctor_object l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Internal_ErrorUtils_instHasOxfordStringsString___closed__0_value)}};
static const lean_object* l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__0 = (const lean_object*)&l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__0_value;
static lean_once_cell_t l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__1;
static const lean_ctor_object l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Internal_ErrorUtils_instHasOxfordStringsString___closed__1_value)}};
static const lean_object* l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__2 = (const lean_object*)&l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__2_value;
static lean_once_cell_t l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__3;
static const lean_ctor_object l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Internal_ErrorUtils_instHasOxfordStringsString___closed__2_value)}};
static const lean_object* l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__4 = (const lean_object*)&l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__4_value;
static lean_once_cell_t l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__5;
static const lean_ctor_object l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Internal_ErrorUtils_instHasOxfordStringsString___closed__3_value)}};
static const lean_object* l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__6 = (const lean_object*)&l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__6_value;
static lean_once_cell_t l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__7;
static lean_once_cell_t l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__8;
LEAN_EXPORT lean_object* l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData;
LEAN_EXPORT lean_object* l_Lean_Internal_ErrorUtils_List_toOxford___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Internal_ErrorUtils_List_toOxford(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Internal_ErrorUtils_instHasPluralDefaultsString___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "s"};
static const lean_object* l_Lean_Internal_ErrorUtils_instHasPluralDefaultsString___lam__0___closed__0 = (const lean_object*)&l_Lean_Internal_ErrorUtils_instHasPluralDefaultsString___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Internal_ErrorUtils_instHasPluralDefaultsString___lam__0(lean_object*);
static const lean_closure_object l_Lean_Internal_ErrorUtils_instHasPluralDefaultsString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Internal_ErrorUtils_instHasPluralDefaultsString___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Internal_ErrorUtils_instHasPluralDefaultsString___closed__0 = (const lean_object*)&l_Lean_Internal_ErrorUtils_instHasPluralDefaultsString___closed__0_value;
static const lean_ctor_object l_Lean_Internal_ErrorUtils_instHasPluralDefaultsString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Internal_ErrorUtils_instHasOxfordStringsString___closed__0_value),((lean_object*)&l_Lean_Internal_ErrorUtils_instHasPluralDefaultsString___closed__0_value)}};
static const lean_object* l_Lean_Internal_ErrorUtils_instHasPluralDefaultsString___closed__1 = (const lean_object*)&l_Lean_Internal_ErrorUtils_instHasPluralDefaultsString___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Internal_ErrorUtils_instHasPluralDefaultsString = (const lean_object*)&l_Lean_Internal_ErrorUtils_instHasPluralDefaultsString___closed__1_value;
static lean_once_cell_t l_Lean_Internal_ErrorUtils_instHasPluralDefaultsMessageData___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Internal_ErrorUtils_instHasPluralDefaultsMessageData___lam__0___closed__0;
LEAN_EXPORT lean_object* l_Lean_Internal_ErrorUtils_instHasPluralDefaultsMessageData___lam__0(lean_object*);
static const lean_closure_object l_Lean_Internal_ErrorUtils_instHasPluralDefaultsMessageData___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Internal_ErrorUtils_instHasPluralDefaultsMessageData___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Internal_ErrorUtils_instHasPluralDefaultsMessageData___closed__0 = (const lean_object*)&l_Lean_Internal_ErrorUtils_instHasPluralDefaultsMessageData___closed__0_value;
static lean_once_cell_t l_Lean_Internal_ErrorUtils_instHasPluralDefaultsMessageData___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Internal_ErrorUtils_instHasPluralDefaultsMessageData___closed__1;
LEAN_EXPORT lean_object* l_Lean_Internal_ErrorUtils_instHasPluralDefaultsMessageData;
LEAN_EXPORT lean_object* l_Lean_Internal_ErrorUtils_Nat_plural___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Internal_ErrorUtils_Nat_plural___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Internal_ErrorUtils_Nat_plural(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Internal_ErrorUtils_Nat_plural___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Internal_ErrorUtils_Nat_toOrdinal(lean_object* v_x_15_){
_start:
{
lean_object* v___x_16_; uint8_t v___x_17_; 
v___x_16_ = lean_unsigned_to_nat(0u);
v___x_17_ = lean_nat_dec_eq(v_x_15_, v___x_16_);
if (v___x_17_ == 0)
{
lean_object* v___x_18_; uint8_t v___x_19_; 
v___x_18_ = lean_unsigned_to_nat(1u);
v___x_19_ = lean_nat_dec_eq(v_x_15_, v___x_18_);
if (v___x_19_ == 0)
{
lean_object* v___x_20_; uint8_t v___x_21_; 
v___x_20_ = lean_unsigned_to_nat(2u);
v___x_21_ = lean_nat_dec_eq(v_x_15_, v___x_20_);
if (v___x_21_ == 0)
{
lean_object* v___x_22_; uint8_t v___x_23_; 
v___x_22_ = lean_unsigned_to_nat(3u);
v___x_23_ = lean_nat_dec_eq(v_x_15_, v___x_22_);
if (v___x_23_ == 0)
{
lean_object* v___x_24_; uint8_t v___x_25_; 
v___x_24_ = lean_unsigned_to_nat(4u);
v___x_25_ = lean_nat_dec_eq(v_x_15_, v___x_24_);
if (v___x_25_ == 0)
{
lean_object* v___x_26_; uint8_t v___x_27_; 
v___x_26_ = lean_unsigned_to_nat(5u);
v___x_27_ = lean_nat_dec_eq(v_x_15_, v___x_26_);
if (v___x_27_ == 0)
{
lean_object* v___x_28_; uint8_t v___x_29_; 
v___x_28_ = lean_unsigned_to_nat(6u);
v___x_29_ = lean_nat_dec_eq(v_x_15_, v___x_28_);
if (v___x_29_ == 0)
{
lean_object* v___x_30_; uint8_t v___x_31_; 
v___x_30_ = lean_unsigned_to_nat(7u);
v___x_31_ = lean_nat_dec_eq(v_x_15_, v___x_30_);
if (v___x_31_ == 0)
{
lean_object* v___x_32_; uint8_t v___x_33_; 
v___x_32_ = lean_unsigned_to_nat(8u);
v___x_33_ = lean_nat_dec_eq(v_x_15_, v___x_32_);
if (v___x_33_ == 0)
{
lean_object* v___x_34_; uint8_t v___x_35_; 
v___x_34_ = lean_unsigned_to_nat(9u);
v___x_35_ = lean_nat_dec_eq(v_x_15_, v___x_34_);
if (v___x_35_ == 0)
{
lean_object* v___x_36_; uint8_t v___x_50_; 
v___x_36_ = lean_unsigned_to_nat(10u);
v___x_50_ = lean_nat_dec_eq(v_x_15_, v___x_36_);
if (v___x_50_ == 0)
{
lean_object* v___x_51_; lean_object* v___x_52_; uint8_t v___x_53_; 
v___x_51_ = lean_unsigned_to_nat(100u);
v___x_52_ = lean_nat_mod(v_x_15_, v___x_51_);
v___x_53_ = lean_nat_dec_lt(v___x_36_, v___x_52_);
if (v___x_53_ == 0)
{
lean_dec(v___x_52_);
goto v___jp_37_;
}
else
{
lean_object* v___x_54_; uint8_t v___x_55_; 
v___x_54_ = lean_unsigned_to_nat(20u);
v___x_55_ = lean_nat_dec_lt(v___x_52_, v___x_54_);
lean_dec(v___x_52_);
if (v___x_55_ == 0)
{
goto v___jp_37_;
}
else
{
lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; 
v___x_56_ = l_Nat_reprFast(v_x_15_);
v___x_57_ = ((lean_object*)(l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__0));
v___x_58_ = lean_string_append(v___x_56_, v___x_57_);
return v___x_58_;
}
}
}
else
{
lean_object* v___x_59_; 
v___x_59_ = ((lean_object*)(l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__3));
return v___x_59_;
}
v___jp_37_:
{
lean_object* v___x_38_; uint8_t v___x_39_; 
v___x_38_ = lean_nat_mod(v_x_15_, v___x_36_);
v___x_39_ = lean_nat_dec_eq(v___x_38_, v___x_20_);
if (v___x_39_ == 0)
{
uint8_t v___x_40_; 
v___x_40_ = lean_nat_dec_eq(v___x_38_, v___x_22_);
lean_dec(v___x_38_);
if (v___x_40_ == 0)
{
lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; 
v___x_41_ = l_Nat_reprFast(v_x_15_);
v___x_42_ = ((lean_object*)(l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__0));
v___x_43_ = lean_string_append(v___x_41_, v___x_42_);
return v___x_43_;
}
else
{
lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; 
v___x_44_ = l_Nat_reprFast(v_x_15_);
v___x_45_ = ((lean_object*)(l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__1));
v___x_46_ = lean_string_append(v___x_44_, v___x_45_);
return v___x_46_;
}
}
else
{
lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; 
lean_dec(v___x_38_);
v___x_47_ = l_Nat_reprFast(v_x_15_);
v___x_48_ = ((lean_object*)(l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__2));
v___x_49_ = lean_string_append(v___x_47_, v___x_48_);
return v___x_49_;
}
}
}
else
{
lean_object* v___x_60_; 
v___x_60_ = ((lean_object*)(l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__4));
return v___x_60_;
}
}
else
{
lean_object* v___x_61_; 
v___x_61_ = ((lean_object*)(l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__5));
return v___x_61_;
}
}
else
{
lean_object* v___x_62_; 
v___x_62_ = ((lean_object*)(l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__6));
return v___x_62_;
}
}
else
{
lean_object* v___x_63_; 
v___x_63_ = ((lean_object*)(l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__7));
return v___x_63_;
}
}
else
{
lean_object* v___x_64_; 
v___x_64_ = ((lean_object*)(l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__8));
return v___x_64_;
}
}
else
{
lean_object* v___x_65_; 
v___x_65_ = ((lean_object*)(l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__9));
return v___x_65_;
}
}
else
{
lean_object* v___x_66_; 
v___x_66_ = ((lean_object*)(l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__10));
return v___x_66_;
}
}
else
{
lean_object* v___x_67_; 
v___x_67_ = ((lean_object*)(l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__11));
return v___x_67_;
}
}
else
{
lean_object* v___x_68_; 
v___x_68_ = ((lean_object*)(l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__12));
return v___x_68_;
}
}
else
{
lean_object* v___x_69_; 
v___x_69_ = ((lean_object*)(l_Lean_Internal_ErrorUtils_Nat_toOrdinal___closed__13));
return v___x_69_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Internal_ErrorUtils_Nat_toOrdinal___boxed(lean_object* v_x_70_){
_start:
{
lean_object* v_res_71_; 
v_res_71_ = l_Lean_Internal_ErrorUtils_Nat_toOrdinal(v_x_70_);
lean_dec(v_x_70_);
return v_res_71_;
}
}
static lean_object* _init_l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__1(void){
_start:
{
lean_object* v___x_84_; lean_object* v___x_85_; 
v___x_84_ = ((lean_object*)(l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__0));
v___x_85_ = l_Lean_MessageData_ofFormat(v___x_84_);
return v___x_85_;
}
}
static lean_object* _init_l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__3(void){
_start:
{
lean_object* v___x_88_; lean_object* v___x_89_; 
v___x_88_ = ((lean_object*)(l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__2));
v___x_89_ = l_Lean_MessageData_ofFormat(v___x_88_);
return v___x_89_;
}
}
static lean_object* _init_l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__5(void){
_start:
{
lean_object* v___x_92_; lean_object* v___x_93_; 
v___x_92_ = ((lean_object*)(l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__4));
v___x_93_ = l_Lean_MessageData_ofFormat(v___x_92_);
return v___x_93_;
}
}
static lean_object* _init_l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__7(void){
_start:
{
lean_object* v___x_96_; lean_object* v___x_97_; 
v___x_96_ = ((lean_object*)(l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__6));
v___x_97_ = l_Lean_MessageData_ofFormat(v___x_96_);
return v___x_97_;
}
}
static lean_object* _init_l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__8(void){
_start:
{
lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; 
v___x_98_ = lean_obj_once(&l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__7, &l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__7_once, _init_l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__7);
v___x_99_ = lean_obj_once(&l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__5, &l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__5_once, _init_l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__5);
v___x_100_ = lean_obj_once(&l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__3, &l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__3_once, _init_l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__3);
v___x_101_ = lean_obj_once(&l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__1, &l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__1_once, _init_l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__1);
v___x_102_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_102_, 0, v___x_101_);
lean_ctor_set(v___x_102_, 1, v___x_100_);
lean_ctor_set(v___x_102_, 2, v___x_99_);
lean_ctor_set(v___x_102_, 3, v___x_98_);
return v___x_102_;
}
}
static lean_object* _init_l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData(void){
_start:
{
lean_object* v___x_103_; 
v___x_103_ = lean_obj_once(&l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__8, &l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__8_once, _init_l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData___closed__8);
return v___x_103_;
}
}
LEAN_EXPORT lean_object* l_Lean_Internal_ErrorUtils_List_toOxford___redArg(lean_object* v_inst_104_, lean_object* v_inst_105_, lean_object* v_x_106_){
_start:
{
if (lean_obj_tag(v_x_106_) == 0)
{
lean_object* v_emp_107_; 
lean_dec(v_inst_104_);
v_emp_107_ = lean_ctor_get(v_inst_105_, 0);
lean_inc(v_emp_107_);
lean_dec_ref(v_inst_105_);
return v_emp_107_;
}
else
{
lean_object* v_tail_108_; 
v_tail_108_ = lean_ctor_get(v_x_106_, 1);
if (lean_obj_tag(v_tail_108_) == 0)
{
lean_object* v_head_109_; 
lean_dec_ref(v_inst_105_);
lean_dec(v_inst_104_);
v_head_109_ = lean_ctor_get(v_x_106_, 0);
lean_inc(v_head_109_);
lean_dec_ref_known(v_x_106_, 2);
return v_head_109_;
}
else
{
lean_object* v_tail_110_; 
lean_inc_ref(v_tail_108_);
v_tail_110_ = lean_ctor_get(v_tail_108_, 1);
if (lean_obj_tag(v_tail_110_) == 0)
{
lean_object* v_head_111_; lean_object* v_head_112_; lean_object* v_and_113_; lean_object* v___x_114_; lean_object* v___x_115_; 
v_head_111_ = lean_ctor_get(v_x_106_, 0);
lean_inc(v_head_111_);
lean_dec_ref_known(v_x_106_, 2);
v_head_112_ = lean_ctor_get(v_tail_108_, 0);
lean_inc(v_head_112_);
lean_dec_ref_known(v_tail_108_, 2);
v_and_113_ = lean_ctor_get(v_inst_105_, 1);
lean_inc(v_and_113_);
lean_dec_ref(v_inst_105_);
lean_inc(v_inst_104_);
v___x_114_ = lean_apply_2(v_inst_104_, v_head_111_, v_and_113_);
v___x_115_ = lean_apply_2(v_inst_104_, v___x_114_, v_head_112_);
return v___x_115_;
}
else
{
lean_object* v_tail_116_; 
v_tail_116_ = lean_ctor_get(v_tail_110_, 1);
if (lean_obj_tag(v_tail_116_) == 0)
{
lean_object* v_head_117_; lean_object* v_head_118_; lean_object* v_head_119_; lean_object* v_comma_120_; lean_object* v_commaAnd_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; 
lean_inc_ref(v_tail_110_);
v_head_117_ = lean_ctor_get(v_x_106_, 0);
lean_inc(v_head_117_);
lean_dec_ref_known(v_x_106_, 2);
v_head_118_ = lean_ctor_get(v_tail_108_, 0);
lean_inc(v_head_118_);
lean_dec_ref_known(v_tail_108_, 2);
v_head_119_ = lean_ctor_get(v_tail_110_, 0);
lean_inc(v_head_119_);
lean_dec_ref_known(v_tail_110_, 2);
v_comma_120_ = lean_ctor_get(v_inst_105_, 2);
lean_inc(v_comma_120_);
v_commaAnd_121_ = lean_ctor_get(v_inst_105_, 3);
lean_inc(v_commaAnd_121_);
lean_dec_ref(v_inst_105_);
lean_inc_n(v_inst_104_, 3);
v___x_122_ = lean_apply_2(v_inst_104_, v_head_117_, v_comma_120_);
v___x_123_ = lean_apply_2(v_inst_104_, v___x_122_, v_head_118_);
v___x_124_ = lean_apply_2(v_inst_104_, v___x_123_, v_commaAnd_121_);
v___x_125_ = lean_apply_2(v_inst_104_, v___x_124_, v_head_119_);
return v___x_125_;
}
else
{
lean_object* v_head_126_; lean_object* v_comma_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; 
v_head_126_ = lean_ctor_get(v_x_106_, 0);
lean_inc(v_head_126_);
lean_dec_ref_known(v_x_106_, 2);
v_comma_127_ = lean_ctor_get(v_inst_105_, 2);
lean_inc_n(v_inst_104_, 2);
lean_inc(v_comma_127_);
v___x_128_ = lean_apply_2(v_inst_104_, v_head_126_, v_comma_127_);
v___x_129_ = l_Lean_Internal_ErrorUtils_List_toOxford___redArg(v_inst_104_, v_inst_105_, v_tail_108_);
v___x_130_ = lean_apply_2(v_inst_104_, v___x_128_, v___x_129_);
return v___x_130_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Internal_ErrorUtils_List_toOxford(lean_object* v_00_u03b1_131_, lean_object* v_inst_132_, lean_object* v_inst_133_, lean_object* v_x_134_){
_start:
{
lean_object* v___x_135_; 
v___x_135_ = l_Lean_Internal_ErrorUtils_List_toOxford___redArg(v_inst_132_, v_inst_133_, v_x_134_);
return v___x_135_;
}
}
LEAN_EXPORT lean_object* l_Lean_Internal_ErrorUtils_instHasPluralDefaultsString___lam__0(lean_object* v_x_137_){
_start:
{
lean_object* v___x_138_; lean_object* v___x_139_; 
v___x_138_ = ((lean_object*)(l_Lean_Internal_ErrorUtils_instHasPluralDefaultsString___lam__0___closed__0));
v___x_139_ = lean_string_append(v_x_137_, v___x_138_);
return v___x_139_;
}
}
static lean_object* _init_l_Lean_Internal_ErrorUtils_instHasPluralDefaultsMessageData___lam__0___closed__0(void){
_start:
{
lean_object* v___x_145_; lean_object* v___x_146_; 
v___x_145_ = ((lean_object*)(l_Lean_Internal_ErrorUtils_instHasPluralDefaultsString___lam__0___closed__0));
v___x_146_ = l_Lean_stringToMessageData(v___x_145_);
return v___x_146_;
}
}
LEAN_EXPORT lean_object* l_Lean_Internal_ErrorUtils_instHasPluralDefaultsMessageData___lam__0(lean_object* v_x_147_){
_start:
{
lean_object* v___x_148_; lean_object* v___x_149_; 
v___x_148_ = lean_obj_once(&l_Lean_Internal_ErrorUtils_instHasPluralDefaultsMessageData___lam__0___closed__0, &l_Lean_Internal_ErrorUtils_instHasPluralDefaultsMessageData___lam__0___closed__0_once, _init_l_Lean_Internal_ErrorUtils_instHasPluralDefaultsMessageData___lam__0___closed__0);
v___x_149_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_149_, 0, v_x_147_);
lean_ctor_set(v___x_149_, 1, v___x_148_);
return v___x_149_;
}
}
static lean_object* _init_l_Lean_Internal_ErrorUtils_instHasPluralDefaultsMessageData___closed__1(void){
_start:
{
lean_object* v___f_151_; lean_object* v___x_152_; lean_object* v___x_153_; 
v___f_151_ = ((lean_object*)(l_Lean_Internal_ErrorUtils_instHasPluralDefaultsMessageData___closed__0));
v___x_152_ = l_Lean_MessageData_nil;
v___x_153_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_153_, 0, v___x_152_);
lean_ctor_set(v___x_153_, 1, v___f_151_);
return v___x_153_;
}
}
static lean_object* _init_l_Lean_Internal_ErrorUtils_instHasPluralDefaultsMessageData(void){
_start:
{
lean_object* v___x_154_; 
v___x_154_ = lean_obj_once(&l_Lean_Internal_ErrorUtils_instHasPluralDefaultsMessageData___closed__1, &l_Lean_Internal_ErrorUtils_instHasPluralDefaultsMessageData___closed__1_once, _init_l_Lean_Internal_ErrorUtils_instHasPluralDefaultsMessageData___closed__1);
return v___x_154_;
}
}
LEAN_EXPORT lean_object* l_Lean_Internal_ErrorUtils_Nat_plural___redArg(lean_object* v_count_155_, lean_object* v_singular_156_, lean_object* v_plural_157_){
_start:
{
lean_object* v___x_158_; uint8_t v___x_159_; 
v___x_158_ = lean_unsigned_to_nat(1u);
v___x_159_ = lean_nat_dec_eq(v_count_155_, v___x_158_);
if (v___x_159_ == 0)
{
lean_inc(v_plural_157_);
return v_plural_157_;
}
else
{
lean_inc(v_singular_156_);
return v_singular_156_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Internal_ErrorUtils_Nat_plural___redArg___boxed(lean_object* v_count_160_, lean_object* v_singular_161_, lean_object* v_plural_162_){
_start:
{
lean_object* v_res_163_; 
v_res_163_ = l_Lean_Internal_ErrorUtils_Nat_plural___redArg(v_count_160_, v_singular_161_, v_plural_162_);
lean_dec(v_plural_162_);
lean_dec(v_singular_161_);
lean_dec(v_count_160_);
return v_res_163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Internal_ErrorUtils_Nat_plural(lean_object* v_00_u03b1_164_, lean_object* v_inst_165_, lean_object* v_count_166_, lean_object* v_singular_167_, lean_object* v_plural_168_){
_start:
{
lean_object* v___x_169_; 
v___x_169_ = l_Lean_Internal_ErrorUtils_Nat_plural___redArg(v_count_166_, v_singular_167_, v_plural_168_);
return v___x_169_;
}
}
LEAN_EXPORT lean_object* l_Lean_Internal_ErrorUtils_Nat_plural___boxed(lean_object* v_00_u03b1_170_, lean_object* v_inst_171_, lean_object* v_count_172_, lean_object* v_singular_173_, lean_object* v_plural_174_){
_start:
{
lean_object* v_res_175_; 
v_res_175_ = l_Lean_Internal_ErrorUtils_Nat_plural(v_00_u03b1_170_, v_inst_171_, v_count_172_, v_singular_173_, v_plural_174_);
lean_dec(v_plural_174_);
lean_dec(v_singular_173_);
lean_dec(v_count_172_);
lean_dec_ref(v_inst_171_);
return v_res_175_;
}
}
lean_object* runtime_initialize_Lean_Message(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_ErrorUtils(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Message(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData = _init_l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData();
lean_mark_persistent(l_Lean_Internal_ErrorUtils_instHasOxfordStringsMessageData);
l_Lean_Internal_ErrorUtils_instHasPluralDefaultsMessageData = _init_l_Lean_Internal_ErrorUtils_instHasPluralDefaultsMessageData();
lean_mark_persistent(l_Lean_Internal_ErrorUtils_instHasPluralDefaultsMessageData);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_ErrorUtils(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Message(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_ErrorUtils(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Message(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_ErrorUtils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_ErrorUtils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_ErrorUtils(builtin);
}
#ifdef __cplusplus
}
#endif
