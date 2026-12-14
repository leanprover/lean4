// Lean compiler output
// Module: Std.Time.Date.PlainDate
// Imports: public import Std.Time.Date.Basic import all Std.Time.Date.Unit.Month import all Std.Time.Date.Unit.Year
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
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
lean_object* lean_int_emod(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* lean_int_ediv(lean_object*, lean_object*);
lean_object* l_Std_Time_Day_instOrdOrdinal___aux__1___boxed(lean_object*, lean_object*);
lean_object* l_compareOn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Time_Month_instOrdOrdinal___aux__1___boxed(lean_object*, lean_object*);
lean_object* l_compareLex___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Time_Year_instOrdOffset___aux__1___boxed(lean_object*, lean_object*);
uint8_t l_Std_Time_Weekday_ofOrdinal(lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* lean_int_div(lean_object*, lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* l_Std_Time_Month_Ordinal_days(uint8_t, lean_object*);
lean_object* lean_int_mod(lean_object*, lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* l_Std_Time_Weekday_toOrdinal(uint8_t);
lean_object* l_Std_Time_ValidDate_ofOrdinal(uint8_t, lean_object*);
lean_object* l_Int_toNat(lean_object*);
lean_object* l_Std_Time_Day_instReprOrdinal___lam__0(lean_object*, lean_object*);
lean_object* l_Int_repr(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t l_Std_Time_Year_Offset_era(lean_object*);
lean_object* l_Std_Time_ValidDate_dayOfYear(uint8_t, lean_object*);
lean_object* l_Rat_ofInt(lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Std_Time_instReprPlainDate_repr_spec__0(lean_object*);
static const lean_string_object l_Std_Time_instReprPlainDate_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Std_Time_instReprPlainDate_repr___redArg___closed__0 = (const lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__0_value;
static const lean_string_object l_Std_Time_instReprPlainDate_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "year"};
static const lean_object* l_Std_Time_instReprPlainDate_repr___redArg___closed__1 = (const lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__1_value;
static const lean_ctor_object l_Std_Time_instReprPlainDate_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__1_value)}};
static const lean_object* l_Std_Time_instReprPlainDate_repr___redArg___closed__2 = (const lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__2_value;
static const lean_ctor_object l_Std_Time_instReprPlainDate_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__2_value)}};
static const lean_object* l_Std_Time_instReprPlainDate_repr___redArg___closed__3 = (const lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__3_value;
static const lean_string_object l_Std_Time_instReprPlainDate_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Std_Time_instReprPlainDate_repr___redArg___closed__4 = (const lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__4_value;
static const lean_ctor_object l_Std_Time_instReprPlainDate_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__4_value)}};
static const lean_object* l_Std_Time_instReprPlainDate_repr___redArg___closed__5 = (const lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__5_value;
static const lean_string_object l_Std_Time_instReprPlainDate_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "day"};
static const lean_object* l_Std_Time_instReprPlainDate_repr___redArg___closed__6 = (const lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__6_value;
static const lean_ctor_object l_Std_Time_instReprPlainDate_repr___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__6_value)}};
static const lean_object* l_Std_Time_instReprPlainDate_repr___redArg___closed__7 = (const lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__7_value;
static lean_once_cell_t l_Std_Time_instReprPlainDate_repr___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instReprPlainDate_repr___redArg___closed__8;
static const lean_string_object l_Std_Time_instReprPlainDate_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "valid"};
static const lean_object* l_Std_Time_instReprPlainDate_repr___redArg___closed__9 = (const lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__9_value;
static const lean_ctor_object l_Std_Time_instReprPlainDate_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__9_value)}};
static const lean_object* l_Std_Time_instReprPlainDate_repr___redArg___closed__10 = (const lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__10_value;
static const lean_string_object l_Std_Time_instReprPlainDate_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l_Std_Time_instReprPlainDate_repr___redArg___closed__11 = (const lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__11_value;
static const lean_ctor_object l_Std_Time_instReprPlainDate_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__11_value)}};
static const lean_object* l_Std_Time_instReprPlainDate_repr___redArg___closed__12 = (const lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__12_value;
static const lean_string_object l_Std_Time_instReprPlainDate_repr___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Std_Time_instReprPlainDate_repr___redArg___closed__13 = (const lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__13_value;
static lean_once_cell_t l_Std_Time_instReprPlainDate_repr___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instReprPlainDate_repr___redArg___closed__14;
static lean_once_cell_t l_Std_Time_instReprPlainDate_repr___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instReprPlainDate_repr___redArg___closed__15;
static const lean_ctor_object l_Std_Time_instReprPlainDate_repr___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__0_value)}};
static const lean_object* l_Std_Time_instReprPlainDate_repr___redArg___closed__16 = (const lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__16_value;
static const lean_ctor_object l_Std_Time_instReprPlainDate_repr___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__13_value)}};
static const lean_object* l_Std_Time_instReprPlainDate_repr___redArg___closed__17 = (const lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__17_value;
static const lean_ctor_object l_Std_Time_instReprPlainDate_repr___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__3_value),((lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__5_value)}};
static const lean_object* l_Std_Time_instReprPlainDate_repr___redArg___closed__18 = (const lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__18_value;
static lean_once_cell_t l_Std_Time_instReprPlainDate_repr___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instReprPlainDate_repr___redArg___closed__19;
static const lean_string_object l_Std_Time_instReprPlainDate_repr___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Std_Time_instReprPlainDate_repr___redArg___closed__20 = (const lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__20_value;
static const lean_ctor_object l_Std_Time_instReprPlainDate_repr___redArg___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__20_value)}};
static const lean_object* l_Std_Time_instReprPlainDate_repr___redArg___closed__21 = (const lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__21_value;
static const lean_string_object l_Std_Time_instReprPlainDate_repr___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "month"};
static const lean_object* l_Std_Time_instReprPlainDate_repr___redArg___closed__22 = (const lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__22_value;
static const lean_ctor_object l_Std_Time_instReprPlainDate_repr___redArg___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__22_value)}};
static const lean_object* l_Std_Time_instReprPlainDate_repr___redArg___closed__23 = (const lean_object*)&l_Std_Time_instReprPlainDate_repr___redArg___closed__23_value;
static lean_once_cell_t l_Std_Time_instReprPlainDate_repr___redArg___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instReprPlainDate_repr___redArg___closed__24;
static lean_once_cell_t l_Std_Time_instReprPlainDate_repr___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instReprPlainDate_repr___redArg___closed__25;
LEAN_EXPORT lean_object* l_Std_Time_instReprPlainDate_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instReprPlainDate_repr___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instReprPlainDate_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instReprPlainDate_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Time_instReprPlainDate___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_instReprPlainDate_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_instReprPlainDate___closed__0 = (const lean_object*)&l_Std_Time_instReprPlainDate___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Time_instReprPlainDate = (const lean_object*)&l_Std_Time_instReprPlainDate___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Time_instDecidableEqPlainDate_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instDecidableEqPlainDate_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Time_instDecidableEqPlainDate(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instDecidableEqPlainDate___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Std_Time_instInhabitedPlainDate___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instInhabitedPlainDate___closed__0;
static lean_once_cell_t l_Std_Time_instInhabitedPlainDate___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instInhabitedPlainDate___closed__1;
static lean_once_cell_t l_Std_Time_instInhabitedPlainDate___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instInhabitedPlainDate___closed__2;
static lean_once_cell_t l_Std_Time_instInhabitedPlainDate___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instInhabitedPlainDate___closed__3;
static lean_once_cell_t l_Std_Time_instInhabitedPlainDate___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instInhabitedPlainDate___closed__4;
static lean_once_cell_t l_Std_Time_instInhabitedPlainDate___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instInhabitedPlainDate___closed__5;
static lean_once_cell_t l_Std_Time_instInhabitedPlainDate___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instInhabitedPlainDate___closed__6;
static lean_once_cell_t l_Std_Time_instInhabitedPlainDate___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instInhabitedPlainDate___closed__7;
static lean_once_cell_t l_Std_Time_instInhabitedPlainDate___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instInhabitedPlainDate___closed__8;
static lean_once_cell_t l_Std_Time_instInhabitedPlainDate___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instInhabitedPlainDate___closed__9;
static lean_once_cell_t l_Std_Time_instInhabitedPlainDate___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instInhabitedPlainDate___closed__10;
static lean_once_cell_t l_Std_Time_instInhabitedPlainDate___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instInhabitedPlainDate___closed__11;
static lean_once_cell_t l_Std_Time_instInhabitedPlainDate___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instInhabitedPlainDate___closed__12;
static lean_once_cell_t l_Std_Time_instInhabitedPlainDate___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instInhabitedPlainDate___closed__13;
static lean_once_cell_t l_Std_Time_instInhabitedPlainDate___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instInhabitedPlainDate___closed__14;
static lean_once_cell_t l_Std_Time_instInhabitedPlainDate___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instInhabitedPlainDate___closed__15;
static lean_once_cell_t l_Std_Time_instInhabitedPlainDate___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instInhabitedPlainDate___closed__16;
static lean_once_cell_t l_Std_Time_instInhabitedPlainDate___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instInhabitedPlainDate___closed__17;
static lean_once_cell_t l_Std_Time_instInhabitedPlainDate___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instInhabitedPlainDate___closed__18;
LEAN_EXPORT lean_object* l_Std_Time_instInhabitedPlainDate;
LEAN_EXPORT lean_object* l_Std_Time_instOrdPlainDate___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instOrdPlainDate___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instOrdPlainDate___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instOrdPlainDate___lam__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instOrdPlainDate___lam__2(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instOrdPlainDate___lam__2___boxed(lean_object*);
static const lean_closure_object l_Std_Time_instOrdPlainDate___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_instOrdPlainDate___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_instOrdPlainDate___closed__0 = (const lean_object*)&l_Std_Time_instOrdPlainDate___closed__0_value;
static const lean_closure_object l_Std_Time_instOrdPlainDate___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_instOrdPlainDate___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_instOrdPlainDate___closed__1 = (const lean_object*)&l_Std_Time_instOrdPlainDate___closed__1_value;
static const lean_closure_object l_Std_Time_instOrdPlainDate___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_instOrdPlainDate___lam__2___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_instOrdPlainDate___closed__2 = (const lean_object*)&l_Std_Time_instOrdPlainDate___closed__2_value;
static const lean_closure_object l_Std_Time_instOrdPlainDate___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_Year_instOrdOffset___aux__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_instOrdPlainDate___closed__3 = (const lean_object*)&l_Std_Time_instOrdPlainDate___closed__3_value;
static const lean_closure_object l_Std_Time_instOrdPlainDate___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_Month_instOrdOrdinal___aux__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_instOrdPlainDate___closed__4 = (const lean_object*)&l_Std_Time_instOrdPlainDate___closed__4_value;
static const lean_closure_object l_Std_Time_instOrdPlainDate___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_Day_instOrdOrdinal___aux__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_instOrdPlainDate___closed__5 = (const lean_object*)&l_Std_Time_instOrdPlainDate___closed__5_value;
static const lean_closure_object l_Std_Time_instOrdPlainDate___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_compareOn___boxed, .m_arity = 6, .m_num_fixed = 4, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Time_instOrdPlainDate___closed__3_value),((lean_object*)&l_Std_Time_instOrdPlainDate___closed__0_value)} };
static const lean_object* l_Std_Time_instOrdPlainDate___closed__6 = (const lean_object*)&l_Std_Time_instOrdPlainDate___closed__6_value;
static const lean_closure_object l_Std_Time_instOrdPlainDate___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_compareOn___boxed, .m_arity = 6, .m_num_fixed = 4, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Time_instOrdPlainDate___closed__4_value),((lean_object*)&l_Std_Time_instOrdPlainDate___closed__1_value)} };
static const lean_object* l_Std_Time_instOrdPlainDate___closed__7 = (const lean_object*)&l_Std_Time_instOrdPlainDate___closed__7_value;
static const lean_closure_object l_Std_Time_instOrdPlainDate___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_compareOn___boxed, .m_arity = 6, .m_num_fixed = 4, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Time_instOrdPlainDate___closed__5_value),((lean_object*)&l_Std_Time_instOrdPlainDate___closed__2_value)} };
static const lean_object* l_Std_Time_instOrdPlainDate___closed__8 = (const lean_object*)&l_Std_Time_instOrdPlainDate___closed__8_value;
static const lean_closure_object l_Std_Time_instOrdPlainDate___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_compareLex___boxed, .m_arity = 6, .m_num_fixed = 4, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Time_instOrdPlainDate___closed__7_value),((lean_object*)&l_Std_Time_instOrdPlainDate___closed__8_value)} };
static const lean_object* l_Std_Time_instOrdPlainDate___closed__9 = (const lean_object*)&l_Std_Time_instOrdPlainDate___closed__9_value;
static const lean_closure_object l_Std_Time_instOrdPlainDate___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_compareLex___boxed, .m_arity = 6, .m_num_fixed = 4, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Time_instOrdPlainDate___closed__6_value),((lean_object*)&l_Std_Time_instOrdPlainDate___closed__9_value)} };
static const lean_object* l_Std_Time_instOrdPlainDate___closed__10 = (const lean_object*)&l_Std_Time_instOrdPlainDate___closed__10_value;
LEAN_EXPORT const lean_object* l_Std_Time_instOrdPlainDate = (const lean_object*)&l_Std_Time_instOrdPlainDate___closed__10_value;
static lean_once_cell_t l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0;
static lean_once_cell_t l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1;
static lean_once_cell_t l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2;
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_ofYearMonthDayClip(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Std_Time_PlainDate_instInhabited___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_instInhabited___closed__0;
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_instInhabited;
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_ofYearMonthDay_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_ofYearOrdinal(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_ofYearOrdinal___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Std_Time_PlainDate_ofEpochDay___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_ofEpochDay___closed__0;
static lean_once_cell_t l_Std_Time_PlainDate_ofEpochDay___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_ofEpochDay___closed__1;
static lean_once_cell_t l_Std_Time_PlainDate_ofEpochDay___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_ofEpochDay___closed__2;
static lean_once_cell_t l_Std_Time_PlainDate_ofEpochDay___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_ofEpochDay___closed__3;
static lean_once_cell_t l_Std_Time_PlainDate_ofEpochDay___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_ofEpochDay___closed__4;
static lean_once_cell_t l_Std_Time_PlainDate_ofEpochDay___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_ofEpochDay___closed__5;
static lean_once_cell_t l_Std_Time_PlainDate_ofEpochDay___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_ofEpochDay___closed__6;
static lean_once_cell_t l_Std_Time_PlainDate_ofEpochDay___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_ofEpochDay___closed__7;
static lean_once_cell_t l_Std_Time_PlainDate_ofEpochDay___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_ofEpochDay___closed__8;
static lean_once_cell_t l_Std_Time_PlainDate_ofEpochDay___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_ofEpochDay___closed__9;
static lean_once_cell_t l_Std_Time_PlainDate_ofEpochDay___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_ofEpochDay___closed__10;
static lean_once_cell_t l_Std_Time_PlainDate_ofEpochDay___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_ofEpochDay___closed__11;
static lean_once_cell_t l_Std_Time_PlainDate_ofEpochDay___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_ofEpochDay___closed__12;
static lean_once_cell_t l_Std_Time_PlainDate_ofEpochDay___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_ofEpochDay___closed__13;
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_ofEpochDay(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_ofEpochDay___boxed(lean_object*);
static lean_once_cell_t l_Std_Time_PlainDate_alignedWeekOfMonth___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_alignedWeekOfMonth___closed__0;
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_alignedWeekOfMonth(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_alignedWeekOfMonth___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_quarter(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_quarter___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_dayOfYear(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_dayOfYear___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Time_PlainDate_era(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_era___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Time_PlainDate_inLeapYear(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_inLeapYear___boxed(lean_object*);
static lean_once_cell_t l_Std_Time_PlainDate_toEpochDay___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_toEpochDay___closed__0;
static lean_once_cell_t l_Std_Time_PlainDate_toEpochDay___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_toEpochDay___closed__1;
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_toEpochDay(lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Std_Time_PlainDate_toEpochDay_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_addDays(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_addDays___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_subDays(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_subDays___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_addWeeks(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_addWeeks___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_subWeeks(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_subWeeks___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_addMonthsClip(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_addMonthsClip___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_subMonthsClip(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_subMonthsClip___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Std_Time_PlainDate_rollOver___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_rollOver___closed__0;
static lean_once_cell_t l_Std_Time_PlainDate_rollOver___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_rollOver___closed__1;
static lean_once_cell_t l_Std_Time_PlainDate_rollOver___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_rollOver___closed__2;
static lean_once_cell_t l_Std_Time_PlainDate_rollOver___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_rollOver___closed__3;
static lean_once_cell_t l_Std_Time_PlainDate_rollOver___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_rollOver___closed__4;
static lean_once_cell_t l_Std_Time_PlainDate_rollOver___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_rollOver___closed__5;
static lean_once_cell_t l_Std_Time_PlainDate_rollOver___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_rollOver___closed__6;
static lean_once_cell_t l_Std_Time_PlainDate_rollOver___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_rollOver___closed__7;
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_rollOver(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_rollOver___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_withYearClip(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_withYearRollOver(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_addMonthsRollOver(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_addMonthsRollOver___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_subMonthsRollOver(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_subMonthsRollOver___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_addYearsRollOver(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_addYearsRollOver___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_subYearsRollOver(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_subYearsRollOver___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_addYearsClip(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_addYearsClip___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_subYearsClip(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_subYearsClip___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_withDaysClip(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_withDaysRollOver(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_withDaysRollOver___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_withMonthClip(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_withMonthRollOver(lean_object*, lean_object*);
static lean_once_cell_t l_Std_Time_PlainDate_weekday___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_weekday___closed__0;
static lean_once_cell_t l_Std_Time_PlainDate_weekday___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_weekday___closed__1;
static lean_once_cell_t l_Std_Time_PlainDate_weekday___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_weekday___closed__2;
static lean_once_cell_t l_Std_Time_PlainDate_weekday___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_weekday___closed__3;
LEAN_EXPORT uint8_t l_Std_Time_PlainDate_weekday(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_weekday___boxed(lean_object*);
static lean_once_cell_t l_Std_Time_PlainDate_weekOfMonth___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_weekOfMonth___closed__0;
static lean_once_cell_t l_Std_Time_PlainDate_weekOfMonth___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_weekOfMonth___closed__1;
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_weekOfMonth(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_weekOfMonth___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_withWeekday(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_withWeekday___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Date_PlainDate_0__Std_Time_PlainDate_localizedDayOfWeek(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Time_Date_PlainDate_0__Std_Time_PlainDate_localizedDayOfWeek___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Std_Time_PlainDate_startOfWeekBasedYear___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_startOfWeekBasedYear___closed__0;
static lean_once_cell_t l_Std_Time_PlainDate_startOfWeekBasedYear___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_startOfWeekBasedYear___closed__1;
static lean_once_cell_t l_Std_Time_PlainDate_startOfWeekBasedYear___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_startOfWeekBasedYear___closed__2;
static lean_once_cell_t l_Std_Time_PlainDate_startOfWeekBasedYear___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_startOfWeekBasedYear___closed__3;
static lean_once_cell_t l_Std_Time_PlainDate_startOfWeekBasedYear___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_startOfWeekBasedYear___closed__4;
static lean_once_cell_t l_Std_Time_PlainDate_startOfWeekBasedYear___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_startOfWeekBasedYear___closed__5;
static lean_once_cell_t l_Std_Time_PlainDate_startOfWeekBasedYear___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_startOfWeekBasedYear___closed__6;
static lean_once_cell_t l_Std_Time_PlainDate_startOfWeekBasedYear___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_startOfWeekBasedYear___closed__7;
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_startOfWeekBasedYear(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_startOfWeekBasedYear___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Std_Time_PlainDate_weekOfYear___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_weekOfYear___closed__0;
static lean_once_cell_t l_Std_Time_PlainDate_weekOfYear___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_weekOfYear___closed__1;
static lean_once_cell_t l_Std_Time_PlainDate_weekOfYear___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_weekOfYear___closed__2;
static lean_once_cell_t l_Std_Time_PlainDate_weekOfYear___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_weekOfYear___closed__3;
static lean_once_cell_t l_Std_Time_PlainDate_weekOfYear___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_weekOfYear___closed__4;
static lean_once_cell_t l_Std_Time_PlainDate_weekOfYear___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_weekOfYear___closed__5;
static lean_once_cell_t l_Std_Time_PlainDate_weekOfYear___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_weekOfYear___closed__6;
static lean_once_cell_t l_Std_Time_PlainDate_weekOfYear___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_weekOfYear___closed__7;
static lean_once_cell_t l_Std_Time_PlainDate_weekOfYear___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_weekOfYear___closed__8;
static lean_once_cell_t l_Std_Time_PlainDate_weekOfYear___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_weekOfYear___closed__9;
static lean_once_cell_t l_Std_Time_PlainDate_weekOfYear___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDate_weekOfYear___closed__10;
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_weekOfYear(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_weekOfYear___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_weekYear(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_weekYear___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Time_PlainDate_instHAddOffset___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_PlainDate_addDays___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_PlainDate_instHAddOffset___closed__0 = (const lean_object*)&l_Std_Time_PlainDate_instHAddOffset___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Time_PlainDate_instHAddOffset = (const lean_object*)&l_Std_Time_PlainDate_instHAddOffset___closed__0_value;
static const lean_closure_object l_Std_Time_PlainDate_instHSubOffset___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_PlainDate_subDays___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_PlainDate_instHSubOffset___closed__0 = (const lean_object*)&l_Std_Time_PlainDate_instHSubOffset___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Time_PlainDate_instHSubOffset = (const lean_object*)&l_Std_Time_PlainDate_instHSubOffset___closed__0_value;
static const lean_closure_object l_Std_Time_PlainDate_instHAddOffset__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_PlainDate_addWeeks___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_PlainDate_instHAddOffset__1___closed__0 = (const lean_object*)&l_Std_Time_PlainDate_instHAddOffset__1___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Time_PlainDate_instHAddOffset__1 = (const lean_object*)&l_Std_Time_PlainDate_instHAddOffset__1___closed__0_value;
static const lean_closure_object l_Std_Time_PlainDate_instHSubOffset__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_PlainDate_subWeeks___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_PlainDate_instHSubOffset__1___closed__0 = (const lean_object*)&l_Std_Time_PlainDate_instHSubOffset__1___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Time_PlainDate_instHSubOffset__1 = (const lean_object*)&l_Std_Time_PlainDate_instHSubOffset__1___closed__0_value;
LEAN_EXPORT lean_object* l_Nat_cast___at___00Std_Time_instReprPlainDate_repr_spec__0(lean_object* v_a_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_nat_to_int(v_a_1_);
return v___x_2_;
}
}
static lean_object* _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__8(void){
_start:
{
lean_object* v___x_16_; lean_object* v___x_17_; 
v___x_16_ = lean_unsigned_to_nat(7u);
v___x_17_ = lean_nat_to_int(v___x_16_);
return v___x_17_;
}
}
static lean_object* _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__14(void){
_start:
{
lean_object* v___x_25_; lean_object* v___x_26_; 
v___x_25_ = ((lean_object*)(l_Std_Time_instReprPlainDate_repr___redArg___closed__0));
v___x_26_ = lean_string_length(v___x_25_);
return v___x_26_;
}
}
static lean_object* _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__15(void){
_start:
{
lean_object* v___x_27_; lean_object* v___x_28_; 
v___x_27_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__14, &l_Std_Time_instReprPlainDate_repr___redArg___closed__14_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__14);
v___x_28_ = lean_nat_to_int(v___x_27_);
return v___x_28_;
}
}
static lean_object* _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__19(void){
_start:
{
lean_object* v___x_36_; lean_object* v___x_37_; 
v___x_36_ = lean_unsigned_to_nat(8u);
v___x_37_ = lean_nat_to_int(v___x_36_);
return v___x_37_;
}
}
static lean_object* _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__24(void){
_start:
{
lean_object* v___x_44_; lean_object* v___x_45_; 
v___x_44_ = lean_unsigned_to_nat(9u);
v___x_45_ = lean_nat_to_int(v___x_44_);
return v___x_45_;
}
}
static lean_object* _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__25(void){
_start:
{
lean_object* v___x_46_; lean_object* v___x_47_; 
v___x_46_ = lean_unsigned_to_nat(0u);
v___x_47_ = lean_nat_to_int(v___x_46_);
return v___x_47_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprPlainDate_repr___redArg(lean_object* v_x_48_){
_start:
{
lean_object* v_year_49_; lean_object* v_month_50_; lean_object* v_day_51_; lean_object* v___x_52_; lean_object* v___y_54_; uint8_t v___y_55_; lean_object* v___y_56_; lean_object* v___y_57_; lean_object* v___y_58_; lean_object* v___y_59_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___y_91_; lean_object* v___x_112_; lean_object* v___x_113_; uint8_t v___x_114_; 
v_year_49_ = lean_ctor_get(v_x_48_, 0);
v_month_50_ = lean_ctor_get(v_x_48_, 1);
v_day_51_ = lean_ctor_get(v_x_48_, 2);
v___x_52_ = ((lean_object*)(l_Std_Time_instReprPlainDate_repr___redArg___closed__5));
v___x_88_ = ((lean_object*)(l_Std_Time_instReprPlainDate_repr___redArg___closed__18));
v___x_89_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__19, &l_Std_Time_instReprPlainDate_repr___redArg___closed__19_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__19);
v___x_112_ = lean_unsigned_to_nat(0u);
v___x_113_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__25, &l_Std_Time_instReprPlainDate_repr___redArg___closed__25_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__25);
v___x_114_ = lean_int_dec_lt(v_year_49_, v___x_113_);
if (v___x_114_ == 0)
{
lean_object* v___x_115_; lean_object* v___x_116_; 
v___x_115_ = l_Int_repr(v_year_49_);
v___x_116_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_116_, 0, v___x_115_);
v___y_91_ = v___x_116_;
goto v___jp_90_;
}
else
{
lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; 
v___x_117_ = l_Int_repr(v_year_49_);
v___x_118_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_118_, 0, v___x_117_);
v___x_119_ = l_Repr_addAppParen(v___x_118_, v___x_112_);
v___y_91_ = v___x_119_;
goto v___jp_90_;
}
v___jp_53_:
{
lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; 
lean_inc(v___y_56_);
v___x_60_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_60_, 0, v___y_56_);
lean_ctor_set(v___x_60_, 1, v___y_59_);
v___x_61_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_61_, 0, v___x_60_);
lean_ctor_set_uint8(v___x_61_, sizeof(void*)*1, v___y_55_);
v___x_62_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_62_, 0, v___y_57_);
lean_ctor_set(v___x_62_, 1, v___x_61_);
lean_inc_n(v___y_58_, 2);
v___x_63_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_63_, 0, v___x_62_);
lean_ctor_set(v___x_63_, 1, v___y_58_);
lean_inc_n(v___y_54_, 2);
v___x_64_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_64_, 0, v___x_63_);
lean_ctor_set(v___x_64_, 1, v___y_54_);
v___x_65_ = ((lean_object*)(l_Std_Time_instReprPlainDate_repr___redArg___closed__7));
v___x_66_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_66_, 0, v___x_64_);
lean_ctor_set(v___x_66_, 1, v___x_65_);
v___x_67_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_67_, 0, v___x_66_);
lean_ctor_set(v___x_67_, 1, v___x_52_);
v___x_68_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__8, &l_Std_Time_instReprPlainDate_repr___redArg___closed__8_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__8);
v___x_69_ = lean_unsigned_to_nat(0u);
v___x_70_ = l_Std_Time_Day_instReprOrdinal___lam__0(v_day_51_, v___x_69_);
v___x_71_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_71_, 0, v___x_68_);
lean_ctor_set(v___x_71_, 1, v___x_70_);
v___x_72_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_72_, 0, v___x_71_);
lean_ctor_set_uint8(v___x_72_, sizeof(void*)*1, v___y_55_);
v___x_73_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_73_, 0, v___x_67_);
lean_ctor_set(v___x_73_, 1, v___x_72_);
v___x_74_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_74_, 0, v___x_73_);
lean_ctor_set(v___x_74_, 1, v___y_58_);
v___x_75_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_75_, 0, v___x_74_);
lean_ctor_set(v___x_75_, 1, v___y_54_);
v___x_76_ = ((lean_object*)(l_Std_Time_instReprPlainDate_repr___redArg___closed__10));
v___x_77_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_77_, 0, v___x_75_);
lean_ctor_set(v___x_77_, 1, v___x_76_);
v___x_78_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_78_, 0, v___x_77_);
lean_ctor_set(v___x_78_, 1, v___x_52_);
v___x_79_ = ((lean_object*)(l_Std_Time_instReprPlainDate_repr___redArg___closed__12));
v___x_80_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_80_, 0, v___x_78_);
lean_ctor_set(v___x_80_, 1, v___x_79_);
v___x_81_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__15, &l_Std_Time_instReprPlainDate_repr___redArg___closed__15_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__15);
v___x_82_ = ((lean_object*)(l_Std_Time_instReprPlainDate_repr___redArg___closed__16));
v___x_83_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_83_, 0, v___x_82_);
lean_ctor_set(v___x_83_, 1, v___x_80_);
v___x_84_ = ((lean_object*)(l_Std_Time_instReprPlainDate_repr___redArg___closed__17));
v___x_85_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_85_, 0, v___x_83_);
lean_ctor_set(v___x_85_, 1, v___x_84_);
v___x_86_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_86_, 0, v___x_81_);
lean_ctor_set(v___x_86_, 1, v___x_85_);
v___x_87_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_87_, 0, v___x_86_);
lean_ctor_set_uint8(v___x_87_, sizeof(void*)*1, v___y_55_);
return v___x_87_;
}
v___jp_90_:
{
lean_object* v___x_92_; uint8_t v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; uint8_t v___x_106_; 
v___x_92_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_92_, 0, v___x_89_);
lean_ctor_set(v___x_92_, 1, v___y_91_);
v___x_93_ = 0;
v___x_94_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_94_, 0, v___x_92_);
lean_ctor_set_uint8(v___x_94_, sizeof(void*)*1, v___x_93_);
v___x_95_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_95_, 0, v___x_88_);
lean_ctor_set(v___x_95_, 1, v___x_94_);
v___x_96_ = ((lean_object*)(l_Std_Time_instReprPlainDate_repr___redArg___closed__21));
v___x_97_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_97_, 0, v___x_95_);
lean_ctor_set(v___x_97_, 1, v___x_96_);
v___x_98_ = lean_box(1);
v___x_99_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_99_, 0, v___x_97_);
lean_ctor_set(v___x_99_, 1, v___x_98_);
v___x_100_ = ((lean_object*)(l_Std_Time_instReprPlainDate_repr___redArg___closed__23));
v___x_101_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_101_, 0, v___x_99_);
lean_ctor_set(v___x_101_, 1, v___x_100_);
v___x_102_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_102_, 0, v___x_101_);
lean_ctor_set(v___x_102_, 1, v___x_52_);
v___x_103_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__24, &l_Std_Time_instReprPlainDate_repr___redArg___closed__24_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__24);
v___x_104_ = lean_unsigned_to_nat(0u);
v___x_105_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__25, &l_Std_Time_instReprPlainDate_repr___redArg___closed__25_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__25);
v___x_106_ = lean_int_dec_lt(v_month_50_, v___x_105_);
if (v___x_106_ == 0)
{
lean_object* v___x_107_; lean_object* v___x_108_; 
v___x_107_ = l_Int_repr(v_month_50_);
v___x_108_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_108_, 0, v___x_107_);
v___y_54_ = v___x_98_;
v___y_55_ = v___x_93_;
v___y_56_ = v___x_103_;
v___y_57_ = v___x_102_;
v___y_58_ = v___x_96_;
v___y_59_ = v___x_108_;
goto v___jp_53_;
}
else
{
lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_109_ = l_Int_repr(v_month_50_);
v___x_110_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_110_, 0, v___x_109_);
v___x_111_ = l_Repr_addAppParen(v___x_110_, v___x_104_);
v___y_54_ = v___x_98_;
v___y_55_ = v___x_93_;
v___y_56_ = v___x_103_;
v___y_57_ = v___x_102_;
v___y_58_ = v___x_96_;
v___y_59_ = v___x_111_;
goto v___jp_53_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprPlainDate_repr___redArg___boxed(lean_object* v_x_120_){
_start:
{
lean_object* v_res_121_; 
v_res_121_ = l_Std_Time_instReprPlainDate_repr___redArg(v_x_120_);
lean_dec_ref(v_x_120_);
return v_res_121_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprPlainDate_repr(lean_object* v_x_122_, lean_object* v_prec_123_){
_start:
{
lean_object* v___x_124_; 
v___x_124_ = l_Std_Time_instReprPlainDate_repr___redArg(v_x_122_);
return v___x_124_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprPlainDate_repr___boxed(lean_object* v_x_125_, lean_object* v_prec_126_){
_start:
{
lean_object* v_res_127_; 
v_res_127_ = l_Std_Time_instReprPlainDate_repr(v_x_125_, v_prec_126_);
lean_dec(v_prec_126_);
lean_dec_ref(v_x_125_);
return v_res_127_;
}
}
LEAN_EXPORT uint8_t l_Std_Time_instDecidableEqPlainDate_decEq(lean_object* v_x_130_, lean_object* v_x_131_){
_start:
{
lean_object* v_year_132_; lean_object* v_month_133_; lean_object* v_day_134_; lean_object* v_year_135_; lean_object* v_month_136_; lean_object* v_day_137_; uint8_t v___x_138_; 
v_year_132_ = lean_ctor_get(v_x_130_, 0);
v_month_133_ = lean_ctor_get(v_x_130_, 1);
v_day_134_ = lean_ctor_get(v_x_130_, 2);
v_year_135_ = lean_ctor_get(v_x_131_, 0);
v_month_136_ = lean_ctor_get(v_x_131_, 1);
v_day_137_ = lean_ctor_get(v_x_131_, 2);
v___x_138_ = lean_int_dec_eq(v_year_132_, v_year_135_);
if (v___x_138_ == 0)
{
return v___x_138_;
}
else
{
uint8_t v___x_139_; 
v___x_139_ = lean_int_dec_eq(v_month_133_, v_month_136_);
if (v___x_139_ == 0)
{
return v___x_139_;
}
else
{
uint8_t v___x_140_; 
v___x_140_ = lean_int_dec_eq(v_day_134_, v_day_137_);
return v___x_140_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_instDecidableEqPlainDate_decEq___boxed(lean_object* v_x_141_, lean_object* v_x_142_){
_start:
{
uint8_t v_res_143_; lean_object* v_r_144_; 
v_res_143_ = l_Std_Time_instDecidableEqPlainDate_decEq(v_x_141_, v_x_142_);
lean_dec_ref(v_x_142_);
lean_dec_ref(v_x_141_);
v_r_144_ = lean_box(v_res_143_);
return v_r_144_;
}
}
LEAN_EXPORT uint8_t l_Std_Time_instDecidableEqPlainDate(lean_object* v_x_145_, lean_object* v_x_146_){
_start:
{
uint8_t v___x_147_; 
v___x_147_ = l_Std_Time_instDecidableEqPlainDate_decEq(v_x_145_, v_x_146_);
return v___x_147_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instDecidableEqPlainDate___boxed(lean_object* v_x_148_, lean_object* v_x_149_){
_start:
{
uint8_t v_res_150_; lean_object* v_r_151_; 
v_res_150_ = l_Std_Time_instDecidableEqPlainDate(v_x_148_, v_x_149_);
lean_dec_ref(v_x_149_);
lean_dec_ref(v_x_148_);
v_r_151_ = lean_box(v_res_150_);
return v_r_151_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedPlainDate___closed__0(void){
_start:
{
lean_object* v___x_152_; lean_object* v___x_153_; 
v___x_152_ = lean_unsigned_to_nat(1u);
v___x_153_ = lean_nat_to_int(v___x_152_);
return v___x_153_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedPlainDate___closed__1(void){
_start:
{
lean_object* v___x_154_; lean_object* v___x_155_; 
v___x_154_ = lean_unsigned_to_nat(11u);
v___x_155_ = lean_nat_to_int(v___x_154_);
return v___x_155_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedPlainDate___closed__2(void){
_start:
{
lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; 
v___x_156_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__1, &l_Std_Time_instInhabitedPlainDate___closed__1_once, _init_l_Std_Time_instInhabitedPlainDate___closed__1);
v___x_157_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_158_ = lean_int_add(v___x_157_, v___x_156_);
return v___x_158_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedPlainDate___closed__3(void){
_start:
{
lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; 
v___x_159_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_160_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__2, &l_Std_Time_instInhabitedPlainDate___closed__2_once, _init_l_Std_Time_instInhabitedPlainDate___closed__2);
v___x_161_ = lean_int_sub(v___x_160_, v___x_159_);
return v___x_161_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedPlainDate___closed__4(void){
_start:
{
lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v_range_164_; 
v___x_162_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_163_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__3, &l_Std_Time_instInhabitedPlainDate___closed__3_once, _init_l_Std_Time_instInhabitedPlainDate___closed__3);
v_range_164_ = lean_int_add(v___x_163_, v___x_162_);
return v_range_164_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedPlainDate___closed__5(void){
_start:
{
lean_object* v___x_165_; lean_object* v___x_166_; 
v___x_165_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_166_ = lean_int_sub(v___x_165_, v___x_165_);
return v___x_166_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedPlainDate___closed__6(void){
_start:
{
lean_object* v_range_167_; lean_object* v___x_168_; lean_object* v___x_169_; 
v_range_167_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__4, &l_Std_Time_instInhabitedPlainDate___closed__4_once, _init_l_Std_Time_instInhabitedPlainDate___closed__4);
v___x_168_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__5, &l_Std_Time_instInhabitedPlainDate___closed__5_once, _init_l_Std_Time_instInhabitedPlainDate___closed__5);
v___x_169_ = lean_int_emod(v___x_168_, v_range_167_);
return v___x_169_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedPlainDate___closed__7(void){
_start:
{
lean_object* v_range_170_; lean_object* v___x_171_; lean_object* v___x_172_; 
v_range_170_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__4, &l_Std_Time_instInhabitedPlainDate___closed__4_once, _init_l_Std_Time_instInhabitedPlainDate___closed__4);
v___x_171_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__6, &l_Std_Time_instInhabitedPlainDate___closed__6_once, _init_l_Std_Time_instInhabitedPlainDate___closed__6);
v___x_172_ = lean_int_add(v___x_171_, v_range_170_);
return v___x_172_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedPlainDate___closed__8(void){
_start:
{
lean_object* v_range_173_; lean_object* v___x_174_; lean_object* v___x_175_; 
v_range_173_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__4, &l_Std_Time_instInhabitedPlainDate___closed__4_once, _init_l_Std_Time_instInhabitedPlainDate___closed__4);
v___x_174_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__7, &l_Std_Time_instInhabitedPlainDate___closed__7_once, _init_l_Std_Time_instInhabitedPlainDate___closed__7);
v___x_175_ = lean_int_emod(v___x_174_, v_range_173_);
return v___x_175_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedPlainDate___closed__9(void){
_start:
{
lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; 
v___x_176_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_177_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__8, &l_Std_Time_instInhabitedPlainDate___closed__8_once, _init_l_Std_Time_instInhabitedPlainDate___closed__8);
v___x_178_ = lean_int_add(v___x_177_, v___x_176_);
return v___x_178_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedPlainDate___closed__10(void){
_start:
{
lean_object* v___x_179_; lean_object* v___x_180_; 
v___x_179_ = lean_unsigned_to_nat(30u);
v___x_180_ = lean_nat_to_int(v___x_179_);
return v___x_180_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedPlainDate___closed__11(void){
_start:
{
lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; 
v___x_181_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__10, &l_Std_Time_instInhabitedPlainDate___closed__10_once, _init_l_Std_Time_instInhabitedPlainDate___closed__10);
v___x_182_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_183_ = lean_int_add(v___x_182_, v___x_181_);
return v___x_183_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedPlainDate___closed__12(void){
_start:
{
lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; 
v___x_184_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_185_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__11, &l_Std_Time_instInhabitedPlainDate___closed__11_once, _init_l_Std_Time_instInhabitedPlainDate___closed__11);
v___x_186_ = lean_int_sub(v___x_185_, v___x_184_);
return v___x_186_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedPlainDate___closed__13(void){
_start:
{
lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v_range_189_; 
v___x_187_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_188_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__12, &l_Std_Time_instInhabitedPlainDate___closed__12_once, _init_l_Std_Time_instInhabitedPlainDate___closed__12);
v_range_189_ = lean_int_add(v___x_188_, v___x_187_);
return v_range_189_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedPlainDate___closed__14(void){
_start:
{
lean_object* v_range_190_; lean_object* v___x_191_; lean_object* v___x_192_; 
v_range_190_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__13, &l_Std_Time_instInhabitedPlainDate___closed__13_once, _init_l_Std_Time_instInhabitedPlainDate___closed__13);
v___x_191_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__5, &l_Std_Time_instInhabitedPlainDate___closed__5_once, _init_l_Std_Time_instInhabitedPlainDate___closed__5);
v___x_192_ = lean_int_emod(v___x_191_, v_range_190_);
return v___x_192_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedPlainDate___closed__15(void){
_start:
{
lean_object* v_range_193_; lean_object* v___x_194_; lean_object* v___x_195_; 
v_range_193_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__13, &l_Std_Time_instInhabitedPlainDate___closed__13_once, _init_l_Std_Time_instInhabitedPlainDate___closed__13);
v___x_194_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__14, &l_Std_Time_instInhabitedPlainDate___closed__14_once, _init_l_Std_Time_instInhabitedPlainDate___closed__14);
v___x_195_ = lean_int_add(v___x_194_, v_range_193_);
return v___x_195_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedPlainDate___closed__16(void){
_start:
{
lean_object* v_range_196_; lean_object* v___x_197_; lean_object* v___x_198_; 
v_range_196_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__13, &l_Std_Time_instInhabitedPlainDate___closed__13_once, _init_l_Std_Time_instInhabitedPlainDate___closed__13);
v___x_197_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__15, &l_Std_Time_instInhabitedPlainDate___closed__15_once, _init_l_Std_Time_instInhabitedPlainDate___closed__15);
v___x_198_ = lean_int_emod(v___x_197_, v_range_196_);
return v___x_198_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedPlainDate___closed__17(void){
_start:
{
lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; 
v___x_199_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_200_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__16, &l_Std_Time_instInhabitedPlainDate___closed__16_once, _init_l_Std_Time_instInhabitedPlainDate___closed__16);
v___x_201_ = lean_int_add(v___x_200_, v___x_199_);
return v___x_201_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedPlainDate___closed__18(void){
_start:
{
lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; 
v___x_202_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__17, &l_Std_Time_instInhabitedPlainDate___closed__17_once, _init_l_Std_Time_instInhabitedPlainDate___closed__17);
v___x_203_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__9, &l_Std_Time_instInhabitedPlainDate___closed__9_once, _init_l_Std_Time_instInhabitedPlainDate___closed__9);
v___x_204_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_205_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_205_, 0, v___x_204_);
lean_ctor_set(v___x_205_, 1, v___x_203_);
lean_ctor_set(v___x_205_, 2, v___x_202_);
return v___x_205_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedPlainDate(void){
_start:
{
lean_object* v___x_206_; 
v___x_206_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__18, &l_Std_Time_instInhabitedPlainDate___closed__18_once, _init_l_Std_Time_instInhabitedPlainDate___closed__18);
return v___x_206_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instOrdPlainDate___lam__0(lean_object* v_x_207_){
_start:
{
lean_object* v_year_208_; 
v_year_208_ = lean_ctor_get(v_x_207_, 0);
lean_inc(v_year_208_);
return v_year_208_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instOrdPlainDate___lam__0___boxed(lean_object* v_x_209_){
_start:
{
lean_object* v_res_210_; 
v_res_210_ = l_Std_Time_instOrdPlainDate___lam__0(v_x_209_);
lean_dec_ref(v_x_209_);
return v_res_210_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instOrdPlainDate___lam__1(lean_object* v_x_211_){
_start:
{
lean_object* v_month_212_; 
v_month_212_ = lean_ctor_get(v_x_211_, 1);
lean_inc(v_month_212_);
return v_month_212_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instOrdPlainDate___lam__1___boxed(lean_object* v_x_213_){
_start:
{
lean_object* v_res_214_; 
v_res_214_ = l_Std_Time_instOrdPlainDate___lam__1(v_x_213_);
lean_dec_ref(v_x_213_);
return v_res_214_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instOrdPlainDate___lam__2(lean_object* v_x_215_){
_start:
{
lean_object* v_day_216_; 
v_day_216_ = lean_ctor_get(v_x_215_, 2);
lean_inc(v_day_216_);
return v_day_216_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instOrdPlainDate___lam__2___boxed(lean_object* v_x_217_){
_start:
{
lean_object* v_res_218_; 
v_res_218_ = l_Std_Time_instOrdPlainDate___lam__2(v_x_217_);
lean_dec_ref(v_x_217_);
return v_res_218_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0(void){
_start:
{
lean_object* v___x_241_; lean_object* v___x_242_; 
v___x_241_ = lean_unsigned_to_nat(4u);
v___x_242_ = lean_nat_to_int(v___x_241_);
return v___x_242_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1(void){
_start:
{
lean_object* v___x_243_; lean_object* v___x_244_; 
v___x_243_ = lean_unsigned_to_nat(100u);
v___x_244_ = lean_nat_to_int(v___x_243_);
return v___x_244_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2(void){
_start:
{
lean_object* v___x_245_; lean_object* v___x_246_; 
v___x_245_ = lean_unsigned_to_nat(400u);
v___x_246_ = lean_nat_to_int(v___x_245_);
return v___x_246_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_ofYearMonthDayClip(lean_object* v_year_247_, lean_object* v_month_248_, lean_object* v_day_249_){
_start:
{
uint8_t v___y_251_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; uint8_t v___x_259_; 
v___x_256_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0);
v___x_257_ = lean_int_mod(v_year_247_, v___x_256_);
v___x_258_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__25, &l_Std_Time_instReprPlainDate_repr___redArg___closed__25_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__25);
v___x_259_ = lean_int_dec_eq(v___x_257_, v___x_258_);
lean_dec(v___x_257_);
if (v___x_259_ == 0)
{
v___y_251_ = v___x_259_;
goto v___jp_250_;
}
else
{
lean_object* v___x_260_; lean_object* v___x_261_; uint8_t v___x_262_; 
v___x_260_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1);
v___x_261_ = lean_int_mod(v_year_247_, v___x_260_);
v___x_262_ = lean_int_dec_eq(v___x_261_, v___x_258_);
lean_dec(v___x_261_);
if (v___x_262_ == 0)
{
v___y_251_ = v___x_259_;
goto v___jp_250_;
}
else
{
lean_object* v___x_263_; lean_object* v___x_264_; uint8_t v___x_265_; 
v___x_263_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2);
v___x_264_ = lean_int_mod(v_year_247_, v___x_263_);
v___x_265_ = lean_int_dec_eq(v___x_264_, v___x_258_);
lean_dec(v___x_264_);
v___y_251_ = v___x_265_;
goto v___jp_250_;
}
}
v___jp_250_:
{
lean_object* v_max_252_; uint8_t v___x_253_; 
v_max_252_ = l_Std_Time_Month_Ordinal_days(v___y_251_, v_month_248_);
v___x_253_ = lean_int_dec_lt(v_max_252_, v_day_249_);
if (v___x_253_ == 0)
{
lean_object* v___x_254_; 
lean_dec(v_max_252_);
v___x_254_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_254_, 0, v_year_247_);
lean_ctor_set(v___x_254_, 1, v_month_248_);
lean_ctor_set(v___x_254_, 2, v_day_249_);
return v___x_254_;
}
else
{
lean_object* v___x_255_; 
lean_dec(v_day_249_);
v___x_255_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_255_, 0, v_year_247_);
lean_ctor_set(v___x_255_, 1, v_month_248_);
lean_ctor_set(v___x_255_, 2, v_max_252_);
return v___x_255_;
}
}
}
}
static lean_object* _init_l_Std_Time_PlainDate_instInhabited___closed__0(void){
_start:
{
lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; 
v___x_266_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__17, &l_Std_Time_instInhabitedPlainDate___closed__17_once, _init_l_Std_Time_instInhabitedPlainDate___closed__17);
v___x_267_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__9, &l_Std_Time_instInhabitedPlainDate___closed__9_once, _init_l_Std_Time_instInhabitedPlainDate___closed__9);
v___x_268_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__25, &l_Std_Time_instReprPlainDate_repr___redArg___closed__25_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__25);
v___x_269_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_269_, 0, v___x_268_);
lean_ctor_set(v___x_269_, 1, v___x_267_);
lean_ctor_set(v___x_269_, 2, v___x_266_);
return v___x_269_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_instInhabited(void){
_start:
{
lean_object* v___x_270_; 
v___x_270_ = lean_obj_once(&l_Std_Time_PlainDate_instInhabited___closed__0, &l_Std_Time_PlainDate_instInhabited___closed__0_once, _init_l_Std_Time_PlainDate_instInhabited___closed__0);
return v___x_270_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_ofYearMonthDay_x3f(lean_object* v_year_271_, lean_object* v_month_272_, lean_object* v_day_273_){
_start:
{
uint8_t v___y_275_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; uint8_t v___x_284_; 
v___x_281_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0);
v___x_282_ = lean_int_mod(v_year_271_, v___x_281_);
v___x_283_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__25, &l_Std_Time_instReprPlainDate_repr___redArg___closed__25_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__25);
v___x_284_ = lean_int_dec_eq(v___x_282_, v___x_283_);
lean_dec(v___x_282_);
if (v___x_284_ == 0)
{
v___y_275_ = v___x_284_;
goto v___jp_274_;
}
else
{
lean_object* v___x_285_; lean_object* v___x_286_; uint8_t v___x_287_; 
v___x_285_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1);
v___x_286_ = lean_int_mod(v_year_271_, v___x_285_);
v___x_287_ = lean_int_dec_eq(v___x_286_, v___x_283_);
lean_dec(v___x_286_);
if (v___x_287_ == 0)
{
v___y_275_ = v___x_284_;
goto v___jp_274_;
}
else
{
lean_object* v___x_288_; lean_object* v___x_289_; uint8_t v___x_290_; 
v___x_288_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2);
v___x_289_ = lean_int_mod(v_year_271_, v___x_288_);
v___x_290_ = lean_int_dec_eq(v___x_289_, v___x_283_);
lean_dec(v___x_289_);
v___y_275_ = v___x_290_;
goto v___jp_274_;
}
}
v___jp_274_:
{
lean_object* v___x_276_; uint8_t v___x_277_; 
v___x_276_ = l_Std_Time_Month_Ordinal_days(v___y_275_, v_month_272_);
v___x_277_ = lean_int_dec_le(v_day_273_, v___x_276_);
lean_dec(v___x_276_);
if (v___x_277_ == 0)
{
lean_object* v___x_278_; 
lean_dec(v_day_273_);
lean_dec(v_month_272_);
lean_dec(v_year_271_);
v___x_278_ = lean_box(0);
return v___x_278_;
}
else
{
lean_object* v___x_279_; lean_object* v___x_280_; 
v___x_279_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_279_, 0, v_year_271_);
lean_ctor_set(v___x_279_, 1, v_month_272_);
lean_ctor_set(v___x_279_, 2, v_day_273_);
v___x_280_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_280_, 0, v___x_279_);
return v___x_280_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_ofYearOrdinal(lean_object* v_year_291_, lean_object* v_ordinal_292_){
_start:
{
uint8_t v___y_294_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; uint8_t v___x_302_; 
v___x_299_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0);
v___x_300_ = lean_int_mod(v_year_291_, v___x_299_);
v___x_301_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__25, &l_Std_Time_instReprPlainDate_repr___redArg___closed__25_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__25);
v___x_302_ = lean_int_dec_eq(v___x_300_, v___x_301_);
lean_dec(v___x_300_);
if (v___x_302_ == 0)
{
v___y_294_ = v___x_302_;
goto v___jp_293_;
}
else
{
lean_object* v___x_303_; lean_object* v___x_304_; uint8_t v___x_305_; 
v___x_303_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1);
v___x_304_ = lean_int_mod(v_year_291_, v___x_303_);
v___x_305_ = lean_int_dec_eq(v___x_304_, v___x_301_);
lean_dec(v___x_304_);
if (v___x_305_ == 0)
{
v___y_294_ = v___x_302_;
goto v___jp_293_;
}
else
{
lean_object* v___x_306_; lean_object* v___x_307_; uint8_t v___x_308_; 
v___x_306_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2);
v___x_307_ = lean_int_mod(v_year_291_, v___x_306_);
v___x_308_ = lean_int_dec_eq(v___x_307_, v___x_301_);
lean_dec(v___x_307_);
v___y_294_ = v___x_308_;
goto v___jp_293_;
}
}
v___jp_293_:
{
lean_object* v_val_295_; lean_object* v_fst_296_; lean_object* v_snd_297_; lean_object* v___x_298_; 
v_val_295_ = l_Std_Time_ValidDate_ofOrdinal(v___y_294_, v_ordinal_292_);
v_fst_296_ = lean_ctor_get(v_val_295_, 0);
lean_inc(v_fst_296_);
v_snd_297_ = lean_ctor_get(v_val_295_, 1);
lean_inc(v_snd_297_);
lean_dec_ref(v_val_295_);
v___x_298_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_298_, 0, v_year_291_);
lean_ctor_set(v___x_298_, 1, v_fst_296_);
lean_ctor_set(v___x_298_, 2, v_snd_297_);
return v___x_298_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_ofYearOrdinal___boxed(lean_object* v_year_309_, lean_object* v_ordinal_310_){
_start:
{
lean_object* v_res_311_; 
v_res_311_ = l_Std_Time_PlainDate_ofYearOrdinal(v_year_309_, v_ordinal_310_);
lean_dec(v_ordinal_310_);
return v_res_311_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_ofEpochDay___closed__0(void){
_start:
{
lean_object* v___x_312_; lean_object* v___x_313_; 
v___x_312_ = lean_unsigned_to_nat(719468u);
v___x_313_ = lean_nat_to_int(v___x_312_);
return v___x_313_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_ofEpochDay___closed__1(void){
_start:
{
lean_object* v___x_314_; lean_object* v___x_315_; 
v___x_314_ = lean_unsigned_to_nat(31u);
v___x_315_ = lean_nat_to_int(v___x_314_);
return v___x_315_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_ofEpochDay___closed__2(void){
_start:
{
lean_object* v___x_316_; lean_object* v___x_317_; 
v___x_316_ = lean_unsigned_to_nat(12u);
v___x_317_ = lean_nat_to_int(v___x_316_);
return v___x_317_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_ofEpochDay___closed__3(void){
_start:
{
lean_object* v___x_318_; lean_object* v___x_319_; 
v___x_318_ = lean_unsigned_to_nat(146097u);
v___x_319_ = lean_nat_to_int(v___x_318_);
return v___x_319_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_ofEpochDay___closed__4(void){
_start:
{
lean_object* v___x_320_; lean_object* v___x_321_; 
v___x_320_ = lean_unsigned_to_nat(1460u);
v___x_321_ = lean_nat_to_int(v___x_320_);
return v___x_321_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_ofEpochDay___closed__5(void){
_start:
{
lean_object* v___x_322_; lean_object* v___x_323_; 
v___x_322_ = lean_unsigned_to_nat(36524u);
v___x_323_ = lean_nat_to_int(v___x_322_);
return v___x_323_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_ofEpochDay___closed__6(void){
_start:
{
lean_object* v___x_324_; lean_object* v___x_325_; 
v___x_324_ = lean_unsigned_to_nat(146096u);
v___x_325_ = lean_nat_to_int(v___x_324_);
return v___x_325_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_ofEpochDay___closed__7(void){
_start:
{
lean_object* v___x_326_; lean_object* v___x_327_; 
v___x_326_ = lean_unsigned_to_nat(365u);
v___x_327_ = lean_nat_to_int(v___x_326_);
return v___x_327_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_ofEpochDay___closed__8(void){
_start:
{
lean_object* v___x_328_; lean_object* v___x_329_; 
v___x_328_ = lean_unsigned_to_nat(5u);
v___x_329_ = lean_nat_to_int(v___x_328_);
return v___x_329_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_ofEpochDay___closed__9(void){
_start:
{
lean_object* v___x_330_; lean_object* v___x_331_; 
v___x_330_ = lean_unsigned_to_nat(2u);
v___x_331_ = lean_nat_to_int(v___x_330_);
return v___x_331_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_ofEpochDay___closed__10(void){
_start:
{
lean_object* v___x_332_; lean_object* v___x_333_; 
v___x_332_ = lean_unsigned_to_nat(153u);
v___x_333_ = lean_nat_to_int(v___x_332_);
return v___x_333_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_ofEpochDay___closed__11(void){
_start:
{
lean_object* v___x_334_; lean_object* v___x_335_; 
v___x_334_ = lean_unsigned_to_nat(10u);
v___x_335_ = lean_nat_to_int(v___x_334_);
return v___x_335_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_ofEpochDay___closed__12(void){
_start:
{
lean_object* v___x_336_; lean_object* v___x_337_; 
v___x_336_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__24, &l_Std_Time_instReprPlainDate_repr___redArg___closed__24_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__24);
v___x_337_ = lean_int_neg(v___x_336_);
return v___x_337_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_ofEpochDay___closed__13(void){
_start:
{
lean_object* v___x_338_; lean_object* v___x_339_; 
v___x_338_ = lean_unsigned_to_nat(3u);
v___x_339_ = lean_nat_to_int(v___x_338_);
return v___x_339_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_ofEpochDay(lean_object* v_day_340_){
_start:
{
lean_object* v___y_342_; lean_object* v___y_343_; lean_object* v___y_344_; uint8_t v___y_345_; lean_object* v___x_350_; lean_object* v_z_351_; lean_object* v___x_352_; lean_object* v___y_354_; lean_object* v___y_355_; lean_object* v___y_356_; lean_object* v___y_357_; lean_object* v___y_358_; lean_object* v___y_359_; lean_object* v___y_367_; lean_object* v___y_368_; lean_object* v___y_369_; lean_object* v___y_370_; lean_object* v___y_371_; lean_object* v___y_372_; lean_object* v___y_373_; lean_object* v___y_378_; lean_object* v___y_379_; lean_object* v___y_380_; lean_object* v___y_381_; lean_object* v___y_382_; lean_object* v___y_383_; lean_object* v___y_384_; lean_object* v___y_385_; lean_object* v___y_391_; lean_object* v___y_392_; lean_object* v___y_393_; lean_object* v___y_394_; lean_object* v___y_395_; lean_object* v___y_396_; lean_object* v___y_397_; lean_object* v___y_398_; lean_object* v___y_399_; lean_object* v___y_403_; uint8_t v___x_446_; 
v___x_350_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__0, &l_Std_Time_PlainDate_ofEpochDay___closed__0_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__0);
v_z_351_ = lean_int_add(v_day_340_, v___x_350_);
v___x_352_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__25, &l_Std_Time_instReprPlainDate_repr___redArg___closed__25_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__25);
v___x_446_ = lean_int_dec_le(v___x_352_, v_z_351_);
if (v___x_446_ == 0)
{
lean_object* v___x_447_; lean_object* v___x_448_; 
v___x_447_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__6, &l_Std_Time_PlainDate_ofEpochDay___closed__6_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__6);
v___x_448_ = lean_int_sub(v_z_351_, v___x_447_);
v___y_403_ = v___x_448_;
goto v___jp_402_;
}
else
{
lean_inc(v_z_351_);
v___y_403_ = v_z_351_;
goto v___jp_402_;
}
v___jp_341_:
{
lean_object* v_max_346_; uint8_t v___x_347_; 
v_max_346_ = l_Std_Time_Month_Ordinal_days(v___y_345_, v___y_342_);
v___x_347_ = lean_int_dec_lt(v_max_346_, v___y_343_);
if (v___x_347_ == 0)
{
lean_object* v___x_348_; 
lean_dec(v_max_346_);
v___x_348_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_348_, 0, v___y_344_);
lean_ctor_set(v___x_348_, 1, v___y_342_);
lean_ctor_set(v___x_348_, 2, v___y_343_);
return v___x_348_;
}
else
{
lean_object* v___x_349_; 
lean_dec(v___y_343_);
v___x_349_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_349_, 0, v___y_344_);
lean_ctor_set(v___x_349_, 1, v___y_342_);
lean_ctor_set(v___x_349_, 2, v_max_346_);
return v___x_349_;
}
}
v___jp_353_:
{
lean_object* v___x_360_; uint8_t v___x_361_; 
v___x_360_ = lean_int_mod(v___y_357_, v___y_356_);
v___x_361_ = lean_int_dec_eq(v___x_360_, v___x_352_);
lean_dec(v___x_360_);
if (v___x_361_ == 0)
{
v___y_342_ = v___y_355_;
v___y_343_ = v___y_359_;
v___y_344_ = v___y_357_;
v___y_345_ = v___x_361_;
goto v___jp_341_;
}
else
{
lean_object* v___x_362_; uint8_t v___x_363_; 
v___x_362_ = lean_int_mod(v___y_357_, v___y_358_);
v___x_363_ = lean_int_dec_eq(v___x_362_, v___x_352_);
lean_dec(v___x_362_);
if (v___x_363_ == 0)
{
v___y_342_ = v___y_355_;
v___y_343_ = v___y_359_;
v___y_344_ = v___y_357_;
v___y_345_ = v___x_361_;
goto v___jp_341_;
}
else
{
lean_object* v___x_364_; uint8_t v___x_365_; 
v___x_364_ = lean_int_mod(v___y_357_, v___y_354_);
v___x_365_ = lean_int_dec_eq(v___x_364_, v___x_352_);
lean_dec(v___x_364_);
v___y_342_ = v___y_355_;
v___y_343_ = v___y_359_;
v___y_344_ = v___y_357_;
v___y_345_ = v___x_365_;
goto v___jp_341_;
}
}
}
v___jp_366_:
{
uint8_t v___x_374_; 
v___x_374_ = lean_int_dec_le(v___y_368_, v___y_369_);
if (v___x_374_ == 0)
{
lean_dec(v___y_369_);
lean_inc(v___y_368_);
v___y_354_ = v___y_367_;
v___y_355_ = v___y_373_;
v___y_356_ = v___y_370_;
v___y_357_ = v___y_371_;
v___y_358_ = v___y_372_;
v___y_359_ = v___y_368_;
goto v___jp_353_;
}
else
{
lean_object* v___x_375_; uint8_t v___x_376_; 
v___x_375_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__1, &l_Std_Time_PlainDate_ofEpochDay___closed__1_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__1);
v___x_376_ = lean_int_dec_le(v___y_369_, v___x_375_);
if (v___x_376_ == 0)
{
lean_dec(v___y_369_);
v___y_354_ = v___y_367_;
v___y_355_ = v___y_373_;
v___y_356_ = v___y_370_;
v___y_357_ = v___y_371_;
v___y_358_ = v___y_372_;
v___y_359_ = v___x_375_;
goto v___jp_353_;
}
else
{
v___y_354_ = v___y_367_;
v___y_355_ = v___y_373_;
v___y_356_ = v___y_370_;
v___y_357_ = v___y_371_;
v___y_358_ = v___y_372_;
v___y_359_ = v___y_369_;
goto v___jp_353_;
}
}
}
v___jp_377_:
{
lean_object* v_y_386_; uint8_t v___x_387_; 
v_y_386_ = lean_int_add(v___y_383_, v___y_385_);
lean_dec(v___y_383_);
v___x_387_ = lean_int_dec_le(v___y_380_, v___y_378_);
if (v___x_387_ == 0)
{
lean_dec(v___y_378_);
lean_inc(v___y_380_);
v___y_367_ = v___y_379_;
v___y_368_ = v___y_380_;
v___y_369_ = v___y_381_;
v___y_370_ = v___y_382_;
v___y_371_ = v_y_386_;
v___y_372_ = v___y_384_;
v___y_373_ = v___y_380_;
goto v___jp_366_;
}
else
{
lean_object* v___x_388_; uint8_t v___x_389_; 
v___x_388_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__2, &l_Std_Time_PlainDate_ofEpochDay___closed__2_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__2);
v___x_389_ = lean_int_dec_le(v___y_378_, v___x_388_);
if (v___x_389_ == 0)
{
lean_dec(v___y_378_);
v___y_367_ = v___y_379_;
v___y_368_ = v___y_380_;
v___y_369_ = v___y_381_;
v___y_370_ = v___y_382_;
v___y_371_ = v_y_386_;
v___y_372_ = v___y_384_;
v___y_373_ = v___x_388_;
goto v___jp_366_;
}
else
{
v___y_367_ = v___y_379_;
v___y_368_ = v___y_380_;
v___y_369_ = v___y_381_;
v___y_370_ = v___y_382_;
v___y_371_ = v_y_386_;
v___y_372_ = v___y_384_;
v___y_373_ = v___y_378_;
goto v___jp_366_;
}
}
}
v___jp_390_:
{
lean_object* v_m_400_; uint8_t v___x_401_; 
v_m_400_ = lean_int_add(v___y_392_, v___y_399_);
lean_dec(v___y_392_);
v___x_401_ = lean_int_dec_le(v_m_400_, v___y_393_);
if (v___x_401_ == 0)
{
v___y_378_ = v_m_400_;
v___y_379_ = v___y_391_;
v___y_380_ = v___y_394_;
v___y_381_ = v___y_395_;
v___y_382_ = v___y_396_;
v___y_383_ = v___y_397_;
v___y_384_ = v___y_398_;
v___y_385_ = v___x_352_;
goto v___jp_377_;
}
else
{
v___y_378_ = v_m_400_;
v___y_379_ = v___y_391_;
v___y_380_ = v___y_394_;
v___y_381_ = v___y_395_;
v___y_382_ = v___y_396_;
v___y_383_ = v___y_397_;
v___y_384_ = v___y_398_;
v___y_385_ = v___y_394_;
goto v___jp_377_;
}
}
v___jp_402_:
{
lean_object* v___x_404_; lean_object* v_era_405_; lean_object* v___x_406_; lean_object* v_doe_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v_yoe_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v_y_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v_doy_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v_mp_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v_d_441_; lean_object* v___x_442_; uint8_t v___x_443_; 
v___x_404_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__3, &l_Std_Time_PlainDate_ofEpochDay___closed__3_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__3);
v_era_405_ = lean_int_div(v___y_403_, v___x_404_);
lean_dec(v___y_403_);
v___x_406_ = lean_int_mul(v_era_405_, v___x_404_);
v_doe_407_ = lean_int_sub(v_z_351_, v___x_406_);
lean_dec(v___x_406_);
lean_dec(v_z_351_);
v___x_408_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__4, &l_Std_Time_PlainDate_ofEpochDay___closed__4_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__4);
v___x_409_ = lean_int_div(v_doe_407_, v___x_408_);
v___x_410_ = lean_int_sub(v_doe_407_, v___x_409_);
lean_dec(v___x_409_);
v___x_411_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__5, &l_Std_Time_PlainDate_ofEpochDay___closed__5_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__5);
v___x_412_ = lean_int_div(v_doe_407_, v___x_411_);
v___x_413_ = lean_int_add(v___x_410_, v___x_412_);
lean_dec(v___x_412_);
lean_dec(v___x_410_);
v___x_414_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__6, &l_Std_Time_PlainDate_ofEpochDay___closed__6_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__6);
v___x_415_ = lean_int_div(v_doe_407_, v___x_414_);
v___x_416_ = lean_int_sub(v___x_413_, v___x_415_);
lean_dec(v___x_415_);
lean_dec(v___x_413_);
v___x_417_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__7, &l_Std_Time_PlainDate_ofEpochDay___closed__7_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__7);
v_yoe_418_ = lean_int_div(v___x_416_, v___x_417_);
lean_dec(v___x_416_);
v___x_419_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2);
v___x_420_ = lean_int_mul(v_era_405_, v___x_419_);
lean_dec(v_era_405_);
v_y_421_ = lean_int_add(v_yoe_418_, v___x_420_);
lean_dec(v___x_420_);
v___x_422_ = lean_int_mul(v___x_417_, v_yoe_418_);
v___x_423_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0);
v___x_424_ = lean_int_div(v_yoe_418_, v___x_423_);
v___x_425_ = lean_int_add(v___x_422_, v___x_424_);
lean_dec(v___x_424_);
lean_dec(v___x_422_);
v___x_426_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1);
v___x_427_ = lean_int_div(v_yoe_418_, v___x_426_);
lean_dec(v_yoe_418_);
v___x_428_ = lean_int_sub(v___x_425_, v___x_427_);
lean_dec(v___x_427_);
lean_dec(v___x_425_);
v_doy_429_ = lean_int_sub(v_doe_407_, v___x_428_);
lean_dec(v___x_428_);
lean_dec(v_doe_407_);
v___x_430_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__8, &l_Std_Time_PlainDate_ofEpochDay___closed__8_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__8);
v___x_431_ = lean_int_mul(v___x_430_, v_doy_429_);
v___x_432_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__9, &l_Std_Time_PlainDate_ofEpochDay___closed__9_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__9);
v___x_433_ = lean_int_add(v___x_431_, v___x_432_);
lean_dec(v___x_431_);
v___x_434_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__10, &l_Std_Time_PlainDate_ofEpochDay___closed__10_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__10);
v_mp_435_ = lean_int_div(v___x_433_, v___x_434_);
lean_dec(v___x_433_);
v___x_436_ = lean_int_mul(v___x_434_, v_mp_435_);
v___x_437_ = lean_int_add(v___x_436_, v___x_432_);
lean_dec(v___x_436_);
v___x_438_ = lean_int_div(v___x_437_, v___x_430_);
lean_dec(v___x_437_);
v___x_439_ = lean_int_sub(v_doy_429_, v___x_438_);
lean_dec(v___x_438_);
lean_dec(v_doy_429_);
v___x_440_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v_d_441_ = lean_int_add(v___x_439_, v___x_440_);
lean_dec(v___x_439_);
v___x_442_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__11, &l_Std_Time_PlainDate_ofEpochDay___closed__11_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__11);
v___x_443_ = lean_int_dec_lt(v_mp_435_, v___x_442_);
if (v___x_443_ == 0)
{
lean_object* v___x_444_; 
v___x_444_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__12, &l_Std_Time_PlainDate_ofEpochDay___closed__12_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__12);
v___y_391_ = v___x_419_;
v___y_392_ = v_mp_435_;
v___y_393_ = v___x_432_;
v___y_394_ = v___x_440_;
v___y_395_ = v_d_441_;
v___y_396_ = v___x_423_;
v___y_397_ = v_y_421_;
v___y_398_ = v___x_426_;
v___y_399_ = v___x_444_;
goto v___jp_390_;
}
else
{
lean_object* v___x_445_; 
v___x_445_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__13, &l_Std_Time_PlainDate_ofEpochDay___closed__13_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__13);
v___y_391_ = v___x_419_;
v___y_392_ = v_mp_435_;
v___y_393_ = v___x_432_;
v___y_394_ = v___x_440_;
v___y_395_ = v_d_441_;
v___y_396_ = v___x_423_;
v___y_397_ = v_y_421_;
v___y_398_ = v___x_426_;
v___y_399_ = v___x_445_;
goto v___jp_390_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_ofEpochDay___boxed(lean_object* v_day_449_){
_start:
{
lean_object* v_res_450_; 
v_res_450_ = l_Std_Time_PlainDate_ofEpochDay(v_day_449_);
lean_dec(v_day_449_);
return v_res_450_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_alignedWeekOfMonth___closed__0(void){
_start:
{
lean_object* v___x_451_; lean_object* v___x_452_; 
v___x_451_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_452_ = lean_int_neg(v___x_451_);
return v___x_452_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_alignedWeekOfMonth(lean_object* v_date_453_){
_start:
{
lean_object* v_day_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; 
v_day_454_ = lean_ctor_get(v_date_453_, 2);
v___x_455_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_456_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__8, &l_Std_Time_instReprPlainDate_repr___redArg___closed__8_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__8);
v___x_457_ = lean_obj_once(&l_Std_Time_PlainDate_alignedWeekOfMonth___closed__0, &l_Std_Time_PlainDate_alignedWeekOfMonth___closed__0_once, _init_l_Std_Time_PlainDate_alignedWeekOfMonth___closed__0);
v___x_458_ = lean_int_add(v_day_454_, v___x_457_);
v___x_459_ = lean_int_ediv(v___x_458_, v___x_456_);
lean_dec(v___x_458_);
v___x_460_ = lean_int_add(v___x_459_, v___x_455_);
lean_dec(v___x_459_);
return v___x_460_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_alignedWeekOfMonth___boxed(lean_object* v_date_461_){
_start:
{
lean_object* v_res_462_; 
v_res_462_ = l_Std_Time_PlainDate_alignedWeekOfMonth(v_date_461_);
lean_dec_ref(v_date_461_);
return v_res_462_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_quarter(lean_object* v_date_463_){
_start:
{
lean_object* v_month_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; 
v_month_464_ = lean_ctor_get(v_date_463_, 1);
v___x_465_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_466_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__13, &l_Std_Time_PlainDate_ofEpochDay___closed__13_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__13);
v___x_467_ = lean_obj_once(&l_Std_Time_PlainDate_alignedWeekOfMonth___closed__0, &l_Std_Time_PlainDate_alignedWeekOfMonth___closed__0_once, _init_l_Std_Time_PlainDate_alignedWeekOfMonth___closed__0);
v___x_468_ = lean_int_add(v_month_464_, v___x_467_);
v___x_469_ = lean_int_ediv(v___x_468_, v___x_466_);
lean_dec(v___x_468_);
v___x_470_ = lean_int_add(v___x_469_, v___x_465_);
lean_dec(v___x_469_);
return v___x_470_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_quarter___boxed(lean_object* v_date_471_){
_start:
{
lean_object* v_res_472_; 
v_res_472_ = l_Std_Time_PlainDate_quarter(v_date_471_);
lean_dec_ref(v_date_471_);
return v_res_472_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_dayOfYear(lean_object* v_date_473_){
_start:
{
lean_object* v_year_474_; lean_object* v_month_475_; lean_object* v_day_476_; uint8_t v___y_478_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; uint8_t v___x_484_; 
v_year_474_ = lean_ctor_get(v_date_473_, 0);
v_month_475_ = lean_ctor_get(v_date_473_, 1);
v_day_476_ = lean_ctor_get(v_date_473_, 2);
v___x_481_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0);
v___x_482_ = lean_int_mod(v_year_474_, v___x_481_);
v___x_483_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__25, &l_Std_Time_instReprPlainDate_repr___redArg___closed__25_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__25);
v___x_484_ = lean_int_dec_eq(v___x_482_, v___x_483_);
lean_dec(v___x_482_);
if (v___x_484_ == 0)
{
v___y_478_ = v___x_484_;
goto v___jp_477_;
}
else
{
lean_object* v___x_485_; lean_object* v___x_486_; uint8_t v___x_487_; 
v___x_485_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1);
v___x_486_ = lean_int_mod(v_year_474_, v___x_485_);
v___x_487_ = lean_int_dec_eq(v___x_486_, v___x_483_);
lean_dec(v___x_486_);
if (v___x_487_ == 0)
{
v___y_478_ = v___x_484_;
goto v___jp_477_;
}
else
{
lean_object* v___x_488_; lean_object* v___x_489_; uint8_t v___x_490_; 
v___x_488_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2);
v___x_489_ = lean_int_mod(v_year_474_, v___x_488_);
v___x_490_ = lean_int_dec_eq(v___x_489_, v___x_483_);
lean_dec(v___x_489_);
v___y_478_ = v___x_490_;
goto v___jp_477_;
}
}
v___jp_477_:
{
lean_object* v___x_479_; lean_object* v___x_480_; 
lean_inc(v_day_476_);
lean_inc(v_month_475_);
v___x_479_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_479_, 0, v_month_475_);
lean_ctor_set(v___x_479_, 1, v_day_476_);
v___x_480_ = l_Std_Time_ValidDate_dayOfYear(v___y_478_, v___x_479_);
lean_dec_ref_known(v___x_479_, 2);
return v___x_480_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_dayOfYear___boxed(lean_object* v_date_491_){
_start:
{
lean_object* v_res_492_; 
v_res_492_ = l_Std_Time_PlainDate_dayOfYear(v_date_491_);
lean_dec_ref(v_date_491_);
return v_res_492_;
}
}
LEAN_EXPORT uint8_t l_Std_Time_PlainDate_era(lean_object* v_date_493_){
_start:
{
lean_object* v_year_494_; uint8_t v___x_495_; 
v_year_494_ = lean_ctor_get(v_date_493_, 0);
v___x_495_ = l_Std_Time_Year_Offset_era(v_year_494_);
return v___x_495_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_era___boxed(lean_object* v_date_496_){
_start:
{
uint8_t v_res_497_; lean_object* v_r_498_; 
v_res_497_ = l_Std_Time_PlainDate_era(v_date_496_);
lean_dec_ref(v_date_496_);
v_r_498_ = lean_box(v_res_497_);
return v_r_498_;
}
}
LEAN_EXPORT uint8_t l_Std_Time_PlainDate_inLeapYear(lean_object* v_date_499_){
_start:
{
lean_object* v_year_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; uint8_t v___x_504_; 
v_year_500_ = lean_ctor_get(v_date_499_, 0);
v___x_501_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0);
v___x_502_ = lean_int_mod(v_year_500_, v___x_501_);
v___x_503_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__25, &l_Std_Time_instReprPlainDate_repr___redArg___closed__25_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__25);
v___x_504_ = lean_int_dec_eq(v___x_502_, v___x_503_);
lean_dec(v___x_502_);
if (v___x_504_ == 0)
{
return v___x_504_;
}
else
{
lean_object* v___x_505_; lean_object* v___x_506_; uint8_t v___x_507_; 
v___x_505_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1);
v___x_506_ = lean_int_mod(v_year_500_, v___x_505_);
v___x_507_ = lean_int_dec_eq(v___x_506_, v___x_503_);
lean_dec(v___x_506_);
if (v___x_507_ == 0)
{
return v___x_504_;
}
else
{
lean_object* v___x_508_; lean_object* v___x_509_; uint8_t v___x_510_; 
v___x_508_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2);
v___x_509_ = lean_int_mod(v_year_500_, v___x_508_);
v___x_510_ = lean_int_dec_eq(v___x_509_, v___x_503_);
lean_dec(v___x_509_);
return v___x_510_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_inLeapYear___boxed(lean_object* v_date_511_){
_start:
{
uint8_t v_res_512_; lean_object* v_r_513_; 
v_res_512_ = l_Std_Time_PlainDate_inLeapYear(v_date_511_);
lean_dec_ref(v_date_511_);
v_r_513_ = lean_box(v_res_512_);
return v_r_513_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_toEpochDay___closed__0(void){
_start:
{
lean_object* v___x_514_; lean_object* v___x_515_; 
v___x_514_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__13, &l_Std_Time_PlainDate_ofEpochDay___closed__13_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__13);
v___x_515_ = lean_int_neg(v___x_514_);
return v___x_515_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_toEpochDay___closed__1(void){
_start:
{
lean_object* v___x_516_; lean_object* v___x_517_; 
v___x_516_ = lean_unsigned_to_nat(399u);
v___x_517_ = lean_nat_to_int(v___x_516_);
return v___x_517_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_toEpochDay(lean_object* v_date_518_){
_start:
{
lean_object* v_year_519_; lean_object* v_month_520_; lean_object* v_day_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___y_525_; lean_object* v___y_526_; lean_object* v___y_527_; lean_object* v___y_528_; lean_object* v___y_551_; lean_object* v___y_552_; lean_object* v___y_562_; uint8_t v___x_567_; 
v_year_519_ = lean_ctor_get(v_date_518_, 0);
lean_inc(v_year_519_);
v_month_520_ = lean_ctor_get(v_date_518_, 1);
lean_inc(v_month_520_);
v_day_521_ = lean_ctor_get(v_date_518_, 2);
lean_inc(v_day_521_);
lean_dec_ref(v_date_518_);
v___x_522_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__9, &l_Std_Time_PlainDate_ofEpochDay___closed__9_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__9);
v___x_523_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_567_ = lean_int_dec_lt(v___x_522_, v_month_520_);
if (v___x_567_ == 0)
{
lean_object* v___x_568_; 
v___x_568_ = lean_int_sub(v_year_519_, v___x_523_);
lean_dec(v_year_519_);
v___y_562_ = v___x_568_;
goto v___jp_561_;
}
else
{
v___y_562_ = v_year_519_;
goto v___jp_561_;
}
v___jp_524_:
{
lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v_doy_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v_doe_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; 
v___x_529_ = lean_int_add(v_month_520_, v___y_528_);
lean_dec(v_month_520_);
v___x_530_ = lean_int_mul(v___y_527_, v___x_529_);
lean_dec(v___x_529_);
v___x_531_ = lean_int_add(v___x_530_, v___x_522_);
lean_dec(v___x_530_);
v___x_532_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__8, &l_Std_Time_PlainDate_ofEpochDay___closed__8_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__8);
v___x_533_ = lean_int_div(v___x_531_, v___x_532_);
lean_dec(v___x_531_);
v___x_534_ = lean_int_add(v___x_533_, v_day_521_);
lean_dec(v_day_521_);
lean_dec(v___x_533_);
v_doy_535_ = lean_int_sub(v___x_534_, v___x_523_);
lean_dec(v___x_534_);
v___x_536_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__7, &l_Std_Time_PlainDate_ofEpochDay___closed__7_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__7);
v___x_537_ = lean_int_mul(v___y_525_, v___x_536_);
v___x_538_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0);
v___x_539_ = lean_int_div(v___y_525_, v___x_538_);
v___x_540_ = lean_int_add(v___x_537_, v___x_539_);
lean_dec(v___x_539_);
lean_dec(v___x_537_);
v___x_541_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1);
v___x_542_ = lean_int_div(v___y_525_, v___x_541_);
lean_dec(v___y_525_);
v___x_543_ = lean_int_sub(v___x_540_, v___x_542_);
lean_dec(v___x_542_);
lean_dec(v___x_540_);
v_doe_544_ = lean_int_add(v___x_543_, v_doy_535_);
lean_dec(v_doy_535_);
lean_dec(v___x_543_);
v___x_545_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__3, &l_Std_Time_PlainDate_ofEpochDay___closed__3_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__3);
v___x_546_ = lean_int_mul(v___y_526_, v___x_545_);
lean_dec(v___y_526_);
v___x_547_ = lean_int_add(v___x_546_, v_doe_544_);
lean_dec(v_doe_544_);
lean_dec(v___x_546_);
v___x_548_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__0, &l_Std_Time_PlainDate_ofEpochDay___closed__0_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__0);
v___x_549_ = lean_int_sub(v___x_547_, v___x_548_);
lean_dec(v___x_547_);
return v___x_549_;
}
v___jp_550_:
{
lean_object* v___x_553_; lean_object* v_era_554_; lean_object* v___x_555_; lean_object* v_yoe_556_; lean_object* v___x_557_; uint8_t v___x_558_; 
v___x_553_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2);
v_era_554_ = lean_int_div(v___y_552_, v___x_553_);
lean_dec(v___y_552_);
v___x_555_ = lean_int_mul(v_era_554_, v___x_553_);
v_yoe_556_ = lean_int_sub(v___y_551_, v___x_555_);
lean_dec(v___x_555_);
lean_dec(v___y_551_);
v___x_557_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__10, &l_Std_Time_PlainDate_ofEpochDay___closed__10_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__10);
v___x_558_ = lean_int_dec_lt(v___x_522_, v_month_520_);
if (v___x_558_ == 0)
{
lean_object* v___x_559_; 
v___x_559_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__24, &l_Std_Time_instReprPlainDate_repr___redArg___closed__24_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__24);
v___y_525_ = v_yoe_556_;
v___y_526_ = v_era_554_;
v___y_527_ = v___x_557_;
v___y_528_ = v___x_559_;
goto v___jp_524_;
}
else
{
lean_object* v___x_560_; 
v___x_560_ = lean_obj_once(&l_Std_Time_PlainDate_toEpochDay___closed__0, &l_Std_Time_PlainDate_toEpochDay___closed__0_once, _init_l_Std_Time_PlainDate_toEpochDay___closed__0);
v___y_525_ = v_yoe_556_;
v___y_526_ = v_era_554_;
v___y_527_ = v___x_557_;
v___y_528_ = v___x_560_;
goto v___jp_524_;
}
}
v___jp_561_:
{
lean_object* v___x_563_; uint8_t v___x_564_; 
v___x_563_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__25, &l_Std_Time_instReprPlainDate_repr___redArg___closed__25_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__25);
v___x_564_ = lean_int_dec_le(v___x_563_, v___y_562_);
if (v___x_564_ == 0)
{
lean_object* v___x_565_; lean_object* v___x_566_; 
v___x_565_ = lean_obj_once(&l_Std_Time_PlainDate_toEpochDay___closed__1, &l_Std_Time_PlainDate_toEpochDay___closed__1_once, _init_l_Std_Time_PlainDate_toEpochDay___closed__1);
v___x_566_ = lean_int_sub(v___y_562_, v___x_565_);
v___y_551_ = v___y_562_;
v___y_552_ = v___x_566_;
goto v___jp_550_;
}
else
{
lean_inc(v___y_562_);
v___y_551_ = v___y_562_;
v___y_552_ = v___y_562_;
goto v___jp_550_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Std_Time_PlainDate_toEpochDay_spec__0(lean_object* v_a_569_){
_start:
{
lean_object* v___x_570_; lean_object* v___x_571_; 
v___x_570_ = lean_nat_to_int(v_a_569_);
v___x_571_ = l_Rat_ofInt(v___x_570_);
return v___x_571_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_addDays(lean_object* v_date_572_, lean_object* v_days_573_){
_start:
{
lean_object* v_dateDays_574_; lean_object* v___x_575_; lean_object* v___x_576_; 
v_dateDays_574_ = l_Std_Time_PlainDate_toEpochDay(v_date_572_);
v___x_575_ = lean_int_add(v_dateDays_574_, v_days_573_);
lean_dec(v_dateDays_574_);
v___x_576_ = l_Std_Time_PlainDate_ofEpochDay(v___x_575_);
lean_dec(v___x_575_);
return v___x_576_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_addDays___boxed(lean_object* v_date_577_, lean_object* v_days_578_){
_start:
{
lean_object* v_res_579_; 
v_res_579_ = l_Std_Time_PlainDate_addDays(v_date_577_, v_days_578_);
lean_dec(v_days_578_);
return v_res_579_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_subDays(lean_object* v_date_580_, lean_object* v_days_581_){
_start:
{
lean_object* v___x_582_; lean_object* v_dateDays_583_; lean_object* v___x_584_; lean_object* v___x_585_; 
v___x_582_ = lean_int_neg(v_days_581_);
v_dateDays_583_ = l_Std_Time_PlainDate_toEpochDay(v_date_580_);
v___x_584_ = lean_int_add(v_dateDays_583_, v___x_582_);
lean_dec(v___x_582_);
lean_dec(v_dateDays_583_);
v___x_585_ = l_Std_Time_PlainDate_ofEpochDay(v___x_584_);
lean_dec(v___x_584_);
return v___x_585_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_subDays___boxed(lean_object* v_date_586_, lean_object* v_days_587_){
_start:
{
lean_object* v_res_588_; 
v_res_588_ = l_Std_Time_PlainDate_subDays(v_date_586_, v_days_587_);
lean_dec(v_days_587_);
return v_res_588_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_addWeeks(lean_object* v_date_589_, lean_object* v_weeks_590_){
_start:
{
lean_object* v_dateDays_591_; lean_object* v___x_592_; lean_object* v_daysToAdd_593_; lean_object* v___x_594_; lean_object* v___x_595_; 
v_dateDays_591_ = l_Std_Time_PlainDate_toEpochDay(v_date_589_);
v___x_592_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__8, &l_Std_Time_instReprPlainDate_repr___redArg___closed__8_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__8);
v_daysToAdd_593_ = lean_int_mul(v_weeks_590_, v___x_592_);
v___x_594_ = lean_int_add(v_dateDays_591_, v_daysToAdd_593_);
lean_dec(v_daysToAdd_593_);
lean_dec(v_dateDays_591_);
v___x_595_ = l_Std_Time_PlainDate_ofEpochDay(v___x_594_);
lean_dec(v___x_594_);
return v___x_595_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_addWeeks___boxed(lean_object* v_date_596_, lean_object* v_weeks_597_){
_start:
{
lean_object* v_res_598_; 
v_res_598_ = l_Std_Time_PlainDate_addWeeks(v_date_596_, v_weeks_597_);
lean_dec(v_weeks_597_);
return v_res_598_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_subWeeks(lean_object* v_date_599_, lean_object* v_weeks_600_){
_start:
{
lean_object* v___x_601_; lean_object* v_dateDays_602_; lean_object* v___x_603_; lean_object* v_daysToAdd_604_; lean_object* v___x_605_; lean_object* v___x_606_; 
v___x_601_ = lean_int_neg(v_weeks_600_);
v_dateDays_602_ = l_Std_Time_PlainDate_toEpochDay(v_date_599_);
v___x_603_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__8, &l_Std_Time_instReprPlainDate_repr___redArg___closed__8_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__8);
v_daysToAdd_604_ = lean_int_mul(v___x_601_, v___x_603_);
lean_dec(v___x_601_);
v___x_605_ = lean_int_add(v_dateDays_602_, v_daysToAdd_604_);
lean_dec(v_daysToAdd_604_);
lean_dec(v_dateDays_602_);
v___x_606_ = l_Std_Time_PlainDate_ofEpochDay(v___x_605_);
lean_dec(v___x_605_);
return v___x_606_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_subWeeks___boxed(lean_object* v_date_607_, lean_object* v_weeks_608_){
_start:
{
lean_object* v_res_609_; 
v_res_609_ = l_Std_Time_PlainDate_subWeeks(v_date_607_, v_weeks_608_);
lean_dec(v_weeks_608_);
return v_res_609_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_addMonthsClip(lean_object* v_date_610_, lean_object* v_months_611_){
_start:
{
lean_object* v_year_612_; lean_object* v_month_613_; lean_object* v_day_614_; lean_object* v___x_616_; uint8_t v_isShared_617_; uint8_t v_isSharedCheck_646_; 
v_year_612_ = lean_ctor_get(v_date_610_, 0);
v_month_613_ = lean_ctor_get(v_date_610_, 1);
v_day_614_ = lean_ctor_get(v_date_610_, 2);
v_isSharedCheck_646_ = !lean_is_exclusive(v_date_610_);
if (v_isSharedCheck_646_ == 0)
{
v___x_616_ = v_date_610_;
v_isShared_617_ = v_isSharedCheck_646_;
goto v_resetjp_615_;
}
else
{
lean_inc(v_day_614_);
lean_inc(v_month_613_);
lean_inc(v_year_612_);
lean_dec(v_date_610_);
v___x_616_ = lean_box(0);
v_isShared_617_ = v_isSharedCheck_646_;
goto v_resetjp_615_;
}
v_resetjp_615_:
{
lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v_totalMonths_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v_wrappedMonths_623_; lean_object* v_yearsOffset_624_; lean_object* v___x_625_; uint8_t v___y_627_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; uint8_t v___x_639_; 
v___x_618_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_619_ = lean_int_sub(v_month_613_, v___x_618_);
lean_dec(v_month_613_);
v_totalMonths_620_ = lean_int_add(v___x_619_, v_months_611_);
lean_dec(v___x_619_);
v___x_621_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__2, &l_Std_Time_PlainDate_ofEpochDay___closed__2_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__2);
v___x_622_ = lean_int_emod(v_totalMonths_620_, v___x_621_);
v_wrappedMonths_623_ = lean_int_add(v___x_622_, v___x_618_);
lean_dec(v___x_622_);
v_yearsOffset_624_ = lean_int_ediv(v_totalMonths_620_, v___x_621_);
lean_dec(v_totalMonths_620_);
v___x_625_ = lean_int_add(v_year_612_, v_yearsOffset_624_);
lean_dec(v_yearsOffset_624_);
lean_dec(v_year_612_);
v___x_636_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0);
v___x_637_ = lean_int_mod(v___x_625_, v___x_636_);
v___x_638_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__25, &l_Std_Time_instReprPlainDate_repr___redArg___closed__25_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__25);
v___x_639_ = lean_int_dec_eq(v___x_637_, v___x_638_);
lean_dec(v___x_637_);
if (v___x_639_ == 0)
{
v___y_627_ = v___x_639_;
goto v___jp_626_;
}
else
{
lean_object* v___x_640_; lean_object* v___x_641_; uint8_t v___x_642_; 
v___x_640_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1);
v___x_641_ = lean_int_mod(v___x_625_, v___x_640_);
v___x_642_ = lean_int_dec_eq(v___x_641_, v___x_638_);
lean_dec(v___x_641_);
if (v___x_642_ == 0)
{
v___y_627_ = v___x_639_;
goto v___jp_626_;
}
else
{
lean_object* v___x_643_; lean_object* v___x_644_; uint8_t v___x_645_; 
v___x_643_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2);
v___x_644_ = lean_int_mod(v___x_625_, v___x_643_);
v___x_645_ = lean_int_dec_eq(v___x_644_, v___x_638_);
lean_dec(v___x_644_);
v___y_627_ = v___x_645_;
goto v___jp_626_;
}
}
v___jp_626_:
{
lean_object* v_max_628_; uint8_t v___x_629_; 
v_max_628_ = l_Std_Time_Month_Ordinal_days(v___y_627_, v_wrappedMonths_623_);
v___x_629_ = lean_int_dec_lt(v_max_628_, v_day_614_);
if (v___x_629_ == 0)
{
lean_object* v___x_631_; 
lean_dec(v_max_628_);
if (v_isShared_617_ == 0)
{
lean_ctor_set(v___x_616_, 1, v_wrappedMonths_623_);
lean_ctor_set(v___x_616_, 0, v___x_625_);
v___x_631_ = v___x_616_;
goto v_reusejp_630_;
}
else
{
lean_object* v_reuseFailAlloc_632_; 
v_reuseFailAlloc_632_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_632_, 0, v___x_625_);
lean_ctor_set(v_reuseFailAlloc_632_, 1, v_wrappedMonths_623_);
lean_ctor_set(v_reuseFailAlloc_632_, 2, v_day_614_);
v___x_631_ = v_reuseFailAlloc_632_;
goto v_reusejp_630_;
}
v_reusejp_630_:
{
return v___x_631_;
}
}
else
{
lean_object* v___x_634_; 
lean_dec(v_day_614_);
if (v_isShared_617_ == 0)
{
lean_ctor_set(v___x_616_, 2, v_max_628_);
lean_ctor_set(v___x_616_, 1, v_wrappedMonths_623_);
lean_ctor_set(v___x_616_, 0, v___x_625_);
v___x_634_ = v___x_616_;
goto v_reusejp_633_;
}
else
{
lean_object* v_reuseFailAlloc_635_; 
v_reuseFailAlloc_635_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_635_, 0, v___x_625_);
lean_ctor_set(v_reuseFailAlloc_635_, 1, v_wrappedMonths_623_);
lean_ctor_set(v_reuseFailAlloc_635_, 2, v_max_628_);
v___x_634_ = v_reuseFailAlloc_635_;
goto v_reusejp_633_;
}
v_reusejp_633_:
{
return v___x_634_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_addMonthsClip___boxed(lean_object* v_date_647_, lean_object* v_months_648_){
_start:
{
lean_object* v_res_649_; 
v_res_649_ = l_Std_Time_PlainDate_addMonthsClip(v_date_647_, v_months_648_);
lean_dec(v_months_648_);
return v_res_649_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_subMonthsClip(lean_object* v_date_650_, lean_object* v_months_651_){
_start:
{
lean_object* v___x_652_; lean_object* v___x_653_; 
v___x_652_ = lean_int_neg(v_months_651_);
v___x_653_ = l_Std_Time_PlainDate_addMonthsClip(v_date_650_, v___x_652_);
lean_dec(v___x_652_);
return v___x_653_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_subMonthsClip___boxed(lean_object* v_date_654_, lean_object* v_months_655_){
_start:
{
lean_object* v_res_656_; 
v_res_656_ = l_Std_Time_PlainDate_subMonthsClip(v_date_654_, v_months_655_);
lean_dec(v_months_655_);
return v_res_656_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_rollOver___closed__0(void){
_start:
{
lean_object* v___x_657_; lean_object* v___x_658_; 
v___x_657_ = lean_unsigned_to_nat(30u);
v___x_658_ = lean_nat_to_int(v___x_657_);
return v___x_658_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_rollOver___closed__1(void){
_start:
{
lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; 
v___x_659_ = lean_obj_once(&l_Std_Time_PlainDate_rollOver___closed__0, &l_Std_Time_PlainDate_rollOver___closed__0_once, _init_l_Std_Time_PlainDate_rollOver___closed__0);
v___x_660_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_661_ = lean_int_add(v___x_660_, v___x_659_);
return v___x_661_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_rollOver___closed__2(void){
_start:
{
lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; 
v___x_662_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_663_ = lean_obj_once(&l_Std_Time_PlainDate_rollOver___closed__1, &l_Std_Time_PlainDate_rollOver___closed__1_once, _init_l_Std_Time_PlainDate_rollOver___closed__1);
v___x_664_ = lean_int_sub(v___x_663_, v___x_662_);
return v___x_664_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_rollOver___closed__3(void){
_start:
{
lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v_range_667_; 
v___x_665_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_666_ = lean_obj_once(&l_Std_Time_PlainDate_rollOver___closed__2, &l_Std_Time_PlainDate_rollOver___closed__2_once, _init_l_Std_Time_PlainDate_rollOver___closed__2);
v_range_667_ = lean_int_add(v___x_666_, v___x_665_);
return v_range_667_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_rollOver___closed__4(void){
_start:
{
lean_object* v_range_668_; lean_object* v___x_669_; lean_object* v___x_670_; 
v_range_668_ = lean_obj_once(&l_Std_Time_PlainDate_rollOver___closed__3, &l_Std_Time_PlainDate_rollOver___closed__3_once, _init_l_Std_Time_PlainDate_rollOver___closed__3);
v___x_669_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__5, &l_Std_Time_instInhabitedPlainDate___closed__5_once, _init_l_Std_Time_instInhabitedPlainDate___closed__5);
v___x_670_ = lean_int_emod(v___x_669_, v_range_668_);
return v___x_670_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_rollOver___closed__5(void){
_start:
{
lean_object* v_range_671_; lean_object* v___x_672_; lean_object* v___x_673_; 
v_range_671_ = lean_obj_once(&l_Std_Time_PlainDate_rollOver___closed__3, &l_Std_Time_PlainDate_rollOver___closed__3_once, _init_l_Std_Time_PlainDate_rollOver___closed__3);
v___x_672_ = lean_obj_once(&l_Std_Time_PlainDate_rollOver___closed__4, &l_Std_Time_PlainDate_rollOver___closed__4_once, _init_l_Std_Time_PlainDate_rollOver___closed__4);
v___x_673_ = lean_int_add(v___x_672_, v_range_671_);
return v___x_673_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_rollOver___closed__6(void){
_start:
{
lean_object* v_range_674_; lean_object* v___x_675_; lean_object* v___x_676_; 
v_range_674_ = lean_obj_once(&l_Std_Time_PlainDate_rollOver___closed__3, &l_Std_Time_PlainDate_rollOver___closed__3_once, _init_l_Std_Time_PlainDate_rollOver___closed__3);
v___x_675_ = lean_obj_once(&l_Std_Time_PlainDate_rollOver___closed__5, &l_Std_Time_PlainDate_rollOver___closed__5_once, _init_l_Std_Time_PlainDate_rollOver___closed__5);
v___x_676_ = lean_int_emod(v___x_675_, v_range_674_);
return v___x_676_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_rollOver___closed__7(void){
_start:
{
lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; 
v___x_677_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_678_ = lean_obj_once(&l_Std_Time_PlainDate_rollOver___closed__6, &l_Std_Time_PlainDate_rollOver___closed__6_once, _init_l_Std_Time_PlainDate_rollOver___closed__6);
v___x_679_ = lean_int_add(v___x_678_, v___x_677_);
return v___x_679_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_rollOver(lean_object* v_year_680_, lean_object* v_month_681_, lean_object* v_day_682_){
_start:
{
lean_object* v___y_684_; lean_object* v___x_690_; uint8_t v___y_692_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; uint8_t v___x_700_; 
v___x_690_ = lean_obj_once(&l_Std_Time_PlainDate_rollOver___closed__7, &l_Std_Time_PlainDate_rollOver___closed__7_once, _init_l_Std_Time_PlainDate_rollOver___closed__7);
v___x_697_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0);
v___x_698_ = lean_int_mod(v_year_680_, v___x_697_);
v___x_699_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__25, &l_Std_Time_instReprPlainDate_repr___redArg___closed__25_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__25);
v___x_700_ = lean_int_dec_eq(v___x_698_, v___x_699_);
lean_dec(v___x_698_);
if (v___x_700_ == 0)
{
v___y_692_ = v___x_700_;
goto v___jp_691_;
}
else
{
lean_object* v___x_701_; lean_object* v___x_702_; uint8_t v___x_703_; 
v___x_701_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1);
v___x_702_ = lean_int_mod(v_year_680_, v___x_701_);
v___x_703_ = lean_int_dec_eq(v___x_702_, v___x_699_);
lean_dec(v___x_702_);
if (v___x_703_ == 0)
{
v___y_692_ = v___x_700_;
goto v___jp_691_;
}
else
{
lean_object* v___x_704_; lean_object* v___x_705_; uint8_t v___x_706_; 
v___x_704_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2);
v___x_705_ = lean_int_mod(v_year_680_, v___x_704_);
v___x_706_ = lean_int_dec_eq(v___x_705_, v___x_699_);
lean_dec(v___x_705_);
v___y_692_ = v___x_706_;
goto v___jp_691_;
}
}
v___jp_683_:
{
lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v_dateDays_687_; lean_object* v___x_688_; lean_object* v___x_689_; 
v___x_685_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_686_ = lean_int_sub(v_day_682_, v___x_685_);
v_dateDays_687_ = l_Std_Time_PlainDate_toEpochDay(v___y_684_);
v___x_688_ = lean_int_add(v_dateDays_687_, v___x_686_);
lean_dec(v___x_686_);
lean_dec(v_dateDays_687_);
v___x_689_ = l_Std_Time_PlainDate_ofEpochDay(v___x_688_);
lean_dec(v___x_688_);
return v___x_689_;
}
v___jp_691_:
{
lean_object* v_max_693_; uint8_t v___x_694_; 
v_max_693_ = l_Std_Time_Month_Ordinal_days(v___y_692_, v_month_681_);
v___x_694_ = lean_int_dec_lt(v_max_693_, v___x_690_);
if (v___x_694_ == 0)
{
lean_object* v___x_695_; 
lean_dec(v_max_693_);
v___x_695_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_695_, 0, v_year_680_);
lean_ctor_set(v___x_695_, 1, v_month_681_);
lean_ctor_set(v___x_695_, 2, v___x_690_);
v___y_684_ = v___x_695_;
goto v___jp_683_;
}
else
{
lean_object* v___x_696_; 
v___x_696_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_696_, 0, v_year_680_);
lean_ctor_set(v___x_696_, 1, v_month_681_);
lean_ctor_set(v___x_696_, 2, v_max_693_);
v___y_684_ = v___x_696_;
goto v___jp_683_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_rollOver___boxed(lean_object* v_year_707_, lean_object* v_month_708_, lean_object* v_day_709_){
_start:
{
lean_object* v_res_710_; 
v_res_710_ = l_Std_Time_PlainDate_rollOver(v_year_707_, v_month_708_, v_day_709_);
lean_dec(v_day_709_);
return v_res_710_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_withYearClip(lean_object* v_dt_711_, lean_object* v_year_712_){
_start:
{
lean_object* v_month_713_; lean_object* v_day_714_; lean_object* v___x_716_; uint8_t v_isShared_717_; uint8_t v_isSharedCheck_738_; 
v_month_713_ = lean_ctor_get(v_dt_711_, 1);
v_day_714_ = lean_ctor_get(v_dt_711_, 2);
v_isSharedCheck_738_ = !lean_is_exclusive(v_dt_711_);
if (v_isSharedCheck_738_ == 0)
{
lean_object* v_unused_739_; 
v_unused_739_ = lean_ctor_get(v_dt_711_, 0);
lean_dec(v_unused_739_);
v___x_716_ = v_dt_711_;
v_isShared_717_ = v_isSharedCheck_738_;
goto v_resetjp_715_;
}
else
{
lean_inc(v_day_714_);
lean_inc(v_month_713_);
lean_dec(v_dt_711_);
v___x_716_ = lean_box(0);
v_isShared_717_ = v_isSharedCheck_738_;
goto v_resetjp_715_;
}
v_resetjp_715_:
{
uint8_t v___y_719_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; uint8_t v___x_731_; 
v___x_728_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0);
v___x_729_ = lean_int_mod(v_year_712_, v___x_728_);
v___x_730_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__25, &l_Std_Time_instReprPlainDate_repr___redArg___closed__25_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__25);
v___x_731_ = lean_int_dec_eq(v___x_729_, v___x_730_);
lean_dec(v___x_729_);
if (v___x_731_ == 0)
{
v___y_719_ = v___x_731_;
goto v___jp_718_;
}
else
{
lean_object* v___x_732_; lean_object* v___x_733_; uint8_t v___x_734_; 
v___x_732_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1);
v___x_733_ = lean_int_mod(v_year_712_, v___x_732_);
v___x_734_ = lean_int_dec_eq(v___x_733_, v___x_730_);
lean_dec(v___x_733_);
if (v___x_734_ == 0)
{
v___y_719_ = v___x_731_;
goto v___jp_718_;
}
else
{
lean_object* v___x_735_; lean_object* v___x_736_; uint8_t v___x_737_; 
v___x_735_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2);
v___x_736_ = lean_int_mod(v_year_712_, v___x_735_);
v___x_737_ = lean_int_dec_eq(v___x_736_, v___x_730_);
lean_dec(v___x_736_);
v___y_719_ = v___x_737_;
goto v___jp_718_;
}
}
v___jp_718_:
{
lean_object* v_max_720_; uint8_t v___x_721_; 
v_max_720_ = l_Std_Time_Month_Ordinal_days(v___y_719_, v_month_713_);
v___x_721_ = lean_int_dec_lt(v_max_720_, v_day_714_);
if (v___x_721_ == 0)
{
lean_object* v___x_723_; 
lean_dec(v_max_720_);
if (v_isShared_717_ == 0)
{
lean_ctor_set(v___x_716_, 0, v_year_712_);
v___x_723_ = v___x_716_;
goto v_reusejp_722_;
}
else
{
lean_object* v_reuseFailAlloc_724_; 
v_reuseFailAlloc_724_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_724_, 0, v_year_712_);
lean_ctor_set(v_reuseFailAlloc_724_, 1, v_month_713_);
lean_ctor_set(v_reuseFailAlloc_724_, 2, v_day_714_);
v___x_723_ = v_reuseFailAlloc_724_;
goto v_reusejp_722_;
}
v_reusejp_722_:
{
return v___x_723_;
}
}
else
{
lean_object* v___x_726_; 
lean_dec(v_day_714_);
if (v_isShared_717_ == 0)
{
lean_ctor_set(v___x_716_, 2, v_max_720_);
lean_ctor_set(v___x_716_, 0, v_year_712_);
v___x_726_ = v___x_716_;
goto v_reusejp_725_;
}
else
{
lean_object* v_reuseFailAlloc_727_; 
v_reuseFailAlloc_727_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_727_, 0, v_year_712_);
lean_ctor_set(v_reuseFailAlloc_727_, 1, v_month_713_);
lean_ctor_set(v_reuseFailAlloc_727_, 2, v_max_720_);
v___x_726_ = v_reuseFailAlloc_727_;
goto v_reusejp_725_;
}
v_reusejp_725_:
{
return v___x_726_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_withYearRollOver(lean_object* v_dt_740_, lean_object* v_year_741_){
_start:
{
lean_object* v_month_742_; lean_object* v_day_743_; lean_object* v___x_744_; 
v_month_742_ = lean_ctor_get(v_dt_740_, 1);
lean_inc(v_month_742_);
v_day_743_ = lean_ctor_get(v_dt_740_, 2);
lean_inc(v_day_743_);
lean_dec_ref(v_dt_740_);
v___x_744_ = l_Std_Time_PlainDate_rollOver(v_year_741_, v_month_742_, v_day_743_);
lean_dec(v_day_743_);
return v___x_744_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_addMonthsRollOver(lean_object* v_date_745_, lean_object* v_months_746_){
_start:
{
lean_object* v_year_747_; lean_object* v_month_748_; lean_object* v_day_749_; lean_object* v___x_751_; uint8_t v_isShared_752_; uint8_t v_isSharedCheck_782_; 
v_year_747_ = lean_ctor_get(v_date_745_, 0);
v_month_748_ = lean_ctor_get(v_date_745_, 1);
v_day_749_ = lean_ctor_get(v_date_745_, 2);
v_isSharedCheck_782_ = !lean_is_exclusive(v_date_745_);
if (v_isSharedCheck_782_ == 0)
{
v___x_751_ = v_date_745_;
v_isShared_752_ = v_isSharedCheck_782_;
goto v_resetjp_750_;
}
else
{
lean_inc(v_day_749_);
lean_inc(v_month_748_);
lean_inc(v_year_747_);
lean_dec(v_date_745_);
v___x_751_ = lean_box(0);
v_isShared_752_ = v_isSharedCheck_782_;
goto v_resetjp_750_;
}
v_resetjp_750_:
{
lean_object* v___y_754_; lean_object* v___x_761_; uint8_t v___y_763_; lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; uint8_t v___x_775_; 
v___x_761_ = lean_obj_once(&l_Std_Time_PlainDate_rollOver___closed__7, &l_Std_Time_PlainDate_rollOver___closed__7_once, _init_l_Std_Time_PlainDate_rollOver___closed__7);
v___x_772_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0);
v___x_773_ = lean_int_mod(v_year_747_, v___x_772_);
v___x_774_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__25, &l_Std_Time_instReprPlainDate_repr___redArg___closed__25_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__25);
v___x_775_ = lean_int_dec_eq(v___x_773_, v___x_774_);
lean_dec(v___x_773_);
if (v___x_775_ == 0)
{
v___y_763_ = v___x_775_;
goto v___jp_762_;
}
else
{
lean_object* v___x_776_; lean_object* v___x_777_; uint8_t v___x_778_; 
v___x_776_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1);
v___x_777_ = lean_int_mod(v_year_747_, v___x_776_);
v___x_778_ = lean_int_dec_eq(v___x_777_, v___x_774_);
lean_dec(v___x_777_);
if (v___x_778_ == 0)
{
v___y_763_ = v___x_775_;
goto v___jp_762_;
}
else
{
lean_object* v___x_779_; lean_object* v___x_780_; uint8_t v___x_781_; 
v___x_779_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2);
v___x_780_ = lean_int_mod(v_year_747_, v___x_779_);
v___x_781_ = lean_int_dec_eq(v___x_780_, v___x_774_);
lean_dec(v___x_780_);
v___y_763_ = v___x_781_;
goto v___jp_762_;
}
}
v___jp_753_:
{
lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v_dateDays_758_; lean_object* v___x_759_; lean_object* v___x_760_; 
v___x_755_ = l_Std_Time_PlainDate_addMonthsClip(v___y_754_, v_months_746_);
v___x_756_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_757_ = lean_int_sub(v_day_749_, v___x_756_);
lean_dec(v_day_749_);
v_dateDays_758_ = l_Std_Time_PlainDate_toEpochDay(v___x_755_);
v___x_759_ = lean_int_add(v_dateDays_758_, v___x_757_);
lean_dec(v___x_757_);
lean_dec(v_dateDays_758_);
v___x_760_ = l_Std_Time_PlainDate_ofEpochDay(v___x_759_);
lean_dec(v___x_759_);
return v___x_760_;
}
v___jp_762_:
{
lean_object* v_max_764_; uint8_t v___x_765_; 
v_max_764_ = l_Std_Time_Month_Ordinal_days(v___y_763_, v_month_748_);
v___x_765_ = lean_int_dec_lt(v_max_764_, v___x_761_);
if (v___x_765_ == 0)
{
lean_object* v___x_767_; 
lean_dec(v_max_764_);
if (v_isShared_752_ == 0)
{
lean_ctor_set(v___x_751_, 2, v___x_761_);
v___x_767_ = v___x_751_;
goto v_reusejp_766_;
}
else
{
lean_object* v_reuseFailAlloc_768_; 
v_reuseFailAlloc_768_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_768_, 0, v_year_747_);
lean_ctor_set(v_reuseFailAlloc_768_, 1, v_month_748_);
lean_ctor_set(v_reuseFailAlloc_768_, 2, v___x_761_);
v___x_767_ = v_reuseFailAlloc_768_;
goto v_reusejp_766_;
}
v_reusejp_766_:
{
v___y_754_ = v___x_767_;
goto v___jp_753_;
}
}
else
{
lean_object* v___x_770_; 
if (v_isShared_752_ == 0)
{
lean_ctor_set(v___x_751_, 2, v_max_764_);
v___x_770_ = v___x_751_;
goto v_reusejp_769_;
}
else
{
lean_object* v_reuseFailAlloc_771_; 
v_reuseFailAlloc_771_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_771_, 0, v_year_747_);
lean_ctor_set(v_reuseFailAlloc_771_, 1, v_month_748_);
lean_ctor_set(v_reuseFailAlloc_771_, 2, v_max_764_);
v___x_770_ = v_reuseFailAlloc_771_;
goto v_reusejp_769_;
}
v_reusejp_769_:
{
v___y_754_ = v___x_770_;
goto v___jp_753_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_addMonthsRollOver___boxed(lean_object* v_date_783_, lean_object* v_months_784_){
_start:
{
lean_object* v_res_785_; 
v_res_785_ = l_Std_Time_PlainDate_addMonthsRollOver(v_date_783_, v_months_784_);
lean_dec(v_months_784_);
return v_res_785_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_subMonthsRollOver(lean_object* v_date_786_, lean_object* v_months_787_){
_start:
{
lean_object* v___x_788_; lean_object* v___x_789_; 
v___x_788_ = lean_int_neg(v_months_787_);
v___x_789_ = l_Std_Time_PlainDate_addMonthsRollOver(v_date_786_, v___x_788_);
lean_dec(v___x_788_);
return v___x_789_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_subMonthsRollOver___boxed(lean_object* v_date_790_, lean_object* v_months_791_){
_start:
{
lean_object* v_res_792_; 
v_res_792_ = l_Std_Time_PlainDate_subMonthsRollOver(v_date_790_, v_months_791_);
lean_dec(v_months_791_);
return v_res_792_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_addYearsRollOver(lean_object* v_date_793_, lean_object* v_years_794_){
_start:
{
lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; 
v___x_795_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__2, &l_Std_Time_PlainDate_ofEpochDay___closed__2_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__2);
v___x_796_ = lean_int_mul(v_years_794_, v___x_795_);
v___x_797_ = l_Std_Time_PlainDate_addMonthsRollOver(v_date_793_, v___x_796_);
lean_dec(v___x_796_);
return v___x_797_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_addYearsRollOver___boxed(lean_object* v_date_798_, lean_object* v_years_799_){
_start:
{
lean_object* v_res_800_; 
v_res_800_ = l_Std_Time_PlainDate_addYearsRollOver(v_date_798_, v_years_799_);
lean_dec(v_years_799_);
return v_res_800_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_subYearsRollOver(lean_object* v_date_801_, lean_object* v_years_802_){
_start:
{
lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; 
v___x_803_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__2, &l_Std_Time_PlainDate_ofEpochDay___closed__2_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__2);
v___x_804_ = lean_int_mul(v_years_802_, v___x_803_);
v___x_805_ = lean_int_neg(v___x_804_);
lean_dec(v___x_804_);
v___x_806_ = l_Std_Time_PlainDate_addMonthsRollOver(v_date_801_, v___x_805_);
lean_dec(v___x_805_);
return v___x_806_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_subYearsRollOver___boxed(lean_object* v_date_807_, lean_object* v_years_808_){
_start:
{
lean_object* v_res_809_; 
v_res_809_ = l_Std_Time_PlainDate_subYearsRollOver(v_date_807_, v_years_808_);
lean_dec(v_years_808_);
return v_res_809_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_addYearsClip(lean_object* v_date_810_, lean_object* v_years_811_){
_start:
{
lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; 
v___x_812_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__2, &l_Std_Time_PlainDate_ofEpochDay___closed__2_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__2);
v___x_813_ = lean_int_mul(v_years_811_, v___x_812_);
v___x_814_ = l_Std_Time_PlainDate_addMonthsClip(v_date_810_, v___x_813_);
lean_dec(v___x_813_);
return v___x_814_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_addYearsClip___boxed(lean_object* v_date_815_, lean_object* v_years_816_){
_start:
{
lean_object* v_res_817_; 
v_res_817_ = l_Std_Time_PlainDate_addYearsClip(v_date_815_, v_years_816_);
lean_dec(v_years_816_);
return v_res_817_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_subYearsClip(lean_object* v_date_818_, lean_object* v_years_819_){
_start:
{
lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; 
v___x_820_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__2, &l_Std_Time_PlainDate_ofEpochDay___closed__2_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__2);
v___x_821_ = lean_int_mul(v_years_819_, v___x_820_);
v___x_822_ = lean_int_neg(v___x_821_);
lean_dec(v___x_821_);
v___x_823_ = l_Std_Time_PlainDate_addMonthsClip(v_date_818_, v___x_822_);
lean_dec(v___x_822_);
return v___x_823_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_subYearsClip___boxed(lean_object* v_date_824_, lean_object* v_years_825_){
_start:
{
lean_object* v_res_826_; 
v_res_826_ = l_Std_Time_PlainDate_subYearsClip(v_date_824_, v_years_825_);
lean_dec(v_years_825_);
return v_res_826_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_withDaysClip(lean_object* v_dt_827_, lean_object* v_days_828_){
_start:
{
lean_object* v_year_829_; lean_object* v_month_830_; lean_object* v___x_832_; uint8_t v_isShared_833_; uint8_t v_isSharedCheck_854_; 
v_year_829_ = lean_ctor_get(v_dt_827_, 0);
v_month_830_ = lean_ctor_get(v_dt_827_, 1);
v_isSharedCheck_854_ = !lean_is_exclusive(v_dt_827_);
if (v_isSharedCheck_854_ == 0)
{
lean_object* v_unused_855_; 
v_unused_855_ = lean_ctor_get(v_dt_827_, 2);
lean_dec(v_unused_855_);
v___x_832_ = v_dt_827_;
v_isShared_833_ = v_isSharedCheck_854_;
goto v_resetjp_831_;
}
else
{
lean_inc(v_month_830_);
lean_inc(v_year_829_);
lean_dec(v_dt_827_);
v___x_832_ = lean_box(0);
v_isShared_833_ = v_isSharedCheck_854_;
goto v_resetjp_831_;
}
v_resetjp_831_:
{
uint8_t v___y_835_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; uint8_t v___x_847_; 
v___x_844_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0);
v___x_845_ = lean_int_mod(v_year_829_, v___x_844_);
v___x_846_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__25, &l_Std_Time_instReprPlainDate_repr___redArg___closed__25_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__25);
v___x_847_ = lean_int_dec_eq(v___x_845_, v___x_846_);
lean_dec(v___x_845_);
if (v___x_847_ == 0)
{
v___y_835_ = v___x_847_;
goto v___jp_834_;
}
else
{
lean_object* v___x_848_; lean_object* v___x_849_; uint8_t v___x_850_; 
v___x_848_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1);
v___x_849_ = lean_int_mod(v_year_829_, v___x_848_);
v___x_850_ = lean_int_dec_eq(v___x_849_, v___x_846_);
lean_dec(v___x_849_);
if (v___x_850_ == 0)
{
v___y_835_ = v___x_847_;
goto v___jp_834_;
}
else
{
lean_object* v___x_851_; lean_object* v___x_852_; uint8_t v___x_853_; 
v___x_851_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2);
v___x_852_ = lean_int_mod(v_year_829_, v___x_851_);
v___x_853_ = lean_int_dec_eq(v___x_852_, v___x_846_);
lean_dec(v___x_852_);
v___y_835_ = v___x_853_;
goto v___jp_834_;
}
}
v___jp_834_:
{
lean_object* v_max_836_; uint8_t v___x_837_; 
v_max_836_ = l_Std_Time_Month_Ordinal_days(v___y_835_, v_month_830_);
v___x_837_ = lean_int_dec_lt(v_max_836_, v_days_828_);
if (v___x_837_ == 0)
{
lean_object* v___x_839_; 
lean_dec(v_max_836_);
if (v_isShared_833_ == 0)
{
lean_ctor_set(v___x_832_, 2, v_days_828_);
v___x_839_ = v___x_832_;
goto v_reusejp_838_;
}
else
{
lean_object* v_reuseFailAlloc_840_; 
v_reuseFailAlloc_840_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_840_, 0, v_year_829_);
lean_ctor_set(v_reuseFailAlloc_840_, 1, v_month_830_);
lean_ctor_set(v_reuseFailAlloc_840_, 2, v_days_828_);
v___x_839_ = v_reuseFailAlloc_840_;
goto v_reusejp_838_;
}
v_reusejp_838_:
{
return v___x_839_;
}
}
else
{
lean_object* v___x_842_; 
lean_dec(v_days_828_);
if (v_isShared_833_ == 0)
{
lean_ctor_set(v___x_832_, 2, v_max_836_);
v___x_842_ = v___x_832_;
goto v_reusejp_841_;
}
else
{
lean_object* v_reuseFailAlloc_843_; 
v_reuseFailAlloc_843_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_843_, 0, v_year_829_);
lean_ctor_set(v_reuseFailAlloc_843_, 1, v_month_830_);
lean_ctor_set(v_reuseFailAlloc_843_, 2, v_max_836_);
v___x_842_ = v_reuseFailAlloc_843_;
goto v_reusejp_841_;
}
v_reusejp_841_:
{
return v___x_842_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_withDaysRollOver(lean_object* v_dt_856_, lean_object* v_days_857_){
_start:
{
lean_object* v_year_858_; lean_object* v_month_859_; lean_object* v___x_860_; 
v_year_858_ = lean_ctor_get(v_dt_856_, 0);
lean_inc(v_year_858_);
v_month_859_ = lean_ctor_get(v_dt_856_, 1);
lean_inc(v_month_859_);
lean_dec_ref(v_dt_856_);
v___x_860_ = l_Std_Time_PlainDate_rollOver(v_year_858_, v_month_859_, v_days_857_);
return v___x_860_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_withDaysRollOver___boxed(lean_object* v_dt_861_, lean_object* v_days_862_){
_start:
{
lean_object* v_res_863_; 
v_res_863_ = l_Std_Time_PlainDate_withDaysRollOver(v_dt_861_, v_days_862_);
lean_dec(v_days_862_);
return v_res_863_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_withMonthClip(lean_object* v_dt_864_, lean_object* v_month_865_){
_start:
{
lean_object* v_year_866_; lean_object* v_day_867_; lean_object* v___x_869_; uint8_t v_isShared_870_; uint8_t v_isSharedCheck_891_; 
v_year_866_ = lean_ctor_get(v_dt_864_, 0);
v_day_867_ = lean_ctor_get(v_dt_864_, 2);
v_isSharedCheck_891_ = !lean_is_exclusive(v_dt_864_);
if (v_isSharedCheck_891_ == 0)
{
lean_object* v_unused_892_; 
v_unused_892_ = lean_ctor_get(v_dt_864_, 1);
lean_dec(v_unused_892_);
v___x_869_ = v_dt_864_;
v_isShared_870_ = v_isSharedCheck_891_;
goto v_resetjp_868_;
}
else
{
lean_inc(v_day_867_);
lean_inc(v_year_866_);
lean_dec(v_dt_864_);
v___x_869_ = lean_box(0);
v_isShared_870_ = v_isSharedCheck_891_;
goto v_resetjp_868_;
}
v_resetjp_868_:
{
uint8_t v___y_872_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; uint8_t v___x_884_; 
v___x_881_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0);
v___x_882_ = lean_int_mod(v_year_866_, v___x_881_);
v___x_883_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__25, &l_Std_Time_instReprPlainDate_repr___redArg___closed__25_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__25);
v___x_884_ = lean_int_dec_eq(v___x_882_, v___x_883_);
lean_dec(v___x_882_);
if (v___x_884_ == 0)
{
v___y_872_ = v___x_884_;
goto v___jp_871_;
}
else
{
lean_object* v___x_885_; lean_object* v___x_886_; uint8_t v___x_887_; 
v___x_885_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1);
v___x_886_ = lean_int_mod(v_year_866_, v___x_885_);
v___x_887_ = lean_int_dec_eq(v___x_886_, v___x_883_);
lean_dec(v___x_886_);
if (v___x_887_ == 0)
{
v___y_872_ = v___x_884_;
goto v___jp_871_;
}
else
{
lean_object* v___x_888_; lean_object* v___x_889_; uint8_t v___x_890_; 
v___x_888_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2);
v___x_889_ = lean_int_mod(v_year_866_, v___x_888_);
v___x_890_ = lean_int_dec_eq(v___x_889_, v___x_883_);
lean_dec(v___x_889_);
v___y_872_ = v___x_890_;
goto v___jp_871_;
}
}
v___jp_871_:
{
lean_object* v_max_873_; uint8_t v___x_874_; 
v_max_873_ = l_Std_Time_Month_Ordinal_days(v___y_872_, v_month_865_);
v___x_874_ = lean_int_dec_lt(v_max_873_, v_day_867_);
if (v___x_874_ == 0)
{
lean_object* v___x_876_; 
lean_dec(v_max_873_);
if (v_isShared_870_ == 0)
{
lean_ctor_set(v___x_869_, 1, v_month_865_);
v___x_876_ = v___x_869_;
goto v_reusejp_875_;
}
else
{
lean_object* v_reuseFailAlloc_877_; 
v_reuseFailAlloc_877_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_877_, 0, v_year_866_);
lean_ctor_set(v_reuseFailAlloc_877_, 1, v_month_865_);
lean_ctor_set(v_reuseFailAlloc_877_, 2, v_day_867_);
v___x_876_ = v_reuseFailAlloc_877_;
goto v_reusejp_875_;
}
v_reusejp_875_:
{
return v___x_876_;
}
}
else
{
lean_object* v___x_879_; 
lean_dec(v_day_867_);
if (v_isShared_870_ == 0)
{
lean_ctor_set(v___x_869_, 2, v_max_873_);
lean_ctor_set(v___x_869_, 1, v_month_865_);
v___x_879_ = v___x_869_;
goto v_reusejp_878_;
}
else
{
lean_object* v_reuseFailAlloc_880_; 
v_reuseFailAlloc_880_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_880_, 0, v_year_866_);
lean_ctor_set(v_reuseFailAlloc_880_, 1, v_month_865_);
lean_ctor_set(v_reuseFailAlloc_880_, 2, v_max_873_);
v___x_879_ = v_reuseFailAlloc_880_;
goto v_reusejp_878_;
}
v_reusejp_878_:
{
return v___x_879_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_withMonthRollOver(lean_object* v_dt_893_, lean_object* v_month_894_){
_start:
{
lean_object* v_year_895_; lean_object* v_day_896_; lean_object* v___x_897_; 
v_year_895_ = lean_ctor_get(v_dt_893_, 0);
lean_inc(v_year_895_);
v_day_896_ = lean_ctor_get(v_dt_893_, 2);
lean_inc(v_day_896_);
lean_dec_ref(v_dt_893_);
v___x_897_ = l_Std_Time_PlainDate_rollOver(v_year_895_, v_month_894_, v_day_896_);
lean_dec(v_day_896_);
return v___x_897_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_weekday___closed__0(void){
_start:
{
lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; 
v___x_898_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_899_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__8, &l_Std_Time_instReprPlainDate_repr___redArg___closed__8_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__8);
v___x_900_ = lean_int_sub(v___x_899_, v___x_898_);
return v___x_900_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_weekday___closed__1(void){
_start:
{
lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v_range_903_; 
v___x_901_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_902_ = lean_obj_once(&l_Std_Time_PlainDate_weekday___closed__0, &l_Std_Time_PlainDate_weekday___closed__0_once, _init_l_Std_Time_PlainDate_weekday___closed__0);
v_range_903_ = lean_int_add(v___x_902_, v___x_901_);
return v_range_903_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_weekday___closed__2(void){
_start:
{
lean_object* v___x_904_; lean_object* v___x_905_; 
v___x_904_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0);
v___x_905_ = lean_int_neg(v___x_904_);
return v___x_905_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_weekday___closed__3(void){
_start:
{
lean_object* v___x_906_; lean_object* v___x_907_; 
v___x_906_ = lean_unsigned_to_nat(6u);
v___x_907_ = lean_nat_to_int(v___x_906_);
return v___x_907_;
}
}
LEAN_EXPORT uint8_t l_Std_Time_PlainDate_weekday(lean_object* v_date_908_){
_start:
{
lean_object* v___y_910_; lean_object* v_days_919_; lean_object* v___x_920_; lean_object* v___x_921_; uint8_t v___x_922_; 
v_days_919_ = l_Std_Time_PlainDate_toEpochDay(v_date_908_);
v___x_920_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0);
v___x_921_ = lean_obj_once(&l_Std_Time_PlainDate_weekday___closed__2, &l_Std_Time_PlainDate_weekday___closed__2_once, _init_l_Std_Time_PlainDate_weekday___closed__2);
v___x_922_ = lean_int_dec_le(v___x_921_, v_days_919_);
if (v___x_922_ == 0)
{
lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; 
v___x_923_ = lean_obj_once(&l_Std_Time_PlainDate_ofEpochDay___closed__8, &l_Std_Time_PlainDate_ofEpochDay___closed__8_once, _init_l_Std_Time_PlainDate_ofEpochDay___closed__8);
v___x_924_ = lean_int_add(v_days_919_, v___x_923_);
lean_dec(v_days_919_);
v___x_925_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__8, &l_Std_Time_instReprPlainDate_repr___redArg___closed__8_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__8);
v___x_926_ = lean_int_emod(v___x_924_, v___x_925_);
lean_dec(v___x_924_);
v___x_927_ = lean_obj_once(&l_Std_Time_PlainDate_weekday___closed__3, &l_Std_Time_PlainDate_weekday___closed__3_once, _init_l_Std_Time_PlainDate_weekday___closed__3);
v___x_928_ = lean_int_add(v___x_926_, v___x_927_);
lean_dec(v___x_926_);
v___y_910_ = v___x_928_;
goto v___jp_909_;
}
else
{
lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; 
v___x_929_ = lean_int_add(v_days_919_, v___x_920_);
lean_dec(v_days_919_);
v___x_930_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__8, &l_Std_Time_instReprPlainDate_repr___redArg___closed__8_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__8);
v___x_931_ = lean_int_emod(v___x_929_, v___x_930_);
lean_dec(v___x_929_);
v___y_910_ = v___x_931_;
goto v___jp_909_;
}
v___jp_909_:
{
lean_object* v___x_911_; lean_object* v_range_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; uint8_t v___x_918_; 
v___x_911_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v_range_912_ = lean_obj_once(&l_Std_Time_PlainDate_weekday___closed__1, &l_Std_Time_PlainDate_weekday___closed__1_once, _init_l_Std_Time_PlainDate_weekday___closed__1);
v___x_913_ = lean_int_sub(v___y_910_, v___x_911_);
lean_dec(v___y_910_);
v___x_914_ = lean_int_emod(v___x_913_, v_range_912_);
lean_dec(v___x_913_);
v___x_915_ = lean_int_add(v___x_914_, v_range_912_);
lean_dec(v___x_914_);
v___x_916_ = lean_int_emod(v___x_915_, v_range_912_);
lean_dec(v___x_915_);
v___x_917_ = lean_int_add(v___x_916_, v___x_911_);
lean_dec(v___x_916_);
v___x_918_ = l_Std_Time_Weekday_ofOrdinal(v___x_917_);
lean_dec(v___x_917_);
return v___x_918_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_weekday___boxed(lean_object* v_date_932_){
_start:
{
uint8_t v_res_933_; lean_object* v_r_934_; 
v_res_933_ = l_Std_Time_PlainDate_weekday(v_date_932_);
v_r_934_ = lean_box(v_res_933_);
return v_r_934_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_weekOfMonth___closed__0(void){
_start:
{
lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; 
v___x_935_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_936_ = lean_obj_once(&l_Std_Time_PlainDate_weekday___closed__3, &l_Std_Time_PlainDate_weekday___closed__3_once, _init_l_Std_Time_PlainDate_weekday___closed__3);
v___x_937_ = lean_int_sub(v___x_936_, v___x_935_);
return v___x_937_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_weekOfMonth___closed__1(void){
_start:
{
lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v_range_940_; 
v___x_938_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_939_ = lean_obj_once(&l_Std_Time_PlainDate_weekOfMonth___closed__0, &l_Std_Time_PlainDate_weekOfMonth___closed__0_once, _init_l_Std_Time_PlainDate_weekOfMonth___closed__0);
v_range_940_ = lean_int_add(v___x_939_, v___x_938_);
return v_range_940_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_weekOfMonth(lean_object* v_date_941_, uint8_t v_firstDay_942_){
_start:
{
lean_object* v_year_943_; lean_object* v_month_944_; lean_object* v_day_945_; lean_object* v___x_947_; uint8_t v_isShared_948_; uint8_t v_isSharedCheck_990_; 
v_year_943_ = lean_ctor_get(v_date_941_, 0);
v_month_944_ = lean_ctor_get(v_date_941_, 1);
v_day_945_ = lean_ctor_get(v_date_941_, 2);
v_isSharedCheck_990_ = !lean_is_exclusive(v_date_941_);
if (v_isSharedCheck_990_ == 0)
{
v___x_947_ = v_date_941_;
v_isShared_948_ = v_isSharedCheck_990_;
goto v_resetjp_946_;
}
else
{
lean_inc(v_day_945_);
lean_inc(v_month_944_);
lean_inc(v_year_943_);
lean_dec(v_date_941_);
v___x_947_ = lean_box(0);
v_isShared_948_ = v_isSharedCheck_990_;
goto v_resetjp_946_;
}
v_resetjp_946_:
{
lean_object* v___y_950_; lean_object* v___x_969_; uint8_t v___y_971_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; uint8_t v___x_983_; 
v___x_969_ = lean_obj_once(&l_Std_Time_PlainDate_rollOver___closed__7, &l_Std_Time_PlainDate_rollOver___closed__7_once, _init_l_Std_Time_PlainDate_rollOver___closed__7);
v___x_980_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0);
v___x_981_ = lean_int_mod(v_year_943_, v___x_980_);
v___x_982_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__25, &l_Std_Time_instReprPlainDate_repr___redArg___closed__25_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__25);
v___x_983_ = lean_int_dec_eq(v___x_981_, v___x_982_);
lean_dec(v___x_981_);
if (v___x_983_ == 0)
{
v___y_971_ = v___x_983_;
goto v___jp_970_;
}
else
{
lean_object* v___x_984_; lean_object* v___x_985_; uint8_t v___x_986_; 
v___x_984_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1);
v___x_985_ = lean_int_mod(v_year_943_, v___x_984_);
v___x_986_ = lean_int_dec_eq(v___x_985_, v___x_982_);
lean_dec(v___x_985_);
if (v___x_986_ == 0)
{
v___y_971_ = v___x_983_;
goto v___jp_970_;
}
else
{
lean_object* v___x_987_; lean_object* v___x_988_; uint8_t v___x_989_; 
v___x_987_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2);
v___x_988_ = lean_int_mod(v_year_943_, v___x_987_);
v___x_989_ = lean_int_dec_eq(v___x_988_, v___x_982_);
lean_dec(v___x_988_);
v___y_971_ = v___x_989_;
goto v___jp_970_;
}
}
v___jp_949_:
{
uint8_t v___x_951_; lean_object* v_day1Ord_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v_offset_957_; lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v_range_963_; lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; 
v___x_951_ = l_Std_Time_PlainDate_weekday(v___y_950_);
v_day1Ord_952_ = l_Std_Time_Weekday_toOrdinal(v___x_951_);
v___x_953_ = l_Std_Time_Weekday_toOrdinal(v_firstDay_942_);
v___x_954_ = lean_int_sub(v_day1Ord_952_, v___x_953_);
lean_dec(v___x_953_);
lean_dec(v_day1Ord_952_);
v___x_955_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__8, &l_Std_Time_instReprPlainDate_repr___redArg___closed__8_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__8);
v___x_956_ = lean_int_add(v___x_954_, v___x_955_);
lean_dec(v___x_954_);
v_offset_957_ = lean_int_emod(v___x_956_, v___x_955_);
lean_dec(v___x_956_);
v___x_958_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_959_ = lean_int_sub(v_day_945_, v___x_958_);
lean_dec(v_day_945_);
v___x_960_ = lean_int_add(v___x_959_, v_offset_957_);
lean_dec(v_offset_957_);
lean_dec(v___x_959_);
v___x_961_ = lean_int_ediv(v___x_960_, v___x_955_);
lean_dec(v___x_960_);
v___x_962_ = lean_int_add(v___x_961_, v___x_958_);
lean_dec(v___x_961_);
v_range_963_ = lean_obj_once(&l_Std_Time_PlainDate_weekOfMonth___closed__1, &l_Std_Time_PlainDate_weekOfMonth___closed__1_once, _init_l_Std_Time_PlainDate_weekOfMonth___closed__1);
v___x_964_ = lean_int_sub(v___x_962_, v___x_958_);
lean_dec(v___x_962_);
v___x_965_ = lean_int_emod(v___x_964_, v_range_963_);
lean_dec(v___x_964_);
v___x_966_ = lean_int_add(v___x_965_, v_range_963_);
lean_dec(v___x_965_);
v___x_967_ = lean_int_emod(v___x_966_, v_range_963_);
lean_dec(v___x_966_);
v___x_968_ = lean_int_add(v___x_967_, v___x_958_);
lean_dec(v___x_967_);
return v___x_968_;
}
v___jp_970_:
{
lean_object* v_max_972_; uint8_t v___x_973_; 
v_max_972_ = l_Std_Time_Month_Ordinal_days(v___y_971_, v_month_944_);
v___x_973_ = lean_int_dec_lt(v_max_972_, v___x_969_);
if (v___x_973_ == 0)
{
lean_object* v___x_975_; 
lean_dec(v_max_972_);
if (v_isShared_948_ == 0)
{
lean_ctor_set(v___x_947_, 2, v___x_969_);
v___x_975_ = v___x_947_;
goto v_reusejp_974_;
}
else
{
lean_object* v_reuseFailAlloc_976_; 
v_reuseFailAlloc_976_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_976_, 0, v_year_943_);
lean_ctor_set(v_reuseFailAlloc_976_, 1, v_month_944_);
lean_ctor_set(v_reuseFailAlloc_976_, 2, v___x_969_);
v___x_975_ = v_reuseFailAlloc_976_;
goto v_reusejp_974_;
}
v_reusejp_974_:
{
v___y_950_ = v___x_975_;
goto v___jp_949_;
}
}
else
{
lean_object* v___x_978_; 
if (v_isShared_948_ == 0)
{
lean_ctor_set(v___x_947_, 2, v_max_972_);
v___x_978_ = v___x_947_;
goto v_reusejp_977_;
}
else
{
lean_object* v_reuseFailAlloc_979_; 
v_reuseFailAlloc_979_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_979_, 0, v_year_943_);
lean_ctor_set(v_reuseFailAlloc_979_, 1, v_month_944_);
lean_ctor_set(v_reuseFailAlloc_979_, 2, v_max_972_);
v___x_978_ = v_reuseFailAlloc_979_;
goto v_reusejp_977_;
}
v_reusejp_977_:
{
v___y_950_ = v___x_978_;
goto v___jp_949_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_weekOfMonth___boxed(lean_object* v_date_991_, lean_object* v_firstDay_992_){
_start:
{
uint8_t v_firstDay_boxed_993_; lean_object* v_res_994_; 
v_firstDay_boxed_993_ = lean_unbox(v_firstDay_992_);
v_res_994_ = l_Std_Time_PlainDate_weekOfMonth(v_date_991_, v_firstDay_boxed_993_);
return v_res_994_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_withWeekday(lean_object* v_date_995_, uint8_t v_desiredWeekday_996_){
_start:
{
lean_object* v___y_998_; uint8_t v___x_1002_; lean_object* v_weekday_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; uint8_t v___x_1008_; 
lean_inc_ref(v_date_995_);
v___x_1002_ = l_Std_Time_PlainDate_weekday(v_date_995_);
v_weekday_1003_ = l_Std_Time_Weekday_toOrdinal(v___x_1002_);
v___x_1004_ = l_Std_Time_Weekday_toOrdinal(v_desiredWeekday_996_);
v___x_1005_ = lean_int_neg(v_weekday_1003_);
lean_dec(v_weekday_1003_);
v___x_1006_ = lean_int_add(v___x_1004_, v___x_1005_);
lean_dec(v___x_1005_);
lean_dec(v___x_1004_);
v___x_1007_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__25, &l_Std_Time_instReprPlainDate_repr___redArg___closed__25_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__25);
v___x_1008_ = lean_int_dec_lt(v___x_1006_, v___x_1007_);
if (v___x_1008_ == 0)
{
v___y_998_ = v___x_1006_;
goto v___jp_997_;
}
else
{
lean_object* v___x_1009_; lean_object* v___x_1010_; 
v___x_1009_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__8, &l_Std_Time_instReprPlainDate_repr___redArg___closed__8_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__8);
v___x_1010_ = lean_int_add(v___x_1006_, v___x_1009_);
lean_dec(v___x_1006_);
v___y_998_ = v___x_1010_;
goto v___jp_997_;
}
v___jp_997_:
{
lean_object* v_dateDays_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; 
v_dateDays_999_ = l_Std_Time_PlainDate_toEpochDay(v_date_995_);
v___x_1000_ = lean_int_add(v_dateDays_999_, v___y_998_);
lean_dec(v___y_998_);
lean_dec(v_dateDays_999_);
v___x_1001_ = l_Std_Time_PlainDate_ofEpochDay(v___x_1000_);
lean_dec(v___x_1000_);
return v___x_1001_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_withWeekday___boxed(lean_object* v_date_1011_, lean_object* v_desiredWeekday_1012_){
_start:
{
uint8_t v_desiredWeekday_boxed_1013_; lean_object* v_res_1014_; 
v_desiredWeekday_boxed_1013_ = lean_unbox(v_desiredWeekday_1012_);
v_res_1014_ = l_Std_Time_PlainDate_withWeekday(v_date_1011_, v_desiredWeekday_boxed_1013_);
return v_res_1014_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Date_PlainDate_0__Std_Time_PlainDate_localizedDayOfWeek(uint8_t v_weekday_1015_, uint8_t v_firstDay_1016_){
_start:
{
lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; 
v___x_1017_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__8, &l_Std_Time_instReprPlainDate_repr___redArg___closed__8_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__8);
v___x_1018_ = l_Std_Time_Weekday_toOrdinal(v_weekday_1015_);
v___x_1019_ = l_Std_Time_Weekday_toOrdinal(v_firstDay_1016_);
v___x_1020_ = lean_int_neg(v___x_1019_);
lean_dec(v___x_1019_);
v___x_1021_ = lean_int_add(v___x_1018_, v___x_1020_);
lean_dec(v___x_1020_);
lean_dec(v___x_1018_);
v___x_1022_ = lean_int_emod(v___x_1021_, v___x_1017_);
lean_dec(v___x_1021_);
return v___x_1022_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Date_PlainDate_0__Std_Time_PlainDate_localizedDayOfWeek___boxed(lean_object* v_weekday_1023_, lean_object* v_firstDay_1024_){
_start:
{
uint8_t v_weekday_boxed_1025_; uint8_t v_firstDay_boxed_1026_; lean_object* v_res_1027_; 
v_weekday_boxed_1025_ = lean_unbox(v_weekday_1023_);
v_firstDay_boxed_1026_ = lean_unbox(v_firstDay_1024_);
v_res_1027_ = l___private_Std_Time_Date_PlainDate_0__Std_Time_PlainDate_localizedDayOfWeek(v_weekday_boxed_1025_, v_firstDay_boxed_1026_);
return v_res_1027_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_startOfWeekBasedYear___closed__0(void){
_start:
{
lean_object* v___x_1028_; lean_object* v___x_1029_; 
v___x_1028_ = lean_unsigned_to_nat(11u);
v___x_1029_ = lean_nat_to_int(v___x_1028_);
return v___x_1029_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_startOfWeekBasedYear___closed__1(void){
_start:
{
lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; 
v___x_1030_ = lean_obj_once(&l_Std_Time_PlainDate_startOfWeekBasedYear___closed__0, &l_Std_Time_PlainDate_startOfWeekBasedYear___closed__0_once, _init_l_Std_Time_PlainDate_startOfWeekBasedYear___closed__0);
v___x_1031_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_1032_ = lean_int_add(v___x_1031_, v___x_1030_);
return v___x_1032_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_startOfWeekBasedYear___closed__2(void){
_start:
{
lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; 
v___x_1033_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_1034_ = lean_obj_once(&l_Std_Time_PlainDate_startOfWeekBasedYear___closed__1, &l_Std_Time_PlainDate_startOfWeekBasedYear___closed__1_once, _init_l_Std_Time_PlainDate_startOfWeekBasedYear___closed__1);
v___x_1035_ = lean_int_sub(v___x_1034_, v___x_1033_);
return v___x_1035_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_startOfWeekBasedYear___closed__3(void){
_start:
{
lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v_range_1038_; 
v___x_1036_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_1037_ = lean_obj_once(&l_Std_Time_PlainDate_startOfWeekBasedYear___closed__2, &l_Std_Time_PlainDate_startOfWeekBasedYear___closed__2_once, _init_l_Std_Time_PlainDate_startOfWeekBasedYear___closed__2);
v_range_1038_ = lean_int_add(v___x_1037_, v___x_1036_);
return v_range_1038_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_startOfWeekBasedYear___closed__4(void){
_start:
{
lean_object* v_range_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; 
v_range_1039_ = lean_obj_once(&l_Std_Time_PlainDate_startOfWeekBasedYear___closed__3, &l_Std_Time_PlainDate_startOfWeekBasedYear___closed__3_once, _init_l_Std_Time_PlainDate_startOfWeekBasedYear___closed__3);
v___x_1040_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__5, &l_Std_Time_instInhabitedPlainDate___closed__5_once, _init_l_Std_Time_instInhabitedPlainDate___closed__5);
v___x_1041_ = lean_int_emod(v___x_1040_, v_range_1039_);
return v___x_1041_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_startOfWeekBasedYear___closed__5(void){
_start:
{
lean_object* v_range_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; 
v_range_1042_ = lean_obj_once(&l_Std_Time_PlainDate_startOfWeekBasedYear___closed__3, &l_Std_Time_PlainDate_startOfWeekBasedYear___closed__3_once, _init_l_Std_Time_PlainDate_startOfWeekBasedYear___closed__3);
v___x_1043_ = lean_obj_once(&l_Std_Time_PlainDate_startOfWeekBasedYear___closed__4, &l_Std_Time_PlainDate_startOfWeekBasedYear___closed__4_once, _init_l_Std_Time_PlainDate_startOfWeekBasedYear___closed__4);
v___x_1044_ = lean_int_add(v___x_1043_, v_range_1042_);
return v___x_1044_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_startOfWeekBasedYear___closed__6(void){
_start:
{
lean_object* v_range_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; 
v_range_1045_ = lean_obj_once(&l_Std_Time_PlainDate_startOfWeekBasedYear___closed__3, &l_Std_Time_PlainDate_startOfWeekBasedYear___closed__3_once, _init_l_Std_Time_PlainDate_startOfWeekBasedYear___closed__3);
v___x_1046_ = lean_obj_once(&l_Std_Time_PlainDate_startOfWeekBasedYear___closed__5, &l_Std_Time_PlainDate_startOfWeekBasedYear___closed__5_once, _init_l_Std_Time_PlainDate_startOfWeekBasedYear___closed__5);
v___x_1047_ = lean_int_emod(v___x_1046_, v_range_1045_);
return v___x_1047_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_startOfWeekBasedYear___closed__7(void){
_start:
{
lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; 
v___x_1048_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_1049_ = lean_obj_once(&l_Std_Time_PlainDate_startOfWeekBasedYear___closed__6, &l_Std_Time_PlainDate_startOfWeekBasedYear___closed__6_once, _init_l_Std_Time_PlainDate_startOfWeekBasedYear___closed__6);
v___x_1050_ = lean_int_add(v___x_1049_, v___x_1048_);
return v___x_1050_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_startOfWeekBasedYear(lean_object* v_year_1051_, uint8_t v_firstDay_1052_, lean_object* v_minimalDays_1053_){
_start:
{
lean_object* v___y_1055_; lean_object* v___x_1071_; lean_object* v___x_1072_; uint8_t v___y_1074_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; uint8_t v___x_1082_; 
v___x_1071_ = lean_obj_once(&l_Std_Time_PlainDate_startOfWeekBasedYear___closed__7, &l_Std_Time_PlainDate_startOfWeekBasedYear___closed__7_once, _init_l_Std_Time_PlainDate_startOfWeekBasedYear___closed__7);
v___x_1072_ = lean_obj_once(&l_Std_Time_PlainDate_rollOver___closed__7, &l_Std_Time_PlainDate_rollOver___closed__7_once, _init_l_Std_Time_PlainDate_rollOver___closed__7);
v___x_1079_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__0);
v___x_1080_ = lean_int_mod(v_year_1051_, v___x_1079_);
v___x_1081_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__25, &l_Std_Time_instReprPlainDate_repr___redArg___closed__25_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__25);
v___x_1082_ = lean_int_dec_eq(v___x_1080_, v___x_1081_);
lean_dec(v___x_1080_);
if (v___x_1082_ == 0)
{
v___y_1074_ = v___x_1082_;
goto v___jp_1073_;
}
else
{
lean_object* v___x_1083_; lean_object* v___x_1084_; uint8_t v___x_1085_; 
v___x_1083_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__1);
v___x_1084_ = lean_int_mod(v_year_1051_, v___x_1083_);
v___x_1085_ = lean_int_dec_eq(v___x_1084_, v___x_1081_);
lean_dec(v___x_1084_);
if (v___x_1085_ == 0)
{
v___y_1074_ = v___x_1082_;
goto v___jp_1073_;
}
else
{
lean_object* v___x_1086_; lean_object* v___x_1087_; uint8_t v___x_1088_; 
v___x_1086_ = lean_obj_once(&l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2, &l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2_once, _init_l_Std_Time_PlainDate_ofYearMonthDayClip___closed__2);
v___x_1087_ = lean_int_mod(v_year_1051_, v___x_1086_);
v___x_1088_ = lean_int_dec_eq(v___x_1087_, v___x_1081_);
lean_dec(v___x_1087_);
v___y_1074_ = v___x_1088_;
goto v___jp_1073_;
}
}
v___jp_1054_:
{
uint8_t v___x_1056_; lean_object* v_localDay_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v_dateDays_1064_; lean_object* v___x_1065_; lean_object* v_weekStart_1066_; uint8_t v___x_1067_; 
lean_inc_ref(v___y_1055_);
v___x_1056_ = l_Std_Time_PlainDate_weekday(v___y_1055_);
v_localDay_1057_ = l___private_Std_Time_Date_PlainDate_0__Std_Time_PlainDate_localizedDayOfWeek(v___x_1056_, v_firstDay_1052_);
v___x_1058_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__8, &l_Std_Time_instReprPlainDate_repr___redArg___closed__8_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__8);
v___x_1059_ = lean_int_neg(v_localDay_1057_);
v___x_1060_ = lean_int_add(v___x_1058_, v___x_1059_);
lean_dec(v___x_1059_);
v___x_1061_ = l_Int_toNat(v_localDay_1057_);
lean_dec(v_localDay_1057_);
v___x_1062_ = lean_nat_to_int(v___x_1061_);
v___x_1063_ = lean_int_neg(v___x_1062_);
lean_dec(v___x_1062_);
v_dateDays_1064_ = l_Std_Time_PlainDate_toEpochDay(v___y_1055_);
v___x_1065_ = lean_int_add(v_dateDays_1064_, v___x_1063_);
lean_dec(v___x_1063_);
lean_dec(v_dateDays_1064_);
v_weekStart_1066_ = l_Std_Time_PlainDate_ofEpochDay(v___x_1065_);
lean_dec(v___x_1065_);
v___x_1067_ = lean_int_dec_le(v_minimalDays_1053_, v___x_1060_);
lean_dec(v___x_1060_);
if (v___x_1067_ == 0)
{
lean_object* v_dateDays_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; 
v_dateDays_1068_ = l_Std_Time_PlainDate_toEpochDay(v_weekStart_1066_);
v___x_1069_ = lean_int_add(v_dateDays_1068_, v___x_1058_);
lean_dec(v_dateDays_1068_);
v___x_1070_ = l_Std_Time_PlainDate_ofEpochDay(v___x_1069_);
lean_dec(v___x_1069_);
return v___x_1070_;
}
else
{
return v_weekStart_1066_;
}
}
v___jp_1073_:
{
lean_object* v_max_1075_; uint8_t v___x_1076_; 
v_max_1075_ = l_Std_Time_Month_Ordinal_days(v___y_1074_, v___x_1071_);
v___x_1076_ = lean_int_dec_lt(v_max_1075_, v___x_1072_);
if (v___x_1076_ == 0)
{
lean_object* v___x_1077_; 
lean_dec(v_max_1075_);
v___x_1077_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1077_, 0, v_year_1051_);
lean_ctor_set(v___x_1077_, 1, v___x_1071_);
lean_ctor_set(v___x_1077_, 2, v___x_1072_);
v___y_1055_ = v___x_1077_;
goto v___jp_1054_;
}
else
{
lean_object* v___x_1078_; 
v___x_1078_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1078_, 0, v_year_1051_);
lean_ctor_set(v___x_1078_, 1, v___x_1071_);
lean_ctor_set(v___x_1078_, 2, v_max_1075_);
v___y_1055_ = v___x_1078_;
goto v___jp_1054_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_startOfWeekBasedYear___boxed(lean_object* v_year_1089_, lean_object* v_firstDay_1090_, lean_object* v_minimalDays_1091_){
_start:
{
uint8_t v_firstDay_boxed_1092_; lean_object* v_res_1093_; 
v_firstDay_boxed_1092_ = lean_unbox(v_firstDay_1090_);
v_res_1093_ = l_Std_Time_PlainDate_startOfWeekBasedYear(v_year_1089_, v_firstDay_boxed_1092_, v_minimalDays_1091_);
lean_dec(v_minimalDays_1091_);
return v_res_1093_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_weekOfYear___closed__0(void){
_start:
{
lean_object* v___x_1094_; lean_object* v___x_1095_; 
v___x_1094_ = lean_unsigned_to_nat(370u);
v___x_1095_ = lean_nat_to_int(v___x_1094_);
return v___x_1095_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_weekOfYear___closed__1(void){
_start:
{
lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; 
v___x_1096_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__25, &l_Std_Time_instReprPlainDate_repr___redArg___closed__25_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__25);
v___x_1097_ = lean_obj_once(&l_Std_Time_PlainDate_weekOfYear___closed__0, &l_Std_Time_PlainDate_weekOfYear___closed__0_once, _init_l_Std_Time_PlainDate_weekOfYear___closed__0);
v___x_1098_ = lean_int_sub(v___x_1097_, v___x_1096_);
return v___x_1098_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_weekOfYear___closed__2(void){
_start:
{
lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v_range_1101_; 
v___x_1099_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_1100_ = lean_obj_once(&l_Std_Time_PlainDate_weekOfYear___closed__1, &l_Std_Time_PlainDate_weekOfYear___closed__1_once, _init_l_Std_Time_PlainDate_weekOfYear___closed__1);
v_range_1101_ = lean_int_add(v___x_1100_, v___x_1099_);
return v_range_1101_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_weekOfYear___closed__3(void){
_start:
{
lean_object* v___x_1102_; lean_object* v___x_1103_; 
v___x_1102_ = lean_unsigned_to_nat(52u);
v___x_1103_ = lean_nat_to_int(v___x_1102_);
return v___x_1103_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_weekOfYear___closed__4(void){
_start:
{
lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; 
v___x_1104_ = lean_obj_once(&l_Std_Time_PlainDate_weekOfYear___closed__3, &l_Std_Time_PlainDate_weekOfYear___closed__3_once, _init_l_Std_Time_PlainDate_weekOfYear___closed__3);
v___x_1105_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_1106_ = lean_int_add(v___x_1105_, v___x_1104_);
return v___x_1106_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_weekOfYear___closed__5(void){
_start:
{
lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; 
v___x_1107_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_1108_ = lean_obj_once(&l_Std_Time_PlainDate_weekOfYear___closed__4, &l_Std_Time_PlainDate_weekOfYear___closed__4_once, _init_l_Std_Time_PlainDate_weekOfYear___closed__4);
v___x_1109_ = lean_int_sub(v___x_1108_, v___x_1107_);
return v___x_1109_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_weekOfYear___closed__6(void){
_start:
{
lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v_range_1112_; 
v___x_1110_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_1111_ = lean_obj_once(&l_Std_Time_PlainDate_weekOfYear___closed__5, &l_Std_Time_PlainDate_weekOfYear___closed__5_once, _init_l_Std_Time_PlainDate_weekOfYear___closed__5);
v_range_1112_ = lean_int_add(v___x_1111_, v___x_1110_);
return v_range_1112_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_weekOfYear___closed__7(void){
_start:
{
lean_object* v_range_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; 
v_range_1113_ = lean_obj_once(&l_Std_Time_PlainDate_weekOfYear___closed__6, &l_Std_Time_PlainDate_weekOfYear___closed__6_once, _init_l_Std_Time_PlainDate_weekOfYear___closed__6);
v___x_1114_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__5, &l_Std_Time_instInhabitedPlainDate___closed__5_once, _init_l_Std_Time_instInhabitedPlainDate___closed__5);
v___x_1115_ = lean_int_emod(v___x_1114_, v_range_1113_);
return v___x_1115_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_weekOfYear___closed__8(void){
_start:
{
lean_object* v_range_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; 
v_range_1116_ = lean_obj_once(&l_Std_Time_PlainDate_weekOfYear___closed__6, &l_Std_Time_PlainDate_weekOfYear___closed__6_once, _init_l_Std_Time_PlainDate_weekOfYear___closed__6);
v___x_1117_ = lean_obj_once(&l_Std_Time_PlainDate_weekOfYear___closed__7, &l_Std_Time_PlainDate_weekOfYear___closed__7_once, _init_l_Std_Time_PlainDate_weekOfYear___closed__7);
v___x_1118_ = lean_int_add(v___x_1117_, v_range_1116_);
return v___x_1118_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_weekOfYear___closed__9(void){
_start:
{
lean_object* v_range_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; 
v_range_1119_ = lean_obj_once(&l_Std_Time_PlainDate_weekOfYear___closed__6, &l_Std_Time_PlainDate_weekOfYear___closed__6_once, _init_l_Std_Time_PlainDate_weekOfYear___closed__6);
v___x_1120_ = lean_obj_once(&l_Std_Time_PlainDate_weekOfYear___closed__8, &l_Std_Time_PlainDate_weekOfYear___closed__8_once, _init_l_Std_Time_PlainDate_weekOfYear___closed__8);
v___x_1121_ = lean_int_emod(v___x_1120_, v_range_1119_);
return v___x_1121_;
}
}
static lean_object* _init_l_Std_Time_PlainDate_weekOfYear___closed__10(void){
_start:
{
lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; 
v___x_1122_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_1123_ = lean_obj_once(&l_Std_Time_PlainDate_weekOfYear___closed__9, &l_Std_Time_PlainDate_weekOfYear___closed__9_once, _init_l_Std_Time_PlainDate_weekOfYear___closed__9);
v___x_1124_ = lean_int_add(v___x_1123_, v___x_1122_);
return v___x_1124_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_weekOfYear(lean_object* v_date_1125_, uint8_t v_firstDay_1126_, lean_object* v_minDaysBounded_1127_){
_start:
{
lean_object* v_year_1128_; lean_object* v_thisYearStart_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; uint8_t v___x_1132_; 
v_year_1128_ = lean_ctor_get(v_date_1125_, 0);
lean_inc_n(v_year_1128_, 2);
v_thisYearStart_1129_ = l_Std_Time_PlainDate_startOfWeekBasedYear(v_year_1128_, v_firstDay_1126_, v_minDaysBounded_1127_);
v___x_1130_ = l_Std_Time_PlainDate_toEpochDay(v_date_1125_);
v___x_1131_ = l_Std_Time_PlainDate_toEpochDay(v_thisYearStart_1129_);
v___x_1132_ = lean_int_dec_lt(v___x_1130_, v___x_1131_);
if (v___x_1132_ == 0)
{
lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v_nextYearStart_1135_; lean_object* v___x_1136_; uint8_t v___x_1137_; 
v___x_1133_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_1134_ = lean_int_add(v_year_1128_, v___x_1133_);
lean_dec(v_year_1128_);
v_nextYearStart_1135_ = l_Std_Time_PlainDate_startOfWeekBasedYear(v___x_1134_, v_firstDay_1126_, v_minDaysBounded_1127_);
v___x_1136_ = l_Std_Time_PlainDate_toEpochDay(v_nextYearStart_1135_);
v___x_1137_ = lean_int_dec_le(v___x_1136_, v___x_1130_);
lean_dec(v___x_1136_);
if (v___x_1137_ == 0)
{
lean_object* v_interval_1138_; lean_object* v___x_1139_; lean_object* v_range_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; 
v_interval_1138_ = lean_int_sub(v___x_1130_, v___x_1131_);
lean_dec(v___x_1131_);
lean_dec(v___x_1130_);
v___x_1139_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__25, &l_Std_Time_instReprPlainDate_repr___redArg___closed__25_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__25);
v_range_1140_ = lean_obj_once(&l_Std_Time_PlainDate_weekOfYear___closed__2, &l_Std_Time_PlainDate_weekOfYear___closed__2_once, _init_l_Std_Time_PlainDate_weekOfYear___closed__2);
v___x_1141_ = lean_int_sub(v_interval_1138_, v___x_1139_);
lean_dec(v_interval_1138_);
v___x_1142_ = lean_int_emod(v___x_1141_, v_range_1140_);
lean_dec(v___x_1141_);
v___x_1143_ = lean_int_add(v___x_1142_, v_range_1140_);
lean_dec(v___x_1142_);
v___x_1144_ = lean_int_emod(v___x_1143_, v_range_1140_);
lean_dec(v___x_1143_);
v___x_1145_ = lean_int_add(v___x_1144_, v___x_1139_);
lean_dec(v___x_1144_);
v___x_1146_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__8, &l_Std_Time_instReprPlainDate_repr___redArg___closed__8_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__8);
v___x_1147_ = lean_int_ediv(v___x_1145_, v___x_1146_);
lean_dec(v___x_1145_);
v___x_1148_ = lean_int_add(v___x_1147_, v___x_1133_);
lean_dec(v___x_1147_);
return v___x_1148_;
}
else
{
lean_object* v___x_1149_; 
lean_dec(v___x_1131_);
lean_dec(v___x_1130_);
v___x_1149_ = lean_obj_once(&l_Std_Time_PlainDate_weekOfYear___closed__10, &l_Std_Time_PlainDate_weekOfYear___closed__10_once, _init_l_Std_Time_PlainDate_weekOfYear___closed__10);
return v___x_1149_;
}
}
else
{
lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v_prevYearStart_1152_; lean_object* v___x_1153_; lean_object* v_interval_1154_; lean_object* v___x_1155_; lean_object* v_range_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; 
lean_dec(v___x_1131_);
v___x_1150_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_1151_ = lean_int_sub(v_year_1128_, v___x_1150_);
lean_dec(v_year_1128_);
v_prevYearStart_1152_ = l_Std_Time_PlainDate_startOfWeekBasedYear(v___x_1151_, v_firstDay_1126_, v_minDaysBounded_1127_);
v___x_1153_ = l_Std_Time_PlainDate_toEpochDay(v_prevYearStart_1152_);
v_interval_1154_ = lean_int_sub(v___x_1130_, v___x_1153_);
lean_dec(v___x_1153_);
lean_dec(v___x_1130_);
v___x_1155_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__25, &l_Std_Time_instReprPlainDate_repr___redArg___closed__25_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__25);
v_range_1156_ = lean_obj_once(&l_Std_Time_PlainDate_weekOfYear___closed__2, &l_Std_Time_PlainDate_weekOfYear___closed__2_once, _init_l_Std_Time_PlainDate_weekOfYear___closed__2);
v___x_1157_ = lean_int_sub(v_interval_1154_, v___x_1155_);
lean_dec(v_interval_1154_);
v___x_1158_ = lean_int_emod(v___x_1157_, v_range_1156_);
lean_dec(v___x_1157_);
v___x_1159_ = lean_int_add(v___x_1158_, v_range_1156_);
lean_dec(v___x_1158_);
v___x_1160_ = lean_int_emod(v___x_1159_, v_range_1156_);
lean_dec(v___x_1159_);
v___x_1161_ = lean_int_add(v___x_1160_, v___x_1155_);
lean_dec(v___x_1160_);
v___x_1162_ = lean_obj_once(&l_Std_Time_instReprPlainDate_repr___redArg___closed__8, &l_Std_Time_instReprPlainDate_repr___redArg___closed__8_once, _init_l_Std_Time_instReprPlainDate_repr___redArg___closed__8);
v___x_1163_ = lean_int_ediv(v___x_1161_, v___x_1162_);
lean_dec(v___x_1161_);
v___x_1164_ = lean_int_add(v___x_1163_, v___x_1150_);
lean_dec(v___x_1163_);
return v___x_1164_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_weekOfYear___boxed(lean_object* v_date_1165_, lean_object* v_firstDay_1166_, lean_object* v_minDaysBounded_1167_){
_start:
{
uint8_t v_firstDay_boxed_1168_; lean_object* v_res_1169_; 
v_firstDay_boxed_1168_ = lean_unbox(v_firstDay_1166_);
v_res_1169_ = l_Std_Time_PlainDate_weekOfYear(v_date_1165_, v_firstDay_boxed_1168_, v_minDaysBounded_1167_);
lean_dec(v_minDaysBounded_1167_);
return v_res_1169_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_weekYear(lean_object* v_date_1170_, uint8_t v_firstDay_1171_, lean_object* v_minDays_1172_){
_start:
{
lean_object* v_year_1173_; lean_object* v_thisYearStart_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; uint8_t v___x_1177_; 
v_year_1173_ = lean_ctor_get(v_date_1170_, 0);
lean_inc_n(v_year_1173_, 2);
v_thisYearStart_1174_ = l_Std_Time_PlainDate_startOfWeekBasedYear(v_year_1173_, v_firstDay_1171_, v_minDays_1172_);
v___x_1175_ = l_Std_Time_PlainDate_toEpochDay(v_date_1170_);
v___x_1176_ = l_Std_Time_PlainDate_toEpochDay(v_thisYearStart_1174_);
v___x_1177_ = lean_int_dec_lt(v___x_1175_, v___x_1176_);
lean_dec(v___x_1176_);
if (v___x_1177_ == 0)
{
lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v_nextYearStart_1180_; lean_object* v___x_1181_; uint8_t v___x_1182_; 
v___x_1178_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_1179_ = lean_int_add(v_year_1173_, v___x_1178_);
lean_inc(v___x_1179_);
v_nextYearStart_1180_ = l_Std_Time_PlainDate_startOfWeekBasedYear(v___x_1179_, v_firstDay_1171_, v_minDays_1172_);
v___x_1181_ = l_Std_Time_PlainDate_toEpochDay(v_nextYearStart_1180_);
v___x_1182_ = lean_int_dec_le(v___x_1181_, v___x_1175_);
lean_dec(v___x_1175_);
lean_dec(v___x_1181_);
if (v___x_1182_ == 0)
{
lean_dec(v___x_1179_);
return v_year_1173_;
}
else
{
lean_dec(v_year_1173_);
return v___x_1179_;
}
}
else
{
lean_object* v___x_1183_; lean_object* v___x_1184_; 
lean_dec(v___x_1175_);
v___x_1183_ = lean_obj_once(&l_Std_Time_instInhabitedPlainDate___closed__0, &l_Std_Time_instInhabitedPlainDate___closed__0_once, _init_l_Std_Time_instInhabitedPlainDate___closed__0);
v___x_1184_ = lean_int_sub(v_year_1173_, v___x_1183_);
lean_dec(v_year_1173_);
return v___x_1184_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_weekYear___boxed(lean_object* v_date_1185_, lean_object* v_firstDay_1186_, lean_object* v_minDays_1187_){
_start:
{
uint8_t v_firstDay_boxed_1188_; lean_object* v_res_1189_; 
v_firstDay_boxed_1188_ = lean_unbox(v_firstDay_1186_);
v_res_1189_ = l_Std_Time_PlainDate_weekYear(v_date_1185_, v_firstDay_boxed_1188_, v_minDays_1187_);
lean_dec(v_minDays_1187_);
return v_res_1189_;
}
}
lean_object* runtime_initialize_Std_Time_Date_Basic(uint8_t builtin);
lean_object* runtime_initialize_Std_Time_Date_Unit_Month(uint8_t builtin);
lean_object* runtime_initialize_Std_Time_Date_Unit_Year(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Time_Date_PlainDate(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Time_Date_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Time_Date_Unit_Month(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Time_Date_Unit_Year(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Std_Time_instInhabitedPlainDate = _init_l_Std_Time_instInhabitedPlainDate();
lean_mark_persistent(l_Std_Time_instInhabitedPlainDate);
l_Std_Time_PlainDate_instInhabited = _init_l_Std_Time_PlainDate_instInhabited();
lean_mark_persistent(l_Std_Time_PlainDate_instInhabited);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Time_Date_PlainDate(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Time_Date_Basic(uint8_t builtin);
lean_object* initialize_Std_Time_Date_Unit_Month(uint8_t builtin);
lean_object* initialize_Std_Time_Date_Unit_Year(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Time_Date_PlainDate(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Time_Date_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Time_Date_Unit_Month(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Time_Date_Unit_Year(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Time_Date_PlainDate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Time_Date_PlainDate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Time_Date_PlainDate(builtin);
}
#ifdef __cplusplus
}
#endif
