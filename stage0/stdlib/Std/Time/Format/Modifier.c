// Lean compiler output
// Module: Std.Time.Format.Modifier
// Imports: public import Std.Time.Zoned import Init.Data.String.Search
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
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_String_Slice_Pos_get_x3f(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Text_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Std_Time_Text_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Text_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Text_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Text_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Text_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Text_short_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Text_short_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Text_short_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Text_short_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Text_full_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Text_full_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Text_full_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Text_full_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Text_narrow_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Text_narrow_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Text_narrow_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Text_narrow_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Text_twoLetterShort_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Text_twoLetterShort_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Text_twoLetterShort_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Text_twoLetterShort_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Time_instReprText_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Text.short"};
static const lean_object* l_Std_Time_instReprText_repr___closed__0 = (const lean_object*)&l_Std_Time_instReprText_repr___closed__0_value;
static const lean_ctor_object l_Std_Time_instReprText_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprText_repr___closed__0_value)}};
static const lean_object* l_Std_Time_instReprText_repr___closed__1 = (const lean_object*)&l_Std_Time_instReprText_repr___closed__1_value;
static const lean_string_object l_Std_Time_instReprText_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Std.Time.Text.full"};
static const lean_object* l_Std_Time_instReprText_repr___closed__2 = (const lean_object*)&l_Std_Time_instReprText_repr___closed__2_value;
static const lean_ctor_object l_Std_Time_instReprText_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprText_repr___closed__2_value)}};
static const lean_object* l_Std_Time_instReprText_repr___closed__3 = (const lean_object*)&l_Std_Time_instReprText_repr___closed__3_value;
static const lean_string_object l_Std_Time_instReprText_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Std.Time.Text.narrow"};
static const lean_object* l_Std_Time_instReprText_repr___closed__4 = (const lean_object*)&l_Std_Time_instReprText_repr___closed__4_value;
static const lean_ctor_object l_Std_Time_instReprText_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprText_repr___closed__4_value)}};
static const lean_object* l_Std_Time_instReprText_repr___closed__5 = (const lean_object*)&l_Std_Time_instReprText_repr___closed__5_value;
static const lean_string_object l_Std_Time_instReprText_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Std.Time.Text.twoLetterShort"};
static const lean_object* l_Std_Time_instReprText_repr___closed__6 = (const lean_object*)&l_Std_Time_instReprText_repr___closed__6_value;
static const lean_ctor_object l_Std_Time_instReprText_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprText_repr___closed__6_value)}};
static const lean_object* l_Std_Time_instReprText_repr___closed__7 = (const lean_object*)&l_Std_Time_instReprText_repr___closed__7_value;
static lean_once_cell_t l_Std_Time_instReprText_repr___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instReprText_repr___closed__8;
static lean_once_cell_t l_Std_Time_instReprText_repr___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instReprText_repr___closed__9;
LEAN_EXPORT lean_object* l_Std_Time_instReprText_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instReprText_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Time_instReprText___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_instReprText_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_instReprText___closed__0 = (const lean_object*)&l_Std_Time_instReprText___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Time_instReprText = (const lean_object*)&l_Std_Time_instReprText___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Time_instInhabitedText_default;
LEAN_EXPORT uint8_t l_Std_Time_instInhabitedText;
static const lean_ctor_object l_Std_Time_Text_classify___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_Std_Time_Text_classify___closed__0 = (const lean_object*)&l_Std_Time_Text_classify___closed__0_value;
static const lean_ctor_object l_Std_Time_Text_classify___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_Text_classify___closed__1 = (const lean_object*)&l_Std_Time_Text_classify___closed__1_value;
static const lean_ctor_object l_Std_Time_Text_classify___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Time_Text_classify___closed__2 = (const lean_object*)&l_Std_Time_Text_classify___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Time_Text_classify(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Text_classify___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Std_Time_instReprNumber_repr_spec__0(lean_object*);
static const lean_string_object l_Std_Time_instReprNumber_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Std_Time_instReprNumber_repr___redArg___closed__0 = (const lean_object*)&l_Std_Time_instReprNumber_repr___redArg___closed__0_value;
static const lean_string_object l_Std_Time_instReprNumber_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "padding"};
static const lean_object* l_Std_Time_instReprNumber_repr___redArg___closed__1 = (const lean_object*)&l_Std_Time_instReprNumber_repr___redArg___closed__1_value;
static const lean_ctor_object l_Std_Time_instReprNumber_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprNumber_repr___redArg___closed__1_value)}};
static const lean_object* l_Std_Time_instReprNumber_repr___redArg___closed__2 = (const lean_object*)&l_Std_Time_instReprNumber_repr___redArg___closed__2_value;
static const lean_ctor_object l_Std_Time_instReprNumber_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Time_instReprNumber_repr___redArg___closed__2_value)}};
static const lean_object* l_Std_Time_instReprNumber_repr___redArg___closed__3 = (const lean_object*)&l_Std_Time_instReprNumber_repr___redArg___closed__3_value;
static const lean_string_object l_Std_Time_instReprNumber_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Std_Time_instReprNumber_repr___redArg___closed__4 = (const lean_object*)&l_Std_Time_instReprNumber_repr___redArg___closed__4_value;
static const lean_ctor_object l_Std_Time_instReprNumber_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprNumber_repr___redArg___closed__4_value)}};
static const lean_object* l_Std_Time_instReprNumber_repr___redArg___closed__5 = (const lean_object*)&l_Std_Time_instReprNumber_repr___redArg___closed__5_value;
static const lean_ctor_object l_Std_Time_instReprNumber_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprNumber_repr___redArg___closed__3_value),((lean_object*)&l_Std_Time_instReprNumber_repr___redArg___closed__5_value)}};
static const lean_object* l_Std_Time_instReprNumber_repr___redArg___closed__6 = (const lean_object*)&l_Std_Time_instReprNumber_repr___redArg___closed__6_value;
static lean_once_cell_t l_Std_Time_instReprNumber_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instReprNumber_repr___redArg___closed__7;
static const lean_string_object l_Std_Time_instReprNumber_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Std_Time_instReprNumber_repr___redArg___closed__8 = (const lean_object*)&l_Std_Time_instReprNumber_repr___redArg___closed__8_value;
static lean_once_cell_t l_Std_Time_instReprNumber_repr___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instReprNumber_repr___redArg___closed__9;
static lean_once_cell_t l_Std_Time_instReprNumber_repr___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instReprNumber_repr___redArg___closed__10;
static const lean_ctor_object l_Std_Time_instReprNumber_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprNumber_repr___redArg___closed__0_value)}};
static const lean_object* l_Std_Time_instReprNumber_repr___redArg___closed__11 = (const lean_object*)&l_Std_Time_instReprNumber_repr___redArg___closed__11_value;
static const lean_ctor_object l_Std_Time_instReprNumber_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprNumber_repr___redArg___closed__8_value)}};
static const lean_object* l_Std_Time_instReprNumber_repr___redArg___closed__12 = (const lean_object*)&l_Std_Time_instReprNumber_repr___redArg___closed__12_value;
LEAN_EXPORT lean_object* l_Std_Time_instReprNumber_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instReprNumber_repr___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instReprNumber_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instReprNumber_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Time_instReprNumber___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_instReprNumber_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_instReprNumber___closed__0 = (const lean_object*)&l_Std_Time_instReprNumber___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Time_instReprNumber = (const lean_object*)&l_Std_Time_instReprNumber___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Time_instInhabitedNumber_default;
LEAN_EXPORT lean_object* l_Std_Time_instInhabitedNumber;
LEAN_EXPORT lean_object* l_Std_Time_classifyNumberText(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Fraction_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Fraction_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Fraction_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Fraction_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Fraction_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Fraction_nano_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Fraction_nano_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Fraction_truncated_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Fraction_truncated_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Time_instReprFraction_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Std.Time.Fraction.nano"};
static const lean_object* l_Std_Time_instReprFraction_repr___closed__0 = (const lean_object*)&l_Std_Time_instReprFraction_repr___closed__0_value;
static const lean_ctor_object l_Std_Time_instReprFraction_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprFraction_repr___closed__0_value)}};
static const lean_object* l_Std_Time_instReprFraction_repr___closed__1 = (const lean_object*)&l_Std_Time_instReprFraction_repr___closed__1_value;
static const lean_string_object l_Std_Time_instReprFraction_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Std.Time.Fraction.truncated"};
static const lean_object* l_Std_Time_instReprFraction_repr___closed__2 = (const lean_object*)&l_Std_Time_instReprFraction_repr___closed__2_value;
static const lean_ctor_object l_Std_Time_instReprFraction_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprFraction_repr___closed__2_value)}};
static const lean_object* l_Std_Time_instReprFraction_repr___closed__3 = (const lean_object*)&l_Std_Time_instReprFraction_repr___closed__3_value;
static const lean_ctor_object l_Std_Time_instReprFraction_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprFraction_repr___closed__3_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprFraction_repr___closed__4 = (const lean_object*)&l_Std_Time_instReprFraction_repr___closed__4_value;
LEAN_EXPORT lean_object* l_Std_Time_instReprFraction_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instReprFraction_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Time_instReprFraction___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_instReprFraction_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_instReprFraction___closed__0 = (const lean_object*)&l_Std_Time_instReprFraction___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Time_instReprFraction = (const lean_object*)&l_Std_Time_instReprFraction___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Time_instInhabitedFraction_default;
LEAN_EXPORT lean_object* l_Std_Time_instInhabitedFraction;
static const lean_ctor_object l_Std_Time_Fraction_classify___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Time_Fraction_classify___closed__0 = (const lean_object*)&l_Std_Time_Fraction_classify___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Time_Fraction_classify(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Year_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Year_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Year_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Year_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Year_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Year_any_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Year_any_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Year_twoDigit_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Year_twoDigit_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Year_fourDigit_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Year_fourDigit_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Year_extended_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Year_extended_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Time_instReprYear_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Std.Time.Year.fourDigit"};
static const lean_object* l_Std_Time_instReprYear_repr___closed__0 = (const lean_object*)&l_Std_Time_instReprYear_repr___closed__0_value;
static const lean_ctor_object l_Std_Time_instReprYear_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprYear_repr___closed__0_value)}};
static const lean_object* l_Std_Time_instReprYear_repr___closed__1 = (const lean_object*)&l_Std_Time_instReprYear_repr___closed__1_value;
static const lean_string_object l_Std_Time_instReprYear_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Std.Time.Year.twoDigit"};
static const lean_object* l_Std_Time_instReprYear_repr___closed__2 = (const lean_object*)&l_Std_Time_instReprYear_repr___closed__2_value;
static const lean_ctor_object l_Std_Time_instReprYear_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprYear_repr___closed__2_value)}};
static const lean_object* l_Std_Time_instReprYear_repr___closed__3 = (const lean_object*)&l_Std_Time_instReprYear_repr___closed__3_value;
static const lean_string_object l_Std_Time_instReprYear_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Std.Time.Year.any"};
static const lean_object* l_Std_Time_instReprYear_repr___closed__4 = (const lean_object*)&l_Std_Time_instReprYear_repr___closed__4_value;
static const lean_ctor_object l_Std_Time_instReprYear_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprYear_repr___closed__4_value)}};
static const lean_object* l_Std_Time_instReprYear_repr___closed__5 = (const lean_object*)&l_Std_Time_instReprYear_repr___closed__5_value;
static const lean_string_object l_Std_Time_instReprYear_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Std.Time.Year.extended"};
static const lean_object* l_Std_Time_instReprYear_repr___closed__6 = (const lean_object*)&l_Std_Time_instReprYear_repr___closed__6_value;
static const lean_ctor_object l_Std_Time_instReprYear_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprYear_repr___closed__6_value)}};
static const lean_object* l_Std_Time_instReprYear_repr___closed__7 = (const lean_object*)&l_Std_Time_instReprYear_repr___closed__7_value;
static const lean_ctor_object l_Std_Time_instReprYear_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprYear_repr___closed__7_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprYear_repr___closed__8 = (const lean_object*)&l_Std_Time_instReprYear_repr___closed__8_value;
LEAN_EXPORT lean_object* l_Std_Time_instReprYear_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instReprYear_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Time_instReprYear___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_instReprYear_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_instReprYear___closed__0 = (const lean_object*)&l_Std_Time_instReprYear___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Time_instReprYear = (const lean_object*)&l_Std_Time_instReprYear___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Time_instInhabitedYear_default;
LEAN_EXPORT lean_object* l_Std_Time_instInhabitedYear;
static const lean_ctor_object l_Std_Time_Year_classify___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_Std_Time_Year_classify___closed__0 = (const lean_object*)&l_Std_Time_Year_classify___closed__0_value;
static const lean_ctor_object l_Std_Time_Year_classify___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_Year_classify___closed__1 = (const lean_object*)&l_Std_Time_Year_classify___closed__1_value;
static const lean_ctor_object l_Std_Time_Year_classify___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Time_Year_classify___closed__2 = (const lean_object*)&l_Std_Time_Year_classify___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Time_Year_classify(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_unknown_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_unknown_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_unknown_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_unknown_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_short_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_short_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_short_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_short_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_full_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_full_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_full_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_full_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Time_instReprZoneId_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Std.Time.ZoneId.unknown"};
static const lean_object* l_Std_Time_instReprZoneId_repr___closed__0 = (const lean_object*)&l_Std_Time_instReprZoneId_repr___closed__0_value;
static const lean_ctor_object l_Std_Time_instReprZoneId_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprZoneId_repr___closed__0_value)}};
static const lean_object* l_Std_Time_instReprZoneId_repr___closed__1 = (const lean_object*)&l_Std_Time_instReprZoneId_repr___closed__1_value;
static const lean_string_object l_Std_Time_instReprZoneId_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Std.Time.ZoneId.short"};
static const lean_object* l_Std_Time_instReprZoneId_repr___closed__2 = (const lean_object*)&l_Std_Time_instReprZoneId_repr___closed__2_value;
static const lean_ctor_object l_Std_Time_instReprZoneId_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprZoneId_repr___closed__2_value)}};
static const lean_object* l_Std_Time_instReprZoneId_repr___closed__3 = (const lean_object*)&l_Std_Time_instReprZoneId_repr___closed__3_value;
static const lean_string_object l_Std_Time_instReprZoneId_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Std.Time.ZoneId.full"};
static const lean_object* l_Std_Time_instReprZoneId_repr___closed__4 = (const lean_object*)&l_Std_Time_instReprZoneId_repr___closed__4_value;
static const lean_ctor_object l_Std_Time_instReprZoneId_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprZoneId_repr___closed__4_value)}};
static const lean_object* l_Std_Time_instReprZoneId_repr___closed__5 = (const lean_object*)&l_Std_Time_instReprZoneId_repr___closed__5_value;
LEAN_EXPORT lean_object* l_Std_Time_instReprZoneId_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instReprZoneId_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Time_instReprZoneId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_instReprZoneId_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_instReprZoneId___closed__0 = (const lean_object*)&l_Std_Time_instReprZoneId___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Time_instReprZoneId = (const lean_object*)&l_Std_Time_instReprZoneId___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Time_instInhabitedZoneId_default;
LEAN_EXPORT uint8_t l_Std_Time_instInhabitedZoneId;
static const lean_ctor_object l_Std_Time_ZoneId_classify___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_Std_Time_ZoneId_classify___closed__0 = (const lean_object*)&l_Std_Time_ZoneId_classify___closed__0_value;
static const lean_ctor_object l_Std_Time_ZoneId_classify___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_ZoneId_classify___closed__1 = (const lean_object*)&l_Std_Time_ZoneId_classify___closed__1_value;
static const lean_ctor_object l_Std_Time_ZoneId_classify___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Time_ZoneId_classify___closed__2 = (const lean_object*)&l_Std_Time_ZoneId_classify___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_classify(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_classify___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_short_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_short_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_short_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_short_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_full_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_full_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_full_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_full_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Time_instReprZoneName_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Std.Time.ZoneName.short"};
static const lean_object* l_Std_Time_instReprZoneName_repr___closed__0 = (const lean_object*)&l_Std_Time_instReprZoneName_repr___closed__0_value;
static const lean_ctor_object l_Std_Time_instReprZoneName_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprZoneName_repr___closed__0_value)}};
static const lean_object* l_Std_Time_instReprZoneName_repr___closed__1 = (const lean_object*)&l_Std_Time_instReprZoneName_repr___closed__1_value;
static const lean_string_object l_Std_Time_instReprZoneName_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Std.Time.ZoneName.full"};
static const lean_object* l_Std_Time_instReprZoneName_repr___closed__2 = (const lean_object*)&l_Std_Time_instReprZoneName_repr___closed__2_value;
static const lean_ctor_object l_Std_Time_instReprZoneName_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprZoneName_repr___closed__2_value)}};
static const lean_object* l_Std_Time_instReprZoneName_repr___closed__3 = (const lean_object*)&l_Std_Time_instReprZoneName_repr___closed__3_value;
LEAN_EXPORT lean_object* l_Std_Time_instReprZoneName_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instReprZoneName_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Time_instReprZoneName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_instReprZoneName_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_instReprZoneName___closed__0 = (const lean_object*)&l_Std_Time_instReprZoneName___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Time_instReprZoneName = (const lean_object*)&l_Std_Time_instReprZoneName___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Time_instInhabitedZoneName_default;
LEAN_EXPORT uint8_t l_Std_Time_instInhabitedZoneName;
static const lean_ctor_object l_Std_Time_ZoneName_classify___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_ZoneName_classify___closed__0 = (const lean_object*)&l_Std_Time_ZoneName_classify___closed__0_value;
static const lean_ctor_object l_Std_Time_ZoneName_classify___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Time_ZoneName_classify___closed__1 = (const lean_object*)&l_Std_Time_ZoneName_classify___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_classify(uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_classify___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hour_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hour_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hour_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hour_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinute_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinute_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinute_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinute_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinuteColon_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinuteColon_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinuteColon_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinuteColon_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinuteSecond_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinuteSecond_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinuteSecond_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinuteSecond_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinuteSecondColon_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinuteSecondColon_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinuteSecondColon_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinuteSecondColon_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Time_instReprOffsetX_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Std.Time.OffsetX.hour"};
static const lean_object* l_Std_Time_instReprOffsetX_repr___closed__0 = (const lean_object*)&l_Std_Time_instReprOffsetX_repr___closed__0_value;
static const lean_ctor_object l_Std_Time_instReprOffsetX_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprOffsetX_repr___closed__0_value)}};
static const lean_object* l_Std_Time_instReprOffsetX_repr___closed__1 = (const lean_object*)&l_Std_Time_instReprOffsetX_repr___closed__1_value;
static const lean_string_object l_Std_Time_instReprOffsetX_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Std.Time.OffsetX.hourMinute"};
static const lean_object* l_Std_Time_instReprOffsetX_repr___closed__2 = (const lean_object*)&l_Std_Time_instReprOffsetX_repr___closed__2_value;
static const lean_ctor_object l_Std_Time_instReprOffsetX_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprOffsetX_repr___closed__2_value)}};
static const lean_object* l_Std_Time_instReprOffsetX_repr___closed__3 = (const lean_object*)&l_Std_Time_instReprOffsetX_repr___closed__3_value;
static const lean_string_object l_Std_Time_instReprOffsetX_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Std.Time.OffsetX.hourMinuteColon"};
static const lean_object* l_Std_Time_instReprOffsetX_repr___closed__4 = (const lean_object*)&l_Std_Time_instReprOffsetX_repr___closed__4_value;
static const lean_ctor_object l_Std_Time_instReprOffsetX_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprOffsetX_repr___closed__4_value)}};
static const lean_object* l_Std_Time_instReprOffsetX_repr___closed__5 = (const lean_object*)&l_Std_Time_instReprOffsetX_repr___closed__5_value;
static const lean_string_object l_Std_Time_instReprOffsetX_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Std.Time.OffsetX.hourMinuteSecond"};
static const lean_object* l_Std_Time_instReprOffsetX_repr___closed__6 = (const lean_object*)&l_Std_Time_instReprOffsetX_repr___closed__6_value;
static const lean_ctor_object l_Std_Time_instReprOffsetX_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprOffsetX_repr___closed__6_value)}};
static const lean_object* l_Std_Time_instReprOffsetX_repr___closed__7 = (const lean_object*)&l_Std_Time_instReprOffsetX_repr___closed__7_value;
static const lean_string_object l_Std_Time_instReprOffsetX_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Std.Time.OffsetX.hourMinuteSecondColon"};
static const lean_object* l_Std_Time_instReprOffsetX_repr___closed__8 = (const lean_object*)&l_Std_Time_instReprOffsetX_repr___closed__8_value;
static const lean_ctor_object l_Std_Time_instReprOffsetX_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprOffsetX_repr___closed__8_value)}};
static const lean_object* l_Std_Time_instReprOffsetX_repr___closed__9 = (const lean_object*)&l_Std_Time_instReprOffsetX_repr___closed__9_value;
LEAN_EXPORT lean_object* l_Std_Time_instReprOffsetX_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instReprOffsetX_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Time_instReprOffsetX___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_instReprOffsetX_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_instReprOffsetX___closed__0 = (const lean_object*)&l_Std_Time_instReprOffsetX___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Time_instReprOffsetX = (const lean_object*)&l_Std_Time_instReprOffsetX___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Time_instInhabitedOffsetX_default;
LEAN_EXPORT uint8_t l_Std_Time_instInhabitedOffsetX;
static const lean_ctor_object l_Std_Time_OffsetX_classify___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1))}};
static const lean_object* l_Std_Time_OffsetX_classify___closed__0 = (const lean_object*)&l_Std_Time_OffsetX_classify___closed__0_value;
static const lean_ctor_object l_Std_Time_OffsetX_classify___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l_Std_Time_OffsetX_classify___closed__1 = (const lean_object*)&l_Std_Time_OffsetX_classify___closed__1_value;
static const lean_ctor_object l_Std_Time_OffsetX_classify___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_Std_Time_OffsetX_classify___closed__2 = (const lean_object*)&l_Std_Time_OffsetX_classify___closed__2_value;
static const lean_ctor_object l_Std_Time_OffsetX_classify___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_OffsetX_classify___closed__3 = (const lean_object*)&l_Std_Time_OffsetX_classify___closed__3_value;
static const lean_ctor_object l_Std_Time_OffsetX_classify___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Time_OffsetX_classify___closed__4 = (const lean_object*)&l_Std_Time_OffsetX_classify___closed__4_value;
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_classify(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_classify___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_short_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_short_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_short_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_short_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_full_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_full_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_full_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_full_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Time_instReprOffsetO_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Std.Time.OffsetO.short"};
static const lean_object* l_Std_Time_instReprOffsetO_repr___closed__0 = (const lean_object*)&l_Std_Time_instReprOffsetO_repr___closed__0_value;
static const lean_ctor_object l_Std_Time_instReprOffsetO_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprOffsetO_repr___closed__0_value)}};
static const lean_object* l_Std_Time_instReprOffsetO_repr___closed__1 = (const lean_object*)&l_Std_Time_instReprOffsetO_repr___closed__1_value;
static const lean_string_object l_Std_Time_instReprOffsetO_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Std.Time.OffsetO.full"};
static const lean_object* l_Std_Time_instReprOffsetO_repr___closed__2 = (const lean_object*)&l_Std_Time_instReprOffsetO_repr___closed__2_value;
static const lean_ctor_object l_Std_Time_instReprOffsetO_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprOffsetO_repr___closed__2_value)}};
static const lean_object* l_Std_Time_instReprOffsetO_repr___closed__3 = (const lean_object*)&l_Std_Time_instReprOffsetO_repr___closed__3_value;
LEAN_EXPORT lean_object* l_Std_Time_instReprOffsetO_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instReprOffsetO_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Time_instReprOffsetO___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_instReprOffsetO_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_instReprOffsetO___closed__0 = (const lean_object*)&l_Std_Time_instReprOffsetO___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Time_instReprOffsetO = (const lean_object*)&l_Std_Time_instReprOffsetO___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Time_instInhabitedOffsetO_default;
LEAN_EXPORT uint8_t l_Std_Time_instInhabitedOffsetO;
static const lean_ctor_object l_Std_Time_OffsetO_classify___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_OffsetO_classify___closed__0 = (const lean_object*)&l_Std_Time_OffsetO_classify___closed__0_value;
static const lean_ctor_object l_Std_Time_OffsetO_classify___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Time_OffsetO_classify___closed__1 = (const lean_object*)&l_Std_Time_OffsetO_classify___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_classify(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_classify___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_hourMinute_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_hourMinute_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_hourMinute_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_hourMinute_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_full_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_full_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_full_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_full_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_hourMinuteSecondColon_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_hourMinuteSecondColon_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_hourMinuteSecondColon_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_hourMinuteSecondColon_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Time_instReprOffsetZ_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Std.Time.OffsetZ.hourMinute"};
static const lean_object* l_Std_Time_instReprOffsetZ_repr___closed__0 = (const lean_object*)&l_Std_Time_instReprOffsetZ_repr___closed__0_value;
static const lean_ctor_object l_Std_Time_instReprOffsetZ_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprOffsetZ_repr___closed__0_value)}};
static const lean_object* l_Std_Time_instReprOffsetZ_repr___closed__1 = (const lean_object*)&l_Std_Time_instReprOffsetZ_repr___closed__1_value;
static const lean_string_object l_Std_Time_instReprOffsetZ_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Std.Time.OffsetZ.full"};
static const lean_object* l_Std_Time_instReprOffsetZ_repr___closed__2 = (const lean_object*)&l_Std_Time_instReprOffsetZ_repr___closed__2_value;
static const lean_ctor_object l_Std_Time_instReprOffsetZ_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprOffsetZ_repr___closed__2_value)}};
static const lean_object* l_Std_Time_instReprOffsetZ_repr___closed__3 = (const lean_object*)&l_Std_Time_instReprOffsetZ_repr___closed__3_value;
static const lean_string_object l_Std_Time_instReprOffsetZ_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Std.Time.OffsetZ.hourMinuteSecondColon"};
static const lean_object* l_Std_Time_instReprOffsetZ_repr___closed__4 = (const lean_object*)&l_Std_Time_instReprOffsetZ_repr___closed__4_value;
static const lean_ctor_object l_Std_Time_instReprOffsetZ_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprOffsetZ_repr___closed__4_value)}};
static const lean_object* l_Std_Time_instReprOffsetZ_repr___closed__5 = (const lean_object*)&l_Std_Time_instReprOffsetZ_repr___closed__5_value;
LEAN_EXPORT lean_object* l_Std_Time_instReprOffsetZ_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instReprOffsetZ_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Time_instReprOffsetZ___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_instReprOffsetZ_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_instReprOffsetZ___closed__0 = (const lean_object*)&l_Std_Time_instReprOffsetZ___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Time_instReprOffsetZ = (const lean_object*)&l_Std_Time_instReprOffsetZ___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Time_instInhabitedOffsetZ_default;
LEAN_EXPORT uint8_t l_Std_Time_instInhabitedOffsetZ;
static const lean_ctor_object l_Std_Time_OffsetZ_classify___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Time_OffsetZ_classify___closed__0 = (const lean_object*)&l_Std_Time_OffsetZ_classify___closed__0_value;
static const lean_ctor_object l_Std_Time_OffsetZ_classify___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_Std_Time_OffsetZ_classify___closed__1 = (const lean_object*)&l_Std_Time_OffsetZ_classify___closed__1_value;
static const lean_ctor_object l_Std_Time_OffsetZ_classify___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_OffsetZ_classify___closed__2 = (const lean_object*)&l_Std_Time_OffsetZ_classify___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_classify(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_classify___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_am_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_am_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_am_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_am_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_pm_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_pm_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_pm_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_pm_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_noon_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_noon_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_noon_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_noon_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_midnight_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_midnight_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_midnight_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_midnight_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Time_instReprDayPeriod_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Std.Time.DayPeriod.am"};
static const lean_object* l_Std_Time_instReprDayPeriod_repr___closed__0 = (const lean_object*)&l_Std_Time_instReprDayPeriod_repr___closed__0_value;
static const lean_ctor_object l_Std_Time_instReprDayPeriod_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprDayPeriod_repr___closed__0_value)}};
static const lean_object* l_Std_Time_instReprDayPeriod_repr___closed__1 = (const lean_object*)&l_Std_Time_instReprDayPeriod_repr___closed__1_value;
static const lean_string_object l_Std_Time_instReprDayPeriod_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Std.Time.DayPeriod.pm"};
static const lean_object* l_Std_Time_instReprDayPeriod_repr___closed__2 = (const lean_object*)&l_Std_Time_instReprDayPeriod_repr___closed__2_value;
static const lean_ctor_object l_Std_Time_instReprDayPeriod_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprDayPeriod_repr___closed__2_value)}};
static const lean_object* l_Std_Time_instReprDayPeriod_repr___closed__3 = (const lean_object*)&l_Std_Time_instReprDayPeriod_repr___closed__3_value;
static const lean_string_object l_Std_Time_instReprDayPeriod_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Std.Time.DayPeriod.noon"};
static const lean_object* l_Std_Time_instReprDayPeriod_repr___closed__4 = (const lean_object*)&l_Std_Time_instReprDayPeriod_repr___closed__4_value;
static const lean_ctor_object l_Std_Time_instReprDayPeriod_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprDayPeriod_repr___closed__4_value)}};
static const lean_object* l_Std_Time_instReprDayPeriod_repr___closed__5 = (const lean_object*)&l_Std_Time_instReprDayPeriod_repr___closed__5_value;
static const lean_string_object l_Std_Time_instReprDayPeriod_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Std.Time.DayPeriod.midnight"};
static const lean_object* l_Std_Time_instReprDayPeriod_repr___closed__6 = (const lean_object*)&l_Std_Time_instReprDayPeriod_repr___closed__6_value;
static const lean_ctor_object l_Std_Time_instReprDayPeriod_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprDayPeriod_repr___closed__6_value)}};
static const lean_object* l_Std_Time_instReprDayPeriod_repr___closed__7 = (const lean_object*)&l_Std_Time_instReprDayPeriod_repr___closed__7_value;
LEAN_EXPORT lean_object* l_Std_Time_instReprDayPeriod_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instReprDayPeriod_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Time_instReprDayPeriod___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_instReprDayPeriod_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_instReprDayPeriod___closed__0 = (const lean_object*)&l_Std_Time_instReprDayPeriod___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Time_instReprDayPeriod = (const lean_object*)&l_Std_Time_instReprDayPeriod___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Time_instInhabitedDayPeriod_default;
LEAN_EXPORT uint8_t l_Std_Time_instInhabitedDayPeriod;
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_midnight_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_midnight_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_midnight_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_midnight_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_night_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_night_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_night_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_night_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_morning_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_morning_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_morning_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_morning_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_noon_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_noon_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_noon_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_noon_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_afternoon_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_afternoon_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_afternoon_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_afternoon_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_evening_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_evening_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_evening_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_evening_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Time_instReprExtendedDayPeriod_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Std.Time.ExtendedDayPeriod.midnight"};
static const lean_object* l_Std_Time_instReprExtendedDayPeriod_repr___closed__0 = (const lean_object*)&l_Std_Time_instReprExtendedDayPeriod_repr___closed__0_value;
static const lean_ctor_object l_Std_Time_instReprExtendedDayPeriod_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprExtendedDayPeriod_repr___closed__0_value)}};
static const lean_object* l_Std_Time_instReprExtendedDayPeriod_repr___closed__1 = (const lean_object*)&l_Std_Time_instReprExtendedDayPeriod_repr___closed__1_value;
static const lean_string_object l_Std_Time_instReprExtendedDayPeriod_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Std.Time.ExtendedDayPeriod.night"};
static const lean_object* l_Std_Time_instReprExtendedDayPeriod_repr___closed__2 = (const lean_object*)&l_Std_Time_instReprExtendedDayPeriod_repr___closed__2_value;
static const lean_ctor_object l_Std_Time_instReprExtendedDayPeriod_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprExtendedDayPeriod_repr___closed__2_value)}};
static const lean_object* l_Std_Time_instReprExtendedDayPeriod_repr___closed__3 = (const lean_object*)&l_Std_Time_instReprExtendedDayPeriod_repr___closed__3_value;
static const lean_string_object l_Std_Time_instReprExtendedDayPeriod_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Std.Time.ExtendedDayPeriod.morning"};
static const lean_object* l_Std_Time_instReprExtendedDayPeriod_repr___closed__4 = (const lean_object*)&l_Std_Time_instReprExtendedDayPeriod_repr___closed__4_value;
static const lean_ctor_object l_Std_Time_instReprExtendedDayPeriod_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprExtendedDayPeriod_repr___closed__4_value)}};
static const lean_object* l_Std_Time_instReprExtendedDayPeriod_repr___closed__5 = (const lean_object*)&l_Std_Time_instReprExtendedDayPeriod_repr___closed__5_value;
static const lean_string_object l_Std_Time_instReprExtendedDayPeriod_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Std.Time.ExtendedDayPeriod.noon"};
static const lean_object* l_Std_Time_instReprExtendedDayPeriod_repr___closed__6 = (const lean_object*)&l_Std_Time_instReprExtendedDayPeriod_repr___closed__6_value;
static const lean_ctor_object l_Std_Time_instReprExtendedDayPeriod_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprExtendedDayPeriod_repr___closed__6_value)}};
static const lean_object* l_Std_Time_instReprExtendedDayPeriod_repr___closed__7 = (const lean_object*)&l_Std_Time_instReprExtendedDayPeriod_repr___closed__7_value;
static const lean_string_object l_Std_Time_instReprExtendedDayPeriod_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.Time.ExtendedDayPeriod.afternoon"};
static const lean_object* l_Std_Time_instReprExtendedDayPeriod_repr___closed__8 = (const lean_object*)&l_Std_Time_instReprExtendedDayPeriod_repr___closed__8_value;
static const lean_ctor_object l_Std_Time_instReprExtendedDayPeriod_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprExtendedDayPeriod_repr___closed__8_value)}};
static const lean_object* l_Std_Time_instReprExtendedDayPeriod_repr___closed__9 = (const lean_object*)&l_Std_Time_instReprExtendedDayPeriod_repr___closed__9_value;
static const lean_string_object l_Std_Time_instReprExtendedDayPeriod_repr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Std.Time.ExtendedDayPeriod.evening"};
static const lean_object* l_Std_Time_instReprExtendedDayPeriod_repr___closed__10 = (const lean_object*)&l_Std_Time_instReprExtendedDayPeriod_repr___closed__10_value;
static const lean_ctor_object l_Std_Time_instReprExtendedDayPeriod_repr___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprExtendedDayPeriod_repr___closed__10_value)}};
static const lean_object* l_Std_Time_instReprExtendedDayPeriod_repr___closed__11 = (const lean_object*)&l_Std_Time_instReprExtendedDayPeriod_repr___closed__11_value;
LEAN_EXPORT lean_object* l_Std_Time_instReprExtendedDayPeriod_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instReprExtendedDayPeriod_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Time_instReprExtendedDayPeriod___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_instReprExtendedDayPeriod_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_instReprExtendedDayPeriod___closed__0 = (const lean_object*)&l_Std_Time_instReprExtendedDayPeriod___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Time_instReprExtendedDayPeriod = (const lean_object*)&l_Std_Time_instReprExtendedDayPeriod___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Time_instInhabitedExtendedDayPeriod_default;
LEAN_EXPORT uint8_t l_Std_Time_instInhabitedExtendedDayPeriod;
LEAN_EXPORT lean_object* l_Std_Time_Modifier_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_G_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_G_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_u_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_u_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_y_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_y_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_D_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_D_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_M_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_M_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_L_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_L_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_d_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_d_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_Q_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_Q_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_q_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_q_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_Y_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_Y_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_w_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_w_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_W_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_W_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_E_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_E_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_e_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_e_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_c_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_c_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_F_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_F_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_a_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_a_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_b_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_b_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_B_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_B_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_h_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_h_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_K_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_K_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_k_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_k_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_H_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_H_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_m_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_m_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_s_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_s_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_S_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_S_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_A_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_A_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_n_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_n_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_N_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_N_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_V_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_V_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_z_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_z_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_v_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_v_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_O_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_O_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_X_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_X_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_x_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_x_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_Z_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Modifier_Z_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Sum_repr___at___00Std_Time_instReprModifier_repr_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Sum.inl "};
static const lean_object* l_Sum_repr___at___00Std_Time_instReprModifier_repr_spec__0___closed__0 = (const lean_object*)&l_Sum_repr___at___00Std_Time_instReprModifier_repr_spec__0___closed__0_value;
static const lean_ctor_object l_Sum_repr___at___00Std_Time_instReprModifier_repr_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Sum_repr___at___00Std_Time_instReprModifier_repr_spec__0___closed__0_value)}};
static const lean_object* l_Sum_repr___at___00Std_Time_instReprModifier_repr_spec__0___closed__1 = (const lean_object*)&l_Sum_repr___at___00Std_Time_instReprModifier_repr_spec__0___closed__1_value;
static const lean_string_object l_Sum_repr___at___00Std_Time_instReprModifier_repr_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Sum.inr "};
static const lean_object* l_Sum_repr___at___00Std_Time_instReprModifier_repr_spec__0___closed__2 = (const lean_object*)&l_Sum_repr___at___00Std_Time_instReprModifier_repr_spec__0___closed__2_value;
static const lean_ctor_object l_Sum_repr___at___00Std_Time_instReprModifier_repr_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Sum_repr___at___00Std_Time_instReprModifier_repr_spec__0___closed__2_value)}};
static const lean_object* l_Sum_repr___at___00Std_Time_instReprModifier_repr_spec__0___closed__3 = (const lean_object*)&l_Sum_repr___at___00Std_Time_instReprModifier_repr_spec__0___closed__3_value;
LEAN_EXPORT lean_object* l_Sum_repr___at___00Std_Time_instReprModifier_repr_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Sum_repr___at___00Std_Time_instReprModifier_repr_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.G"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__0 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__0_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__0_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__1 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__1_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__2 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__2_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.u"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__3 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__3_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__3_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__4 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__4_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__4_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__5 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__5_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.y"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__6 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__6_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__6_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__7 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__7_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__7_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__8 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__8_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.D"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__9 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__9_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__9_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__10 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__10_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__10_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__11 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__11_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.M"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__12 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__12_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__12_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__13 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__13_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__13_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__14 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__14_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.L"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__15 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__15_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__15_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__16 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__16_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__16_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__17 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__17_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.d"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__18 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__18_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__18_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__19 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__19_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__19_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__20 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__20_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.Q"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__21 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__21_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__21_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__22 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__22_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__22_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__23 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__23_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.q"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__24 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__24_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__24_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__25 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__25_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__25_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__26 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__26_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.Y"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__27 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__27_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__27_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__28 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__28_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__28_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__29 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__29_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.w"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__30 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__30_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__30_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__31 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__31_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__31_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__32 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__32_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.W"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__33 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__33_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__33_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__34 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__34_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__34_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__35 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__35_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.E"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__36 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__36_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__36_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__37 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__37_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__37_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__38 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__38_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.e"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__39 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__39_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__39_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__40 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__40_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__40_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__41 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__41_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.c"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__42 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__42_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__42_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__43 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__43_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__43_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__44 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__44_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.F"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__45 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__45_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__45_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__46 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__46_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__46_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__47 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__47_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.a"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__48 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__48_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__48_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__49 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__49_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__49_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__50 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__50_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.b"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__51 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__51_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__52_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__51_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__52 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__52_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__52_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__53 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__53_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.B"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__54 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__54_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__54_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__55 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__55_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__55_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__56 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__56_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__57_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.h"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__57 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__57_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__58_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__57_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__58 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__58_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__59_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__58_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__59 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__59_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__60_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.K"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__60 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__60_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__61_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__60_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__61 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__61_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__62_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__61_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__62 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__62_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__63_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.k"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__63 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__63_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__64_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__63_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__64 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__64_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__65_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__64_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__65 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__65_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__66_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.H"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__66 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__66_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__67_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__66_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__67 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__67_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__68_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__67_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__68 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__68_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__69_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.m"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__69 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__69_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__70_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__69_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__70 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__70_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__71_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__70_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__71 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__71_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__72_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.s"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__72 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__72_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__73_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__72_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__73 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__73_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__74_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__73_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__74 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__74_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__75_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.S"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__75 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__75_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__76_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__75_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__76 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__76_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__77_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__76_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__77 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__77_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__78_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.A"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__78 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__78_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__79_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__78_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__79 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__79_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__80_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__79_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__80 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__80_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__81_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.n"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__81 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__81_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__82_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__81_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__82 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__82_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__83_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__82_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__83 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__83_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__84_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.N"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__84 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__84_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__85_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__84_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__85 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__85_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__86_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__85_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__86 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__86_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__87_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.V"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__87 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__87_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__88_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__87_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__88 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__88_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__89_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__88_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__89 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__89_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__90_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.z"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__90 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__90_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__91_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__90_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__91 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__91_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__92_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__91_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__92 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__92_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__93_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.v"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__93 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__93_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__94_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__93_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__94 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__94_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__95_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__94_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__95 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__95_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__96_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.O"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__96 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__96_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__97_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__96_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__97 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__97_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__98_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__97_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__98 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__98_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__99_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.X"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__99 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__99_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__100_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__99_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__100 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__100_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__101_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__100_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__101 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__101_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__102_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.x"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__102 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__102_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__103_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__102_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__103 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__103_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__104_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__103_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__104 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__104_value;
static const lean_string_object l_Std_Time_instReprModifier_repr___closed__105_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.Time.Modifier.Z"};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__105 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__105_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__106_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__105_value)}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__106 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__106_value;
static const lean_ctor_object l_Std_Time_instReprModifier_repr___closed__107_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprModifier_repr___closed__106_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprModifier_repr___closed__107 = (const lean_object*)&l_Std_Time_instReprModifier_repr___closed__107_value;
LEAN_EXPORT lean_object* l_Std_Time_instReprModifier_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instReprModifier_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Time_instReprModifier___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_instReprModifier_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_instReprModifier___closed__0 = (const lean_object*)&l_Std_Time_instReprModifier___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Time_instReprModifier = (const lean_object*)&l_Std_Time_instReprModifier___closed__0_value;
static const lean_ctor_object l_Std_Time_instInhabitedModifier_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Std_Time_instInhabitedModifier_default___closed__0 = (const lean_object*)&l_Std_Time_instInhabitedModifier_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Time_instInhabitedModifier_default = (const lean_object*)&l_Std_Time_instInhabitedModifier_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Time_instInhabitedModifier = (const lean_object*)&l_Std_Time_instInhabitedModifier_default___closed__0_value;
static const lean_string_object l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "invalid quantity of characters for '"};
static const lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg___closed__0_value;
static const lean_string_object l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg___closed__1 = (const lean_object*)&l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg___closed__1_value;
static const lean_string_object l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg___closed__2 = (const lean_object*)&l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg___closed__2_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Time_Format_Modifier_0__Std_Time_parseText___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_Text_classify___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseText___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Modifier_0__Std_Time_parseText___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseText(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_classifyNumberMax(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_classifyNumberMax___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Time_Format_Modifier_0__Std_Time_classifySingleNumber___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_classifySingleNumber___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Modifier_0__Std_Time_classifySingleNumber___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_classifySingleNumber(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_classifySingleNumber___boxed(lean_object*);
static const lean_ctor_object l___private_Std_Time_Format_Modifier_0__Std_Time_classifyWeekdayText___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_classifyWeekdayText___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Modifier_0__Std_Time_classifyWeekdayText___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_classifyWeekdayText(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_classifyWeekdayText___boxed(lean_object*);
static const lean_closure_object l___private_Std_Time_Format_Modifier_0__Std_Time_parseWeekdayText___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Time_Format_Modifier_0__Std_Time_classifyWeekdayText___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseWeekdayText___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Modifier_0__Std_Time_parseWeekdayText___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseWeekdayText(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Time_Format_Modifier_0__Std_Time_parseFraction___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_Fraction_classify, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseFraction___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Modifier_0__Std_Time_parseFraction___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseFraction(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseNumber(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseNumber___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Time_Format_Modifier_0__Std_Time_parseYear___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_Year_classify, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseYear___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Modifier_0__Std_Time_parseYear___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseYear(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Time_Format_Modifier_0__Std_Time_parseOffsetX___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_OffsetX_classify___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseOffsetX___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Modifier_0__Std_Time_parseOffsetX___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseOffsetX(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Time_Format_Modifier_0__Std_Time_parseOffsetZ___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_OffsetZ_classify___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseOffsetZ___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Modifier_0__Std_Time_parseOffsetZ___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseOffsetZ(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Time_Format_Modifier_0__Std_Time_parseOffsetO___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_OffsetO_classify___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseOffsetO___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Modifier_0__Std_Time_parseOffsetO___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseOffsetO(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Std_Time_Format_Modifier_0__Std_Time_parseZoneId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "': must be 1 or 2"};
static const lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseZoneId___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Modifier_0__Std_Time_parseZoneId___closed__0_value;
static const lean_ctor_object l___private_Std_Time_Format_Modifier_0__Std_Time_parseZoneId___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 29}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseZoneId___closed__1 = (const lean_object*)&l___private_Std_Time_Format_Modifier_0__Std_Time_parseZoneId___closed__1_value;
static const lean_ctor_object l___private_Std_Time_Format_Modifier_0__Std_Time_parseZoneId___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 29}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseZoneId___closed__2 = (const lean_object*)&l___private_Std_Time_Format_Modifier_0__Std_Time_parseZoneId___closed__2_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseZoneId(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Time_Format_Modifier_0__Std_Time_parseNumberText___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_classifyNumberText, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseNumberText___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Modifier_0__Std_Time_parseNumberText___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseNumberText(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Time_Format_Modifier_0__Std_Time_classifyWeekdayNumberText___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_classifyWeekdayNumberText___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Modifier_0__Std_Time_classifyWeekdayNumberText___closed__0_value;
static const lean_ctor_object l___private_Std_Time_Format_Modifier_0__Std_Time_classifyWeekdayNumberText___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Time_Format_Modifier_0__Std_Time_classifyWeekdayNumberText___closed__0_value)}};
static const lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_classifyWeekdayNumberText___closed__1 = (const lean_object*)&l___private_Std_Time_Format_Modifier_0__Std_Time_classifyWeekdayNumberText___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_classifyWeekdayNumberText(lean_object*);
static const lean_closure_object l___private_Std_Time_Format_Modifier_0__Std_Time_parseWeekdayNumberText___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Time_Format_Modifier_0__Std_Time_classifyWeekdayNumberText, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseWeekdayNumberText___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Modifier_0__Std_Time_parseWeekdayNumberText___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseWeekdayNumberText(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Time_Format_Modifier_0__Std_Time_classifyStandaloneWeekdayNumberText___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_classifyStandaloneWeekdayNumberText___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Modifier_0__Std_Time_classifyStandaloneWeekdayNumberText___closed__0_value;
static const lean_ctor_object l___private_Std_Time_Format_Modifier_0__Std_Time_classifyStandaloneWeekdayNumberText___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Time_Format_Modifier_0__Std_Time_classifyStandaloneWeekdayNumberText___closed__0_value)}};
static const lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_classifyStandaloneWeekdayNumberText___closed__1 = (const lean_object*)&l___private_Std_Time_Format_Modifier_0__Std_Time_classifyStandaloneWeekdayNumberText___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_classifyStandaloneWeekdayNumberText(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_classifyStandaloneWeekdayNumberText___boxed(lean_object*);
static const lean_closure_object l___private_Std_Time_Format_Modifier_0__Std_Time_parseStandaloneWeekdayNumberText___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Time_Format_Modifier_0__Std_Time_classifyStandaloneWeekdayNumberText___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseStandaloneWeekdayNumberText___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Modifier_0__Std_Time_parseStandaloneWeekdayNumberText___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseStandaloneWeekdayNumberText(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseAMPM___lam__0(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseAMPM___lam__0___boxed(lean_object*);
static const lean_closure_object l___private_Std_Time_Format_Modifier_0__Std_Time_parseAMPM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Time_Format_Modifier_0__Std_Time_parseAMPM___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseAMPM___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Modifier_0__Std_Time_parseAMPM___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseAMPM(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseDayPeriod___lam__0(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseDayPeriod___lam__0___boxed(lean_object*);
static const lean_closure_object l___private_Std_Time_Format_Modifier_0__Std_Time_parseDayPeriod___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Time_Format_Modifier_0__Std_Time_parseDayPeriod___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseDayPeriod___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Modifier_0__Std_Time_parseDayPeriod___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseDayPeriod(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseBPeriod___lam__0(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseBPeriod___lam__0___boxed(lean_object*);
static const lean_closure_object l___private_Std_Time_Format_Modifier_0__Std_Time_parseBPeriod___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Time_Format_Modifier_0__Std_Time_parseBPeriod___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseBPeriod___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Modifier_0__Std_Time_parseBPeriod___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseBPeriod(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseZoneName(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__0(uint8_t);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__1(uint8_t);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__2(uint8_t);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__2___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__3(uint8_t);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__3___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__4(uint8_t);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__4___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__5(uint8_t);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__5___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__6(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__7(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__8(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__9(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__10(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__11(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__12(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__13(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__14(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__15(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__16(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__17(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__18(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__19(uint8_t);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__19___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__20(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__21(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__22(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__23(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__24(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__25(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__26(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__27(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__28(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__29(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__30(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__31(uint8_t);
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__31___boxed(lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'x'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__1___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__1___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__1___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__1___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__1___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__1(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__33___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'Y'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__33___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__33___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__33___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__33___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__33___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__33___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__33(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'n'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__8___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__8___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__8___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__8___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__8___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__8___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__8(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__35___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'G'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__35___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__35___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__35___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__35___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__35___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__35___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__35(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'V'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__6___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__6___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__6___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__6___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__6___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__6(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'S'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__10___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__10___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__10___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__10___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__10___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__10___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__10(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__16___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'h'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__16___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__16___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__16___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__16___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__16___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__16___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__16(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'Q'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__27___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__27___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__27___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__27___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__27___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__27___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__27(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__31___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'D'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__31___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__31___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__31___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__31___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__31___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__31___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__31(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'X'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__2___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__2___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__2___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__2___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__2___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__2(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'z'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__5___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__5___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__5___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__5___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__5___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__5(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__11___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 's'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__11___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__11___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__11___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__11___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__11___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__11___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__11(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__15___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'K'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__15___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__15___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__15___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__15___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__15___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__15___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__15(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__22___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'e'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__22___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__22___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__22___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__22___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__22___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__22___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__22(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__30___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'M'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__30___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__30___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__30___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__30___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__30___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__30___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__30(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__25___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'w'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__25___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__25___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__25___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__25___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__25___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__25___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__25(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__28___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'd'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__28___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__28___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__28___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__28___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__28___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__28___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__28(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'c'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__21___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__21___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__21___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__21___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__21___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__21(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__23___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'E'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__23___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__23___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__23___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__23___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__23___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__23___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__23(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__19___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'a'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__19___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__19___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__19___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__19___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__19___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__19___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__19(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'O'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__3___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__3___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__3___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__3___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__3___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__3(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'A'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__9___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__9___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__9___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__9___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__9___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__9___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__9(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__29___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'L'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__29___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__29___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__29___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__29___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__29___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__29___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__29(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__26___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'q'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__26___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__26___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__26___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__26___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__26___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__26___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__26(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__13___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'H'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__13___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__13___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__13___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__13___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__13___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__13___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__13(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'v'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__4___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__4___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__4___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__4___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__4___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__4(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__24___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'W'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__24___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__24___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__24___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__24___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__24___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__24___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__24(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__14___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'k'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__14___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__14___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__14___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__14___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__14___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__14___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__14(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__34___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'y'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__34___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__34___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__34___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__34___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__34___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__34___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__34(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__18___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'b'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__18___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__18___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__18___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__18___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__18___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__18___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__18(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__12___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'm'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__12___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__12___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__12___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__12___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__12___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__12___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__12(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__32___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'u'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__32___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__32___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__32___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__32___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__32___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__32___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__32(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'Z'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__0___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__0___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__0___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__0___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'N'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__7___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__7___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__7___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__7___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__7___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__7(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__20___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'F'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__20___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__20___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__20___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__20___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__20___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__20___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__20(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__17___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: 'B'"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__17___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__17___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__17___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__17___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__17___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__17___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__17(lean_object*, lean_object*);
static const lean_closure_object l_Std_Time_parseModifier___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__0 = (const lean_object*)&l_Std_Time_parseModifier___closed__0_value;
static const lean_string_object l_Std_Time_parseModifier___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "Z"};
static const lean_object* l_Std_Time_parseModifier___closed__1 = (const lean_object*)&l_Std_Time_parseModifier___closed__1_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__2 = (const lean_object*)&l_Std_Time_parseModifier___closed__2_value;
static const lean_string_object l_Std_Time_parseModifier___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l_Std_Time_parseModifier___closed__3 = (const lean_object*)&l_Std_Time_parseModifier___closed__3_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__2___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__4 = (const lean_object*)&l_Std_Time_parseModifier___closed__4_value;
static const lean_string_object l_Std_Time_parseModifier___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "X"};
static const lean_object* l_Std_Time_parseModifier___closed__5 = (const lean_object*)&l_Std_Time_parseModifier___closed__5_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__3___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__6 = (const lean_object*)&l_Std_Time_parseModifier___closed__6_value;
static const lean_string_object l_Std_Time_parseModifier___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "O"};
static const lean_object* l_Std_Time_parseModifier___closed__7 = (const lean_object*)&l_Std_Time_parseModifier___closed__7_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__4___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__8 = (const lean_object*)&l_Std_Time_parseModifier___closed__8_value;
static const lean_string_object l_Std_Time_parseModifier___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "v"};
static const lean_object* l_Std_Time_parseModifier___closed__9 = (const lean_object*)&l_Std_Time_parseModifier___closed__9_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__5___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__10 = (const lean_object*)&l_Std_Time_parseModifier___closed__10_value;
static const lean_string_object l_Std_Time_parseModifier___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "z"};
static const lean_object* l_Std_Time_parseModifier___closed__11 = (const lean_object*)&l_Std_Time_parseModifier___closed__11_value;
static const lean_string_object l_Std_Time_parseModifier___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "V"};
static const lean_object* l_Std_Time_parseModifier___closed__12 = (const lean_object*)&l_Std_Time_parseModifier___closed__12_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__6, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__13 = (const lean_object*)&l_Std_Time_parseModifier___closed__13_value;
static const lean_string_object l_Std_Time_parseModifier___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "N"};
static const lean_object* l_Std_Time_parseModifier___closed__14 = (const lean_object*)&l_Std_Time_parseModifier___closed__14_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__7, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__15 = (const lean_object*)&l_Std_Time_parseModifier___closed__15_value;
static const lean_string_object l_Std_Time_parseModifier___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "n"};
static const lean_object* l_Std_Time_parseModifier___closed__16 = (const lean_object*)&l_Std_Time_parseModifier___closed__16_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__8, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__17 = (const lean_object*)&l_Std_Time_parseModifier___closed__17_value;
static const lean_string_object l_Std_Time_parseModifier___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "A"};
static const lean_object* l_Std_Time_parseModifier___closed__18 = (const lean_object*)&l_Std_Time_parseModifier___closed__18_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__9, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__19 = (const lean_object*)&l_Std_Time_parseModifier___closed__19_value;
static const lean_string_object l_Std_Time_parseModifier___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "S"};
static const lean_object* l_Std_Time_parseModifier___closed__20 = (const lean_object*)&l_Std_Time_parseModifier___closed__20_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__10, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__21 = (const lean_object*)&l_Std_Time_parseModifier___closed__21_value;
static const lean_string_object l_Std_Time_parseModifier___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "s"};
static const lean_object* l_Std_Time_parseModifier___closed__22 = (const lean_object*)&l_Std_Time_parseModifier___closed__22_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__11, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__23 = (const lean_object*)&l_Std_Time_parseModifier___closed__23_value;
static const lean_string_object l_Std_Time_parseModifier___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "m"};
static const lean_object* l_Std_Time_parseModifier___closed__24 = (const lean_object*)&l_Std_Time_parseModifier___closed__24_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__12, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__25 = (const lean_object*)&l_Std_Time_parseModifier___closed__25_value;
static const lean_string_object l_Std_Time_parseModifier___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "H"};
static const lean_object* l_Std_Time_parseModifier___closed__26 = (const lean_object*)&l_Std_Time_parseModifier___closed__26_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__13, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__27 = (const lean_object*)&l_Std_Time_parseModifier___closed__27_value;
static const lean_string_object l_Std_Time_parseModifier___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "k"};
static const lean_object* l_Std_Time_parseModifier___closed__28 = (const lean_object*)&l_Std_Time_parseModifier___closed__28_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__14, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__29 = (const lean_object*)&l_Std_Time_parseModifier___closed__29_value;
static const lean_string_object l_Std_Time_parseModifier___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "K"};
static const lean_object* l_Std_Time_parseModifier___closed__30 = (const lean_object*)&l_Std_Time_parseModifier___closed__30_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__15, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__31 = (const lean_object*)&l_Std_Time_parseModifier___closed__31_value;
static const lean_string_object l_Std_Time_parseModifier___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "h"};
static const lean_object* l_Std_Time_parseModifier___closed__32 = (const lean_object*)&l_Std_Time_parseModifier___closed__32_value;
static const lean_string_object l_Std_Time_parseModifier___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "B"};
static const lean_object* l_Std_Time_parseModifier___closed__33 = (const lean_object*)&l_Std_Time_parseModifier___closed__33_value;
static const lean_string_object l_Std_Time_parseModifier___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "b"};
static const lean_object* l_Std_Time_parseModifier___closed__34 = (const lean_object*)&l_Std_Time_parseModifier___closed__34_value;
static const lean_string_object l_Std_Time_parseModifier___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "a"};
static const lean_object* l_Std_Time_parseModifier___closed__35 = (const lean_object*)&l_Std_Time_parseModifier___closed__35_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__16, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__36 = (const lean_object*)&l_Std_Time_parseModifier___closed__36_value;
static const lean_string_object l_Std_Time_parseModifier___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "F"};
static const lean_object* l_Std_Time_parseModifier___closed__37 = (const lean_object*)&l_Std_Time_parseModifier___closed__37_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__17, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__38 = (const lean_object*)&l_Std_Time_parseModifier___closed__38_value;
static const lean_string_object l_Std_Time_parseModifier___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "c"};
static const lean_object* l_Std_Time_parseModifier___closed__39 = (const lean_object*)&l_Std_Time_parseModifier___closed__39_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__18, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__40 = (const lean_object*)&l_Std_Time_parseModifier___closed__40_value;
static const lean_string_object l_Std_Time_parseModifier___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "e"};
static const lean_object* l_Std_Time_parseModifier___closed__41 = (const lean_object*)&l_Std_Time_parseModifier___closed__41_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__19___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__42 = (const lean_object*)&l_Std_Time_parseModifier___closed__42_value;
static const lean_string_object l_Std_Time_parseModifier___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "E"};
static const lean_object* l_Std_Time_parseModifier___closed__43 = (const lean_object*)&l_Std_Time_parseModifier___closed__43_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__20, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__44 = (const lean_object*)&l_Std_Time_parseModifier___closed__44_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Time_Format_Modifier_0__Std_Time_classifySingleNumber___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__45 = (const lean_object*)&l_Std_Time_parseModifier___closed__45_value;
static const lean_string_object l_Std_Time_parseModifier___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "W"};
static const lean_object* l_Std_Time_parseModifier___closed__46 = (const lean_object*)&l_Std_Time_parseModifier___closed__46_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__21, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__47 = (const lean_object*)&l_Std_Time_parseModifier___closed__47_value;
static const lean_string_object l_Std_Time_parseModifier___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "w"};
static const lean_object* l_Std_Time_parseModifier___closed__48 = (const lean_object*)&l_Std_Time_parseModifier___closed__48_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__22, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__49 = (const lean_object*)&l_Std_Time_parseModifier___closed__49_value;
static const lean_string_object l_Std_Time_parseModifier___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "q"};
static const lean_object* l_Std_Time_parseModifier___closed__50 = (const lean_object*)&l_Std_Time_parseModifier___closed__50_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__23, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__51 = (const lean_object*)&l_Std_Time_parseModifier___closed__51_value;
static const lean_string_object l_Std_Time_parseModifier___closed__52_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "Q"};
static const lean_object* l_Std_Time_parseModifier___closed__52 = (const lean_object*)&l_Std_Time_parseModifier___closed__52_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__24, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__53 = (const lean_object*)&l_Std_Time_parseModifier___closed__53_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Time_Format_Modifier_0__Std_Time_classifyNumberMax___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))} };
static const lean_object* l_Std_Time_parseModifier___closed__54 = (const lean_object*)&l_Std_Time_parseModifier___closed__54_value;
static const lean_string_object l_Std_Time_parseModifier___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "d"};
static const lean_object* l_Std_Time_parseModifier___closed__55 = (const lean_object*)&l_Std_Time_parseModifier___closed__55_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__25, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__56 = (const lean_object*)&l_Std_Time_parseModifier___closed__56_value;
static const lean_string_object l_Std_Time_parseModifier___closed__57_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "L"};
static const lean_object* l_Std_Time_parseModifier___closed__57 = (const lean_object*)&l_Std_Time_parseModifier___closed__57_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__58_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__26, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__58 = (const lean_object*)&l_Std_Time_parseModifier___closed__58_value;
static const lean_string_object l_Std_Time_parseModifier___closed__59_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "M"};
static const lean_object* l_Std_Time_parseModifier___closed__59 = (const lean_object*)&l_Std_Time_parseModifier___closed__59_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__60_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__27, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__60 = (const lean_object*)&l_Std_Time_parseModifier___closed__60_value;
static const lean_string_object l_Std_Time_parseModifier___closed__61_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "D"};
static const lean_object* l_Std_Time_parseModifier___closed__61 = (const lean_object*)&l_Std_Time_parseModifier___closed__61_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__62_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Time_Format_Modifier_0__Std_Time_classifyNumberMax___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1))} };
static const lean_object* l_Std_Time_parseModifier___closed__62 = (const lean_object*)&l_Std_Time_parseModifier___closed__62_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__63_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__28, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__63 = (const lean_object*)&l_Std_Time_parseModifier___closed__63_value;
static const lean_string_object l_Std_Time_parseModifier___closed__64_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "u"};
static const lean_object* l_Std_Time_parseModifier___closed__64 = (const lean_object*)&l_Std_Time_parseModifier___closed__64_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__65_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__29, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__65 = (const lean_object*)&l_Std_Time_parseModifier___closed__65_value;
static const lean_string_object l_Std_Time_parseModifier___closed__66_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "Y"};
static const lean_object* l_Std_Time_parseModifier___closed__66 = (const lean_object*)&l_Std_Time_parseModifier___closed__66_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__67_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__30, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__67 = (const lean_object*)&l_Std_Time_parseModifier___closed__67_value;
static const lean_string_object l_Std_Time_parseModifier___closed__68_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "y"};
static const lean_object* l_Std_Time_parseModifier___closed__68 = (const lean_object*)&l_Std_Time_parseModifier___closed__68_value;
static const lean_string_object l_Std_Time_parseModifier___closed__69_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "G"};
static const lean_object* l_Std_Time_parseModifier___closed__69 = (const lean_object*)&l_Std_Time_parseModifier___closed__69_value;
static const lean_closure_object l_Std_Time_parseModifier___closed__70_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_parseModifier___lam__31___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_parseModifier___closed__70 = (const lean_object*)&l_Std_Time_parseModifier___closed__70_value;
LEAN_EXPORT lean_object* l_Std_Time_parseModifier(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Text_ctorIdx___impl(uint8_t v_x_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_box(v_x_1_);
v___x_3_ = lean_obj_tag_nat(v___x_2_);
lean_dec(v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Text_ctorIdx___impl___boxed(lean_object* v_x_4_){
_start:
{
uint8_t v_x_4__boxed_5_; lean_object* v_res_6_; 
v_x_4__boxed_5_ = lean_unbox(v_x_4_);
v_res_6_ = l_Std_Time_Text_ctorIdx___impl(v_x_4__boxed_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Text_ctorElim___redArg(lean_object* v_k_7_){
_start:
{
lean_inc(v_k_7_);
return v_k_7_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Text_ctorElim___redArg___boxed(lean_object* v_k_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l_Std_Time_Text_ctorElim___redArg(v_k_8_);
lean_dec(v_k_8_);
return v_res_9_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Text_ctorElim(lean_object* v_motive_10_, lean_object* v_ctorIdx_11_, uint8_t v_t_12_, lean_object* v_h_13_, lean_object* v_k_14_){
_start:
{
lean_inc(v_k_14_);
return v_k_14_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Text_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
uint8_t v_t_boxed_20_; lean_object* v_res_21_; 
v_t_boxed_20_ = lean_unbox(v_t_17_);
v_res_21_ = l_Std_Time_Text_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_boxed_20_, v_h_18_, v_k_19_);
lean_dec(v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Text_short_elim___redArg(lean_object* v_short_22_){
_start:
{
lean_inc(v_short_22_);
return v_short_22_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Text_short_elim___redArg___boxed(lean_object* v_short_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Std_Time_Text_short_elim___redArg(v_short_23_);
lean_dec(v_short_23_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Text_short_elim(lean_object* v_motive_25_, uint8_t v_t_26_, lean_object* v_h_27_, lean_object* v_short_28_){
_start:
{
lean_inc(v_short_28_);
return v_short_28_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Text_short_elim___boxed(lean_object* v_motive_29_, lean_object* v_t_30_, lean_object* v_h_31_, lean_object* v_short_32_){
_start:
{
uint8_t v_t_boxed_33_; lean_object* v_res_34_; 
v_t_boxed_33_ = lean_unbox(v_t_30_);
v_res_34_ = l_Std_Time_Text_short_elim(v_motive_29_, v_t_boxed_33_, v_h_31_, v_short_32_);
lean_dec(v_short_32_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Text_full_elim___redArg(lean_object* v_full_35_){
_start:
{
lean_inc(v_full_35_);
return v_full_35_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Text_full_elim___redArg___boxed(lean_object* v_full_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_Std_Time_Text_full_elim___redArg(v_full_36_);
lean_dec(v_full_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Text_full_elim(lean_object* v_motive_38_, uint8_t v_t_39_, lean_object* v_h_40_, lean_object* v_full_41_){
_start:
{
lean_inc(v_full_41_);
return v_full_41_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Text_full_elim___boxed(lean_object* v_motive_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_full_45_){
_start:
{
uint8_t v_t_boxed_46_; lean_object* v_res_47_; 
v_t_boxed_46_ = lean_unbox(v_t_43_);
v_res_47_ = l_Std_Time_Text_full_elim(v_motive_42_, v_t_boxed_46_, v_h_44_, v_full_45_);
lean_dec(v_full_45_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Text_narrow_elim___redArg(lean_object* v_narrow_48_){
_start:
{
lean_inc(v_narrow_48_);
return v_narrow_48_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Text_narrow_elim___redArg___boxed(lean_object* v_narrow_49_){
_start:
{
lean_object* v_res_50_; 
v_res_50_ = l_Std_Time_Text_narrow_elim___redArg(v_narrow_49_);
lean_dec(v_narrow_49_);
return v_res_50_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Text_narrow_elim(lean_object* v_motive_51_, uint8_t v_t_52_, lean_object* v_h_53_, lean_object* v_narrow_54_){
_start:
{
lean_inc(v_narrow_54_);
return v_narrow_54_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Text_narrow_elim___boxed(lean_object* v_motive_55_, lean_object* v_t_56_, lean_object* v_h_57_, lean_object* v_narrow_58_){
_start:
{
uint8_t v_t_boxed_59_; lean_object* v_res_60_; 
v_t_boxed_59_ = lean_unbox(v_t_56_);
v_res_60_ = l_Std_Time_Text_narrow_elim(v_motive_55_, v_t_boxed_59_, v_h_57_, v_narrow_58_);
lean_dec(v_narrow_58_);
return v_res_60_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Text_twoLetterShort_elim___redArg(lean_object* v_twoLetterShort_61_){
_start:
{
lean_inc(v_twoLetterShort_61_);
return v_twoLetterShort_61_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Text_twoLetterShort_elim___redArg___boxed(lean_object* v_twoLetterShort_62_){
_start:
{
lean_object* v_res_63_; 
v_res_63_ = l_Std_Time_Text_twoLetterShort_elim___redArg(v_twoLetterShort_62_);
lean_dec(v_twoLetterShort_62_);
return v_res_63_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Text_twoLetterShort_elim(lean_object* v_motive_64_, uint8_t v_t_65_, lean_object* v_h_66_, lean_object* v_twoLetterShort_67_){
_start:
{
lean_inc(v_twoLetterShort_67_);
return v_twoLetterShort_67_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Text_twoLetterShort_elim___boxed(lean_object* v_motive_68_, lean_object* v_t_69_, lean_object* v_h_70_, lean_object* v_twoLetterShort_71_){
_start:
{
uint8_t v_t_boxed_72_; lean_object* v_res_73_; 
v_t_boxed_72_ = lean_unbox(v_t_69_);
v_res_73_ = l_Std_Time_Text_twoLetterShort_elim(v_motive_68_, v_t_boxed_72_, v_h_70_, v_twoLetterShort_71_);
lean_dec(v_twoLetterShort_71_);
return v_res_73_;
}
}
static lean_object* _init_l_Std_Time_instReprText_repr___closed__8(void){
_start:
{
lean_object* v___x_86_; lean_object* v___x_87_; 
v___x_86_ = lean_unsigned_to_nat(2u);
v___x_87_ = lean_nat_to_int(v___x_86_);
return v___x_87_;
}
}
static lean_object* _init_l_Std_Time_instReprText_repr___closed__9(void){
_start:
{
lean_object* v___x_88_; lean_object* v___x_89_; 
v___x_88_ = lean_unsigned_to_nat(1u);
v___x_89_ = lean_nat_to_int(v___x_88_);
return v___x_89_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprText_repr(uint8_t v_x_90_, lean_object* v_prec_91_){
_start:
{
lean_object* v___y_93_; lean_object* v___y_100_; lean_object* v___y_107_; lean_object* v___y_114_; 
switch(v_x_90_)
{
case 0:
{
lean_object* v___x_120_; uint8_t v___x_121_; 
v___x_120_ = lean_unsigned_to_nat(1024u);
v___x_121_ = lean_nat_dec_le(v___x_120_, v_prec_91_);
if (v___x_121_ == 0)
{
lean_object* v___x_122_; 
v___x_122_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_93_ = v___x_122_;
goto v___jp_92_;
}
else
{
lean_object* v___x_123_; 
v___x_123_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_93_ = v___x_123_;
goto v___jp_92_;
}
}
case 1:
{
lean_object* v___x_124_; uint8_t v___x_125_; 
v___x_124_ = lean_unsigned_to_nat(1024u);
v___x_125_ = lean_nat_dec_le(v___x_124_, v_prec_91_);
if (v___x_125_ == 0)
{
lean_object* v___x_126_; 
v___x_126_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_100_ = v___x_126_;
goto v___jp_99_;
}
else
{
lean_object* v___x_127_; 
v___x_127_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_100_ = v___x_127_;
goto v___jp_99_;
}
}
case 2:
{
lean_object* v___x_128_; uint8_t v___x_129_; 
v___x_128_ = lean_unsigned_to_nat(1024u);
v___x_129_ = lean_nat_dec_le(v___x_128_, v_prec_91_);
if (v___x_129_ == 0)
{
lean_object* v___x_130_; 
v___x_130_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_107_ = v___x_130_;
goto v___jp_106_;
}
else
{
lean_object* v___x_131_; 
v___x_131_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_107_ = v___x_131_;
goto v___jp_106_;
}
}
default: 
{
lean_object* v___x_132_; uint8_t v___x_133_; 
v___x_132_ = lean_unsigned_to_nat(1024u);
v___x_133_ = lean_nat_dec_le(v___x_132_, v_prec_91_);
if (v___x_133_ == 0)
{
lean_object* v___x_134_; 
v___x_134_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_114_ = v___x_134_;
goto v___jp_113_;
}
else
{
lean_object* v___x_135_; 
v___x_135_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_114_ = v___x_135_;
goto v___jp_113_;
}
}
}
v___jp_92_:
{
lean_object* v___x_94_; lean_object* v___x_95_; uint8_t v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; 
v___x_94_ = ((lean_object*)(l_Std_Time_instReprText_repr___closed__1));
lean_inc(v___y_93_);
v___x_95_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_95_, 0, v___y_93_);
lean_ctor_set(v___x_95_, 1, v___x_94_);
v___x_96_ = 0;
v___x_97_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_97_, 0, v___x_95_);
lean_ctor_set_uint8(v___x_97_, sizeof(void*)*1, v___x_96_);
v___x_98_ = l_Repr_addAppParen(v___x_97_, v_prec_91_);
return v___x_98_;
}
v___jp_99_:
{
lean_object* v___x_101_; lean_object* v___x_102_; uint8_t v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; 
v___x_101_ = ((lean_object*)(l_Std_Time_instReprText_repr___closed__3));
lean_inc(v___y_100_);
v___x_102_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_102_, 0, v___y_100_);
lean_ctor_set(v___x_102_, 1, v___x_101_);
v___x_103_ = 0;
v___x_104_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_104_, 0, v___x_102_);
lean_ctor_set_uint8(v___x_104_, sizeof(void*)*1, v___x_103_);
v___x_105_ = l_Repr_addAppParen(v___x_104_, v_prec_91_);
return v___x_105_;
}
v___jp_106_:
{
lean_object* v___x_108_; lean_object* v___x_109_; uint8_t v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; 
v___x_108_ = ((lean_object*)(l_Std_Time_instReprText_repr___closed__5));
lean_inc(v___y_107_);
v___x_109_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_109_, 0, v___y_107_);
lean_ctor_set(v___x_109_, 1, v___x_108_);
v___x_110_ = 0;
v___x_111_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_111_, 0, v___x_109_);
lean_ctor_set_uint8(v___x_111_, sizeof(void*)*1, v___x_110_);
v___x_112_ = l_Repr_addAppParen(v___x_111_, v_prec_91_);
return v___x_112_;
}
v___jp_113_:
{
lean_object* v___x_115_; lean_object* v___x_116_; uint8_t v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; 
v___x_115_ = ((lean_object*)(l_Std_Time_instReprText_repr___closed__7));
lean_inc(v___y_114_);
v___x_116_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_116_, 0, v___y_114_);
lean_ctor_set(v___x_116_, 1, v___x_115_);
v___x_117_ = 0;
v___x_118_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_118_, 0, v___x_116_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*1, v___x_117_);
v___x_119_ = l_Repr_addAppParen(v___x_118_, v_prec_91_);
return v___x_119_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprText_repr___boxed(lean_object* v_x_136_, lean_object* v_prec_137_){
_start:
{
uint8_t v_x_225__boxed_138_; lean_object* v_res_139_; 
v_x_225__boxed_138_ = lean_unbox(v_x_136_);
v_res_139_ = l_Std_Time_instReprText_repr(v_x_225__boxed_138_, v_prec_137_);
lean_dec(v_prec_137_);
return v_res_139_;
}
}
static uint8_t _init_l_Std_Time_instInhabitedText_default(void){
_start:
{
uint8_t v___x_142_; 
v___x_142_ = 0;
return v___x_142_;
}
}
static uint8_t _init_l_Std_Time_instInhabitedText(void){
_start:
{
uint8_t v___x_143_; 
v___x_143_ = 0;
return v___x_143_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Text_classify(lean_object* v_num_153_){
_start:
{
lean_object* v___x_154_; uint8_t v___x_155_; 
v___x_154_ = lean_unsigned_to_nat(4u);
v___x_155_ = lean_nat_dec_lt(v_num_153_, v___x_154_);
if (v___x_155_ == 0)
{
uint8_t v___x_156_; 
v___x_156_ = lean_nat_dec_eq(v_num_153_, v___x_154_);
if (v___x_156_ == 0)
{
lean_object* v___x_157_; uint8_t v___x_158_; 
v___x_157_ = lean_unsigned_to_nat(5u);
v___x_158_ = lean_nat_dec_eq(v_num_153_, v___x_157_);
if (v___x_158_ == 0)
{
lean_object* v___x_159_; 
v___x_159_ = lean_box(0);
return v___x_159_;
}
else
{
lean_object* v___x_160_; 
v___x_160_ = ((lean_object*)(l_Std_Time_Text_classify___closed__0));
return v___x_160_;
}
}
else
{
lean_object* v___x_161_; 
v___x_161_ = ((lean_object*)(l_Std_Time_Text_classify___closed__1));
return v___x_161_;
}
}
else
{
lean_object* v___x_162_; 
v___x_162_ = ((lean_object*)(l_Std_Time_Text_classify___closed__2));
return v___x_162_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Text_classify___boxed(lean_object* v_num_163_){
_start:
{
lean_object* v_res_164_; 
v_res_164_ = l_Std_Time_Text_classify(v_num_163_);
lean_dec(v_num_163_);
return v_res_164_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Std_Time_instReprNumber_repr_spec__0(lean_object* v_a_165_){
_start:
{
lean_object* v___x_166_; 
v___x_166_ = lean_nat_to_int(v_a_165_);
return v___x_166_;
}
}
static lean_object* _init_l_Std_Time_instReprNumber_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_180_; lean_object* v___x_181_; 
v___x_180_ = lean_unsigned_to_nat(11u);
v___x_181_ = lean_nat_to_int(v___x_180_);
return v___x_181_;
}
}
static lean_object* _init_l_Std_Time_instReprNumber_repr___redArg___closed__9(void){
_start:
{
lean_object* v___x_183_; lean_object* v___x_184_; 
v___x_183_ = ((lean_object*)(l_Std_Time_instReprNumber_repr___redArg___closed__0));
v___x_184_ = lean_string_length(v___x_183_);
return v___x_184_;
}
}
static lean_object* _init_l_Std_Time_instReprNumber_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_185_; lean_object* v___x_186_; 
v___x_185_ = lean_obj_once(&l_Std_Time_instReprNumber_repr___redArg___closed__9, &l_Std_Time_instReprNumber_repr___redArg___closed__9_once, _init_l_Std_Time_instReprNumber_repr___redArg___closed__9);
v___x_186_ = lean_nat_to_int(v___x_185_);
return v___x_186_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprNumber_repr___redArg(lean_object* v_x_191_){
_start:
{
lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; uint8_t v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; 
v___x_192_ = ((lean_object*)(l_Std_Time_instReprNumber_repr___redArg___closed__6));
v___x_193_ = lean_obj_once(&l_Std_Time_instReprNumber_repr___redArg___closed__7, &l_Std_Time_instReprNumber_repr___redArg___closed__7_once, _init_l_Std_Time_instReprNumber_repr___redArg___closed__7);
v___x_194_ = l_Nat_reprFast(v_x_191_);
v___x_195_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_195_, 0, v___x_194_);
v___x_196_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_196_, 0, v___x_193_);
lean_ctor_set(v___x_196_, 1, v___x_195_);
v___x_197_ = 0;
v___x_198_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_198_, 0, v___x_196_);
lean_ctor_set_uint8(v___x_198_, sizeof(void*)*1, v___x_197_);
v___x_199_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_199_, 0, v___x_192_);
lean_ctor_set(v___x_199_, 1, v___x_198_);
v___x_200_ = lean_obj_once(&l_Std_Time_instReprNumber_repr___redArg___closed__10, &l_Std_Time_instReprNumber_repr___redArg___closed__10_once, _init_l_Std_Time_instReprNumber_repr___redArg___closed__10);
v___x_201_ = ((lean_object*)(l_Std_Time_instReprNumber_repr___redArg___closed__11));
v___x_202_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_202_, 0, v___x_201_);
lean_ctor_set(v___x_202_, 1, v___x_199_);
v___x_203_ = ((lean_object*)(l_Std_Time_instReprNumber_repr___redArg___closed__12));
v___x_204_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_204_, 0, v___x_202_);
lean_ctor_set(v___x_204_, 1, v___x_203_);
v___x_205_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_205_, 0, v___x_200_);
lean_ctor_set(v___x_205_, 1, v___x_204_);
v___x_206_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_206_, 0, v___x_205_);
lean_ctor_set_uint8(v___x_206_, sizeof(void*)*1, v___x_197_);
return v___x_206_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprNumber_repr___redArg___boxed(lean_object* v_x_207_){
_start:
{
lean_object* v_res_208_; 
v_res_208_ = l_Std_Time_instReprNumber_repr___redArg(v_x_207_);
lean_dec(v_x_207_);
return v_res_208_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprNumber_repr(lean_object* v_x_209_, lean_object* v_prec_210_){
_start:
{
lean_object* v___x_211_; 
v___x_211_ = l_Std_Time_instReprNumber_repr___redArg(v_x_209_);
return v___x_211_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprNumber_repr___boxed(lean_object* v_x_212_, lean_object* v_prec_213_){
_start:
{
lean_object* v_res_214_; 
v_res_214_ = l_Std_Time_instReprNumber_repr(v_x_212_, v_prec_213_);
lean_dec(v_prec_213_);
lean_dec(v_x_212_);
return v_res_214_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedNumber_default(void){
_start:
{
lean_object* v___x_217_; 
v___x_217_ = lean_unsigned_to_nat(0u);
return v___x_217_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedNumber(void){
_start:
{
lean_object* v___x_218_; 
v___x_218_ = lean_unsigned_to_nat(0u);
return v___x_218_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_classifyNumberText(lean_object* v_x_219_){
_start:
{
lean_object* v___x_220_; uint8_t v___x_221_; 
v___x_220_ = lean_unsigned_to_nat(3u);
v___x_221_ = lean_nat_dec_lt(v_x_219_, v___x_220_);
if (v___x_221_ == 0)
{
lean_object* v___x_222_; 
v___x_222_ = l_Std_Time_Text_classify(v_x_219_);
lean_dec(v_x_219_);
if (lean_obj_tag(v___x_222_) == 0)
{
lean_object* v___x_223_; 
v___x_223_ = lean_box(0);
return v___x_223_;
}
else
{
lean_object* v_val_224_; lean_object* v___x_226_; uint8_t v_isShared_227_; uint8_t v_isSharedCheck_232_; 
v_val_224_ = lean_ctor_get(v___x_222_, 0);
v_isSharedCheck_232_ = !lean_is_exclusive(v___x_222_);
if (v_isSharedCheck_232_ == 0)
{
v___x_226_ = v___x_222_;
v_isShared_227_ = v_isSharedCheck_232_;
goto v_resetjp_225_;
}
else
{
lean_inc(v_val_224_);
lean_dec(v___x_222_);
v___x_226_ = lean_box(0);
v_isShared_227_ = v_isSharedCheck_232_;
goto v_resetjp_225_;
}
v_resetjp_225_:
{
lean_object* v___x_228_; lean_object* v___x_230_; 
v___x_228_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_228_, 0, v_val_224_);
if (v_isShared_227_ == 0)
{
lean_ctor_set(v___x_226_, 0, v___x_228_);
v___x_230_ = v___x_226_;
goto v_reusejp_229_;
}
else
{
lean_object* v_reuseFailAlloc_231_; 
v_reuseFailAlloc_231_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_231_, 0, v___x_228_);
v___x_230_ = v_reuseFailAlloc_231_;
goto v_reusejp_229_;
}
v_reusejp_229_:
{
return v___x_230_;
}
}
}
}
else
{
lean_object* v___x_233_; lean_object* v___x_234_; 
v___x_233_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_233_, 0, v_x_219_);
v___x_234_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_234_, 0, v___x_233_);
return v___x_234_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Fraction_ctorIdx___impl(lean_object* v_x_235_){
_start:
{
lean_object* v___x_236_; 
v___x_236_ = lean_obj_tag_nat(v_x_235_);
return v___x_236_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Fraction_ctorIdx___impl___boxed(lean_object* v_x_237_){
_start:
{
lean_object* v_res_238_; 
v_res_238_ = l_Std_Time_Fraction_ctorIdx___impl(v_x_237_);
lean_dec(v_x_237_);
return v_res_238_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Fraction_ctorElim___redArg(lean_object* v_t_239_, lean_object* v_k_240_){
_start:
{
if (lean_obj_tag(v_t_239_) == 0)
{
return v_k_240_;
}
else
{
lean_object* v_digits_241_; lean_object* v___x_242_; 
v_digits_241_ = lean_ctor_get(v_t_239_, 0);
lean_inc(v_digits_241_);
lean_dec_ref_known(v_t_239_, 1);
v___x_242_ = lean_apply_1(v_k_240_, v_digits_241_);
return v___x_242_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Fraction_ctorElim(lean_object* v_motive_243_, lean_object* v_ctorIdx_244_, lean_object* v_t_245_, lean_object* v_h_246_, lean_object* v_k_247_){
_start:
{
lean_object* v___x_248_; 
v___x_248_ = l_Std_Time_Fraction_ctorElim___redArg(v_t_245_, v_k_247_);
return v___x_248_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Fraction_ctorElim___boxed(lean_object* v_motive_249_, lean_object* v_ctorIdx_250_, lean_object* v_t_251_, lean_object* v_h_252_, lean_object* v_k_253_){
_start:
{
lean_object* v_res_254_; 
v_res_254_ = l_Std_Time_Fraction_ctorElim(v_motive_249_, v_ctorIdx_250_, v_t_251_, v_h_252_, v_k_253_);
lean_dec(v_ctorIdx_250_);
return v_res_254_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Fraction_nano_elim___redArg(lean_object* v_t_255_, lean_object* v_nano_256_){
_start:
{
lean_object* v___x_257_; 
v___x_257_ = l_Std_Time_Fraction_ctorElim___redArg(v_t_255_, v_nano_256_);
return v___x_257_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Fraction_nano_elim(lean_object* v_motive_258_, lean_object* v_t_259_, lean_object* v_h_260_, lean_object* v_nano_261_){
_start:
{
lean_object* v___x_262_; 
v___x_262_ = l_Std_Time_Fraction_ctorElim___redArg(v_t_259_, v_nano_261_);
return v___x_262_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Fraction_truncated_elim___redArg(lean_object* v_t_263_, lean_object* v_truncated_264_){
_start:
{
lean_object* v___x_265_; 
v___x_265_ = l_Std_Time_Fraction_ctorElim___redArg(v_t_263_, v_truncated_264_);
return v___x_265_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Fraction_truncated_elim(lean_object* v_motive_266_, lean_object* v_t_267_, lean_object* v_h_268_, lean_object* v_truncated_269_){
_start:
{
lean_object* v___x_270_; 
v___x_270_ = l_Std_Time_Fraction_ctorElim___redArg(v_t_267_, v_truncated_269_);
return v___x_270_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprFraction_repr(lean_object* v_x_280_, lean_object* v_prec_281_){
_start:
{
lean_object* v___y_283_; 
if (lean_obj_tag(v_x_280_) == 0)
{
lean_object* v___x_289_; uint8_t v___x_290_; 
v___x_289_ = lean_unsigned_to_nat(1024u);
v___x_290_ = lean_nat_dec_le(v___x_289_, v_prec_281_);
if (v___x_290_ == 0)
{
lean_object* v___x_291_; 
v___x_291_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_283_ = v___x_291_;
goto v___jp_282_;
}
else
{
lean_object* v___x_292_; 
v___x_292_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_283_ = v___x_292_;
goto v___jp_282_;
}
}
else
{
lean_object* v_digits_293_; lean_object* v___x_295_; uint8_t v_isShared_296_; uint8_t v_isSharedCheck_313_; 
v_digits_293_ = lean_ctor_get(v_x_280_, 0);
v_isSharedCheck_313_ = !lean_is_exclusive(v_x_280_);
if (v_isSharedCheck_313_ == 0)
{
v___x_295_ = v_x_280_;
v_isShared_296_ = v_isSharedCheck_313_;
goto v_resetjp_294_;
}
else
{
lean_inc(v_digits_293_);
lean_dec(v_x_280_);
v___x_295_ = lean_box(0);
v_isShared_296_ = v_isSharedCheck_313_;
goto v_resetjp_294_;
}
v_resetjp_294_:
{
lean_object* v___y_298_; lean_object* v___x_309_; uint8_t v___x_310_; 
v___x_309_ = lean_unsigned_to_nat(1024u);
v___x_310_ = lean_nat_dec_le(v___x_309_, v_prec_281_);
if (v___x_310_ == 0)
{
lean_object* v___x_311_; 
v___x_311_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_298_ = v___x_311_;
goto v___jp_297_;
}
else
{
lean_object* v___x_312_; 
v___x_312_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_298_ = v___x_312_;
goto v___jp_297_;
}
v___jp_297_:
{
lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_302_; 
v___x_299_ = ((lean_object*)(l_Std_Time_instReprFraction_repr___closed__4));
v___x_300_ = l_Nat_reprFast(v_digits_293_);
lean_dec(v_digits_293_);
if (v_isShared_296_ == 0)
{
lean_ctor_set_tag(v___x_295_, 3);
lean_ctor_set(v___x_295_, 0, v___x_300_);
v___x_302_ = v___x_295_;
goto v_reusejp_301_;
}
else
{
lean_object* v_reuseFailAlloc_308_; 
v_reuseFailAlloc_308_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_308_, 0, v___x_300_);
v___x_302_ = v_reuseFailAlloc_308_;
goto v_reusejp_301_;
}
v_reusejp_301_:
{
lean_object* v___x_303_; lean_object* v___x_304_; uint8_t v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; 
v___x_303_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_303_, 0, v___x_299_);
lean_ctor_set(v___x_303_, 1, v___x_302_);
lean_inc(v___y_298_);
v___x_304_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_304_, 0, v___y_298_);
lean_ctor_set(v___x_304_, 1, v___x_303_);
v___x_305_ = 0;
v___x_306_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_306_, 0, v___x_304_);
lean_ctor_set_uint8(v___x_306_, sizeof(void*)*1, v___x_305_);
v___x_307_ = l_Repr_addAppParen(v___x_306_, v_prec_281_);
return v___x_307_;
}
}
}
}
v___jp_282_:
{
lean_object* v___x_284_; lean_object* v___x_285_; uint8_t v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; 
v___x_284_ = ((lean_object*)(l_Std_Time_instReprFraction_repr___closed__1));
lean_inc(v___y_283_);
v___x_285_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_285_, 0, v___y_283_);
lean_ctor_set(v___x_285_, 1, v___x_284_);
v___x_286_ = 0;
v___x_287_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_287_, 0, v___x_285_);
lean_ctor_set_uint8(v___x_287_, sizeof(void*)*1, v___x_286_);
v___x_288_ = l_Repr_addAppParen(v___x_287_, v_prec_281_);
return v___x_288_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprFraction_repr___boxed(lean_object* v_x_314_, lean_object* v_prec_315_){
_start:
{
lean_object* v_res_316_; 
v_res_316_ = l_Std_Time_instReprFraction_repr(v_x_314_, v_prec_315_);
lean_dec(v_prec_315_);
return v_res_316_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedFraction_default(void){
_start:
{
lean_object* v___x_319_; 
v___x_319_ = lean_box(0);
return v___x_319_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedFraction(void){
_start:
{
lean_object* v___x_320_; 
v___x_320_ = lean_box(0);
return v___x_320_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Fraction_classify(lean_object* v_nat_323_){
_start:
{
lean_object* v___x_324_; uint8_t v___x_325_; 
v___x_324_ = lean_unsigned_to_nat(9u);
v___x_325_ = lean_nat_dec_lt(v_nat_323_, v___x_324_);
if (v___x_325_ == 0)
{
uint8_t v___x_326_; 
v___x_326_ = lean_nat_dec_eq(v_nat_323_, v___x_324_);
lean_dec(v_nat_323_);
if (v___x_326_ == 0)
{
lean_object* v___x_327_; 
v___x_327_ = lean_box(0);
return v___x_327_;
}
else
{
lean_object* v___x_328_; 
v___x_328_ = ((lean_object*)(l_Std_Time_Fraction_classify___closed__0));
return v___x_328_;
}
}
else
{
lean_object* v___x_329_; lean_object* v___x_330_; 
v___x_329_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_329_, 0, v_nat_323_);
v___x_330_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_330_, 0, v___x_329_);
return v___x_330_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Year_ctorIdx___impl(lean_object* v_x_331_){
_start:
{
lean_object* v___x_332_; 
v___x_332_ = lean_obj_tag_nat(v_x_331_);
return v___x_332_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Year_ctorIdx___impl___boxed(lean_object* v_x_333_){
_start:
{
lean_object* v_res_334_; 
v_res_334_ = l_Std_Time_Year_ctorIdx___impl(v_x_333_);
lean_dec(v_x_333_);
return v_res_334_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Year_ctorElim___redArg(lean_object* v_t_335_, lean_object* v_k_336_){
_start:
{
if (lean_obj_tag(v_t_335_) == 3)
{
lean_object* v_num_337_; lean_object* v___x_338_; 
v_num_337_ = lean_ctor_get(v_t_335_, 0);
lean_inc(v_num_337_);
lean_dec_ref_known(v_t_335_, 1);
v___x_338_ = lean_apply_1(v_k_336_, v_num_337_);
return v___x_338_;
}
else
{
lean_dec(v_t_335_);
return v_k_336_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Year_ctorElim(lean_object* v_motive_339_, lean_object* v_ctorIdx_340_, lean_object* v_t_341_, lean_object* v_h_342_, lean_object* v_k_343_){
_start:
{
lean_object* v___x_344_; 
v___x_344_ = l_Std_Time_Year_ctorElim___redArg(v_t_341_, v_k_343_);
return v___x_344_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Year_ctorElim___boxed(lean_object* v_motive_345_, lean_object* v_ctorIdx_346_, lean_object* v_t_347_, lean_object* v_h_348_, lean_object* v_k_349_){
_start:
{
lean_object* v_res_350_; 
v_res_350_ = l_Std_Time_Year_ctorElim(v_motive_345_, v_ctorIdx_346_, v_t_347_, v_h_348_, v_k_349_);
lean_dec(v_ctorIdx_346_);
return v_res_350_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Year_any_elim___redArg(lean_object* v_t_351_, lean_object* v_any_352_){
_start:
{
lean_object* v___x_353_; 
v___x_353_ = l_Std_Time_Year_ctorElim___redArg(v_t_351_, v_any_352_);
return v___x_353_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Year_any_elim(lean_object* v_motive_354_, lean_object* v_t_355_, lean_object* v_h_356_, lean_object* v_any_357_){
_start:
{
lean_object* v___x_358_; 
v___x_358_ = l_Std_Time_Year_ctorElim___redArg(v_t_355_, v_any_357_);
return v___x_358_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Year_twoDigit_elim___redArg(lean_object* v_t_359_, lean_object* v_twoDigit_360_){
_start:
{
lean_object* v___x_361_; 
v___x_361_ = l_Std_Time_Year_ctorElim___redArg(v_t_359_, v_twoDigit_360_);
return v___x_361_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Year_twoDigit_elim(lean_object* v_motive_362_, lean_object* v_t_363_, lean_object* v_h_364_, lean_object* v_twoDigit_365_){
_start:
{
lean_object* v___x_366_; 
v___x_366_ = l_Std_Time_Year_ctorElim___redArg(v_t_363_, v_twoDigit_365_);
return v___x_366_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Year_fourDigit_elim___redArg(lean_object* v_t_367_, lean_object* v_fourDigit_368_){
_start:
{
lean_object* v___x_369_; 
v___x_369_ = l_Std_Time_Year_ctorElim___redArg(v_t_367_, v_fourDigit_368_);
return v___x_369_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Year_fourDigit_elim(lean_object* v_motive_370_, lean_object* v_t_371_, lean_object* v_h_372_, lean_object* v_fourDigit_373_){
_start:
{
lean_object* v___x_374_; 
v___x_374_ = l_Std_Time_Year_ctorElim___redArg(v_t_371_, v_fourDigit_373_);
return v___x_374_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Year_extended_elim___redArg(lean_object* v_t_375_, lean_object* v_extended_376_){
_start:
{
lean_object* v___x_377_; 
v___x_377_ = l_Std_Time_Year_ctorElim___redArg(v_t_375_, v_extended_376_);
return v___x_377_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Year_extended_elim(lean_object* v_motive_378_, lean_object* v_t_379_, lean_object* v_h_380_, lean_object* v_extended_381_){
_start:
{
lean_object* v___x_382_; 
v___x_382_ = l_Std_Time_Year_ctorElim___redArg(v_t_379_, v_extended_381_);
return v___x_382_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprYear_repr(lean_object* v_x_398_, lean_object* v_prec_399_){
_start:
{
lean_object* v___y_401_; lean_object* v___y_408_; lean_object* v___y_415_; 
switch(lean_obj_tag(v_x_398_))
{
case 0:
{
lean_object* v___x_421_; uint8_t v___x_422_; 
v___x_421_ = lean_unsigned_to_nat(1024u);
v___x_422_ = lean_nat_dec_le(v___x_421_, v_prec_399_);
if (v___x_422_ == 0)
{
lean_object* v___x_423_; 
v___x_423_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_415_ = v___x_423_;
goto v___jp_414_;
}
else
{
lean_object* v___x_424_; 
v___x_424_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_415_ = v___x_424_;
goto v___jp_414_;
}
}
case 1:
{
lean_object* v___x_425_; uint8_t v___x_426_; 
v___x_425_ = lean_unsigned_to_nat(1024u);
v___x_426_ = lean_nat_dec_le(v___x_425_, v_prec_399_);
if (v___x_426_ == 0)
{
lean_object* v___x_427_; 
v___x_427_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_408_ = v___x_427_;
goto v___jp_407_;
}
else
{
lean_object* v___x_428_; 
v___x_428_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_408_ = v___x_428_;
goto v___jp_407_;
}
}
case 2:
{
lean_object* v___x_429_; uint8_t v___x_430_; 
v___x_429_ = lean_unsigned_to_nat(1024u);
v___x_430_ = lean_nat_dec_le(v___x_429_, v_prec_399_);
if (v___x_430_ == 0)
{
lean_object* v___x_431_; 
v___x_431_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_401_ = v___x_431_;
goto v___jp_400_;
}
else
{
lean_object* v___x_432_; 
v___x_432_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_401_ = v___x_432_;
goto v___jp_400_;
}
}
default: 
{
lean_object* v_num_433_; lean_object* v___x_435_; uint8_t v_isShared_436_; uint8_t v_isSharedCheck_453_; 
v_num_433_ = lean_ctor_get(v_x_398_, 0);
v_isSharedCheck_453_ = !lean_is_exclusive(v_x_398_);
if (v_isSharedCheck_453_ == 0)
{
v___x_435_ = v_x_398_;
v_isShared_436_ = v_isSharedCheck_453_;
goto v_resetjp_434_;
}
else
{
lean_inc(v_num_433_);
lean_dec(v_x_398_);
v___x_435_ = lean_box(0);
v_isShared_436_ = v_isSharedCheck_453_;
goto v_resetjp_434_;
}
v_resetjp_434_:
{
lean_object* v___y_438_; lean_object* v___x_449_; uint8_t v___x_450_; 
v___x_449_ = lean_unsigned_to_nat(1024u);
v___x_450_ = lean_nat_dec_le(v___x_449_, v_prec_399_);
if (v___x_450_ == 0)
{
lean_object* v___x_451_; 
v___x_451_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_438_ = v___x_451_;
goto v___jp_437_;
}
else
{
lean_object* v___x_452_; 
v___x_452_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_438_ = v___x_452_;
goto v___jp_437_;
}
v___jp_437_:
{
lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_442_; 
v___x_439_ = ((lean_object*)(l_Std_Time_instReprYear_repr___closed__8));
v___x_440_ = l_Nat_reprFast(v_num_433_);
lean_dec(v_num_433_);
if (v_isShared_436_ == 0)
{
lean_ctor_set(v___x_435_, 0, v___x_440_);
v___x_442_ = v___x_435_;
goto v_reusejp_441_;
}
else
{
lean_object* v_reuseFailAlloc_448_; 
v_reuseFailAlloc_448_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_448_, 0, v___x_440_);
v___x_442_ = v_reuseFailAlloc_448_;
goto v_reusejp_441_;
}
v_reusejp_441_:
{
lean_object* v___x_443_; lean_object* v___x_444_; uint8_t v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; 
v___x_443_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_443_, 0, v___x_439_);
lean_ctor_set(v___x_443_, 1, v___x_442_);
lean_inc(v___y_438_);
v___x_444_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_444_, 0, v___y_438_);
lean_ctor_set(v___x_444_, 1, v___x_443_);
v___x_445_ = 0;
v___x_446_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_446_, 0, v___x_444_);
lean_ctor_set_uint8(v___x_446_, sizeof(void*)*1, v___x_445_);
v___x_447_ = l_Repr_addAppParen(v___x_446_, v_prec_399_);
return v___x_447_;
}
}
}
}
}
v___jp_400_:
{
lean_object* v___x_402_; lean_object* v___x_403_; uint8_t v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; 
v___x_402_ = ((lean_object*)(l_Std_Time_instReprYear_repr___closed__1));
lean_inc(v___y_401_);
v___x_403_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_403_, 0, v___y_401_);
lean_ctor_set(v___x_403_, 1, v___x_402_);
v___x_404_ = 0;
v___x_405_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_405_, 0, v___x_403_);
lean_ctor_set_uint8(v___x_405_, sizeof(void*)*1, v___x_404_);
v___x_406_ = l_Repr_addAppParen(v___x_405_, v_prec_399_);
return v___x_406_;
}
v___jp_407_:
{
lean_object* v___x_409_; lean_object* v___x_410_; uint8_t v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; 
v___x_409_ = ((lean_object*)(l_Std_Time_instReprYear_repr___closed__3));
lean_inc(v___y_408_);
v___x_410_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_410_, 0, v___y_408_);
lean_ctor_set(v___x_410_, 1, v___x_409_);
v___x_411_ = 0;
v___x_412_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_412_, 0, v___x_410_);
lean_ctor_set_uint8(v___x_412_, sizeof(void*)*1, v___x_411_);
v___x_413_ = l_Repr_addAppParen(v___x_412_, v_prec_399_);
return v___x_413_;
}
v___jp_414_:
{
lean_object* v___x_416_; lean_object* v___x_417_; uint8_t v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; 
v___x_416_ = ((lean_object*)(l_Std_Time_instReprYear_repr___closed__5));
lean_inc(v___y_415_);
v___x_417_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_417_, 0, v___y_415_);
lean_ctor_set(v___x_417_, 1, v___x_416_);
v___x_418_ = 0;
v___x_419_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_419_, 0, v___x_417_);
lean_ctor_set_uint8(v___x_419_, sizeof(void*)*1, v___x_418_);
v___x_420_ = l_Repr_addAppParen(v___x_419_, v_prec_399_);
return v___x_420_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprYear_repr___boxed(lean_object* v_x_454_, lean_object* v_prec_455_){
_start:
{
lean_object* v_res_456_; 
v_res_456_ = l_Std_Time_instReprYear_repr(v_x_454_, v_prec_455_);
lean_dec(v_prec_455_);
return v_res_456_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedYear_default(void){
_start:
{
lean_object* v___x_459_; 
v___x_459_ = lean_box(0);
return v___x_459_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedYear(void){
_start:
{
lean_object* v___x_460_; 
v___x_460_ = lean_box(0);
return v___x_460_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Year_classify(lean_object* v_num_467_){
_start:
{
lean_object* v___x_471_; uint8_t v___x_472_; 
v___x_471_ = lean_unsigned_to_nat(1u);
v___x_472_ = lean_nat_dec_eq(v_num_467_, v___x_471_);
if (v___x_472_ == 0)
{
lean_object* v___x_473_; uint8_t v___x_474_; 
v___x_473_ = lean_unsigned_to_nat(2u);
v___x_474_ = lean_nat_dec_eq(v_num_467_, v___x_473_);
if (v___x_474_ == 0)
{
lean_object* v___x_475_; uint8_t v___x_476_; 
v___x_475_ = lean_unsigned_to_nat(4u);
v___x_476_ = lean_nat_dec_eq(v_num_467_, v___x_475_);
if (v___x_476_ == 0)
{
uint8_t v___x_477_; 
v___x_477_ = lean_nat_dec_lt(v___x_475_, v_num_467_);
if (v___x_477_ == 0)
{
lean_object* v___x_478_; uint8_t v___x_479_; 
v___x_478_ = lean_unsigned_to_nat(3u);
v___x_479_ = lean_nat_dec_eq(v_num_467_, v___x_478_);
if (v___x_479_ == 0)
{
lean_object* v___x_480_; 
lean_dec(v_num_467_);
v___x_480_ = lean_box(0);
return v___x_480_;
}
else
{
goto v___jp_468_;
}
}
else
{
goto v___jp_468_;
}
}
else
{
lean_object* v___x_481_; 
lean_dec(v_num_467_);
v___x_481_ = ((lean_object*)(l_Std_Time_Year_classify___closed__0));
return v___x_481_;
}
}
else
{
lean_object* v___x_482_; 
lean_dec(v_num_467_);
v___x_482_ = ((lean_object*)(l_Std_Time_Year_classify___closed__1));
return v___x_482_;
}
}
else
{
lean_object* v___x_483_; 
lean_dec(v_num_467_);
v___x_483_ = ((lean_object*)(l_Std_Time_Year_classify___closed__2));
return v___x_483_;
}
v___jp_468_:
{
lean_object* v___x_469_; lean_object* v___x_470_; 
v___x_469_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_469_, 0, v_num_467_);
v___x_470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_470_, 0, v___x_469_);
return v___x_470_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_ctorIdx___impl(uint8_t v_x_484_){
_start:
{
lean_object* v___x_485_; lean_object* v___x_486_; 
v___x_485_ = lean_box(v_x_484_);
v___x_486_ = lean_obj_tag_nat(v___x_485_);
lean_dec(v___x_485_);
return v___x_486_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_ctorIdx___impl___boxed(lean_object* v_x_487_){
_start:
{
uint8_t v_x_4__boxed_488_; lean_object* v_res_489_; 
v_x_4__boxed_488_ = lean_unbox(v_x_487_);
v_res_489_ = l_Std_Time_ZoneId_ctorIdx___impl(v_x_4__boxed_488_);
return v_res_489_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_ctorElim___redArg(lean_object* v_k_490_){
_start:
{
lean_inc(v_k_490_);
return v_k_490_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_ctorElim___redArg___boxed(lean_object* v_k_491_){
_start:
{
lean_object* v_res_492_; 
v_res_492_ = l_Std_Time_ZoneId_ctorElim___redArg(v_k_491_);
lean_dec(v_k_491_);
return v_res_492_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_ctorElim(lean_object* v_motive_493_, lean_object* v_ctorIdx_494_, uint8_t v_t_495_, lean_object* v_h_496_, lean_object* v_k_497_){
_start:
{
lean_inc(v_k_497_);
return v_k_497_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_ctorElim___boxed(lean_object* v_motive_498_, lean_object* v_ctorIdx_499_, lean_object* v_t_500_, lean_object* v_h_501_, lean_object* v_k_502_){
_start:
{
uint8_t v_t_boxed_503_; lean_object* v_res_504_; 
v_t_boxed_503_ = lean_unbox(v_t_500_);
v_res_504_ = l_Std_Time_ZoneId_ctorElim(v_motive_498_, v_ctorIdx_499_, v_t_boxed_503_, v_h_501_, v_k_502_);
lean_dec(v_k_502_);
lean_dec(v_ctorIdx_499_);
return v_res_504_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_unknown_elim___redArg(lean_object* v_unknown_505_){
_start:
{
lean_inc(v_unknown_505_);
return v_unknown_505_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_unknown_elim___redArg___boxed(lean_object* v_unknown_506_){
_start:
{
lean_object* v_res_507_; 
v_res_507_ = l_Std_Time_ZoneId_unknown_elim___redArg(v_unknown_506_);
lean_dec(v_unknown_506_);
return v_res_507_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_unknown_elim(lean_object* v_motive_508_, uint8_t v_t_509_, lean_object* v_h_510_, lean_object* v_unknown_511_){
_start:
{
lean_inc(v_unknown_511_);
return v_unknown_511_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_unknown_elim___boxed(lean_object* v_motive_512_, lean_object* v_t_513_, lean_object* v_h_514_, lean_object* v_unknown_515_){
_start:
{
uint8_t v_t_boxed_516_; lean_object* v_res_517_; 
v_t_boxed_516_ = lean_unbox(v_t_513_);
v_res_517_ = l_Std_Time_ZoneId_unknown_elim(v_motive_512_, v_t_boxed_516_, v_h_514_, v_unknown_515_);
lean_dec(v_unknown_515_);
return v_res_517_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_short_elim___redArg(lean_object* v_short_518_){
_start:
{
lean_inc(v_short_518_);
return v_short_518_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_short_elim___redArg___boxed(lean_object* v_short_519_){
_start:
{
lean_object* v_res_520_; 
v_res_520_ = l_Std_Time_ZoneId_short_elim___redArg(v_short_519_);
lean_dec(v_short_519_);
return v_res_520_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_short_elim(lean_object* v_motive_521_, uint8_t v_t_522_, lean_object* v_h_523_, lean_object* v_short_524_){
_start:
{
lean_inc(v_short_524_);
return v_short_524_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_short_elim___boxed(lean_object* v_motive_525_, lean_object* v_t_526_, lean_object* v_h_527_, lean_object* v_short_528_){
_start:
{
uint8_t v_t_boxed_529_; lean_object* v_res_530_; 
v_t_boxed_529_ = lean_unbox(v_t_526_);
v_res_530_ = l_Std_Time_ZoneId_short_elim(v_motive_525_, v_t_boxed_529_, v_h_527_, v_short_528_);
lean_dec(v_short_528_);
return v_res_530_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_full_elim___redArg(lean_object* v_full_531_){
_start:
{
lean_inc(v_full_531_);
return v_full_531_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_full_elim___redArg___boxed(lean_object* v_full_532_){
_start:
{
lean_object* v_res_533_; 
v_res_533_ = l_Std_Time_ZoneId_full_elim___redArg(v_full_532_);
lean_dec(v_full_532_);
return v_res_533_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_full_elim(lean_object* v_motive_534_, uint8_t v_t_535_, lean_object* v_h_536_, lean_object* v_full_537_){
_start:
{
lean_inc(v_full_537_);
return v_full_537_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_full_elim___boxed(lean_object* v_motive_538_, lean_object* v_t_539_, lean_object* v_h_540_, lean_object* v_full_541_){
_start:
{
uint8_t v_t_boxed_542_; lean_object* v_res_543_; 
v_t_boxed_542_ = lean_unbox(v_t_539_);
v_res_543_ = l_Std_Time_ZoneId_full_elim(v_motive_538_, v_t_boxed_542_, v_h_540_, v_full_541_);
lean_dec(v_full_541_);
return v_res_543_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprZoneId_repr(uint8_t v_x_553_, lean_object* v_prec_554_){
_start:
{
lean_object* v___y_556_; lean_object* v___y_563_; lean_object* v___y_570_; 
switch(v_x_553_)
{
case 0:
{
lean_object* v___x_576_; uint8_t v___x_577_; 
v___x_576_ = lean_unsigned_to_nat(1024u);
v___x_577_ = lean_nat_dec_le(v___x_576_, v_prec_554_);
if (v___x_577_ == 0)
{
lean_object* v___x_578_; 
v___x_578_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_556_ = v___x_578_;
goto v___jp_555_;
}
else
{
lean_object* v___x_579_; 
v___x_579_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_556_ = v___x_579_;
goto v___jp_555_;
}
}
case 1:
{
lean_object* v___x_580_; uint8_t v___x_581_; 
v___x_580_ = lean_unsigned_to_nat(1024u);
v___x_581_ = lean_nat_dec_le(v___x_580_, v_prec_554_);
if (v___x_581_ == 0)
{
lean_object* v___x_582_; 
v___x_582_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_563_ = v___x_582_;
goto v___jp_562_;
}
else
{
lean_object* v___x_583_; 
v___x_583_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_563_ = v___x_583_;
goto v___jp_562_;
}
}
default: 
{
lean_object* v___x_584_; uint8_t v___x_585_; 
v___x_584_ = lean_unsigned_to_nat(1024u);
v___x_585_ = lean_nat_dec_le(v___x_584_, v_prec_554_);
if (v___x_585_ == 0)
{
lean_object* v___x_586_; 
v___x_586_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_570_ = v___x_586_;
goto v___jp_569_;
}
else
{
lean_object* v___x_587_; 
v___x_587_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_570_ = v___x_587_;
goto v___jp_569_;
}
}
}
v___jp_555_:
{
lean_object* v___x_557_; lean_object* v___x_558_; uint8_t v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; 
v___x_557_ = ((lean_object*)(l_Std_Time_instReprZoneId_repr___closed__1));
lean_inc(v___y_556_);
v___x_558_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_558_, 0, v___y_556_);
lean_ctor_set(v___x_558_, 1, v___x_557_);
v___x_559_ = 0;
v___x_560_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_560_, 0, v___x_558_);
lean_ctor_set_uint8(v___x_560_, sizeof(void*)*1, v___x_559_);
v___x_561_ = l_Repr_addAppParen(v___x_560_, v_prec_554_);
return v___x_561_;
}
v___jp_562_:
{
lean_object* v___x_564_; lean_object* v___x_565_; uint8_t v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; 
v___x_564_ = ((lean_object*)(l_Std_Time_instReprZoneId_repr___closed__3));
lean_inc(v___y_563_);
v___x_565_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_565_, 0, v___y_563_);
lean_ctor_set(v___x_565_, 1, v___x_564_);
v___x_566_ = 0;
v___x_567_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_567_, 0, v___x_565_);
lean_ctor_set_uint8(v___x_567_, sizeof(void*)*1, v___x_566_);
v___x_568_ = l_Repr_addAppParen(v___x_567_, v_prec_554_);
return v___x_568_;
}
v___jp_569_:
{
lean_object* v___x_571_; lean_object* v___x_572_; uint8_t v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; 
v___x_571_ = ((lean_object*)(l_Std_Time_instReprZoneId_repr___closed__5));
lean_inc(v___y_570_);
v___x_572_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_572_, 0, v___y_570_);
lean_ctor_set(v___x_572_, 1, v___x_571_);
v___x_573_ = 0;
v___x_574_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_574_, 0, v___x_572_);
lean_ctor_set_uint8(v___x_574_, sizeof(void*)*1, v___x_573_);
v___x_575_ = l_Repr_addAppParen(v___x_574_, v_prec_554_);
return v___x_575_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprZoneId_repr___boxed(lean_object* v_x_588_, lean_object* v_prec_589_){
_start:
{
uint8_t v_x_167__boxed_590_; lean_object* v_res_591_; 
v_x_167__boxed_590_ = lean_unbox(v_x_588_);
v_res_591_ = l_Std_Time_instReprZoneId_repr(v_x_167__boxed_590_, v_prec_589_);
lean_dec(v_prec_589_);
return v_res_591_;
}
}
static uint8_t _init_l_Std_Time_instInhabitedZoneId_default(void){
_start:
{
uint8_t v___x_594_; 
v___x_594_ = 0;
return v___x_594_;
}
}
static uint8_t _init_l_Std_Time_instInhabitedZoneId(void){
_start:
{
uint8_t v___x_595_; 
v___x_595_ = 0;
return v___x_595_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_classify(lean_object* v_num_605_){
_start:
{
lean_object* v___x_606_; uint8_t v___x_607_; 
v___x_606_ = lean_unsigned_to_nat(1u);
v___x_607_ = lean_nat_dec_eq(v_num_605_, v___x_606_);
if (v___x_607_ == 0)
{
lean_object* v___x_608_; uint8_t v___x_609_; 
v___x_608_ = lean_unsigned_to_nat(2u);
v___x_609_ = lean_nat_dec_eq(v_num_605_, v___x_608_);
if (v___x_609_ == 0)
{
lean_object* v___x_610_; uint8_t v___x_611_; 
v___x_610_ = lean_unsigned_to_nat(4u);
v___x_611_ = lean_nat_dec_eq(v_num_605_, v___x_610_);
if (v___x_611_ == 0)
{
lean_object* v___x_612_; 
v___x_612_ = lean_box(0);
return v___x_612_;
}
else
{
lean_object* v___x_613_; 
v___x_613_ = ((lean_object*)(l_Std_Time_ZoneId_classify___closed__0));
return v___x_613_;
}
}
else
{
lean_object* v___x_614_; 
v___x_614_ = ((lean_object*)(l_Std_Time_ZoneId_classify___closed__1));
return v___x_614_;
}
}
else
{
lean_object* v___x_615_; 
v___x_615_ = ((lean_object*)(l_Std_Time_ZoneId_classify___closed__2));
return v___x_615_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneId_classify___boxed(lean_object* v_num_616_){
_start:
{
lean_object* v_res_617_; 
v_res_617_ = l_Std_Time_ZoneId_classify(v_num_616_);
lean_dec(v_num_616_);
return v_res_617_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_ctorIdx___impl(uint8_t v_x_618_){
_start:
{
lean_object* v___x_619_; lean_object* v___x_620_; 
v___x_619_ = lean_box(v_x_618_);
v___x_620_ = lean_obj_tag_nat(v___x_619_);
lean_dec(v___x_619_);
return v___x_620_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_ctorIdx___impl___boxed(lean_object* v_x_621_){
_start:
{
uint8_t v_x_4__boxed_622_; lean_object* v_res_623_; 
v_x_4__boxed_622_ = lean_unbox(v_x_621_);
v_res_623_ = l_Std_Time_ZoneName_ctorIdx___impl(v_x_4__boxed_622_);
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_ctorElim___redArg(lean_object* v_k_624_){
_start:
{
lean_inc(v_k_624_);
return v_k_624_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_ctorElim___redArg___boxed(lean_object* v_k_625_){
_start:
{
lean_object* v_res_626_; 
v_res_626_ = l_Std_Time_ZoneName_ctorElim___redArg(v_k_625_);
lean_dec(v_k_625_);
return v_res_626_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_ctorElim(lean_object* v_motive_627_, lean_object* v_ctorIdx_628_, uint8_t v_t_629_, lean_object* v_h_630_, lean_object* v_k_631_){
_start:
{
lean_inc(v_k_631_);
return v_k_631_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_ctorElim___boxed(lean_object* v_motive_632_, lean_object* v_ctorIdx_633_, lean_object* v_t_634_, lean_object* v_h_635_, lean_object* v_k_636_){
_start:
{
uint8_t v_t_boxed_637_; lean_object* v_res_638_; 
v_t_boxed_637_ = lean_unbox(v_t_634_);
v_res_638_ = l_Std_Time_ZoneName_ctorElim(v_motive_632_, v_ctorIdx_633_, v_t_boxed_637_, v_h_635_, v_k_636_);
lean_dec(v_k_636_);
lean_dec(v_ctorIdx_633_);
return v_res_638_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_short_elim___redArg(lean_object* v_short_639_){
_start:
{
lean_inc(v_short_639_);
return v_short_639_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_short_elim___redArg___boxed(lean_object* v_short_640_){
_start:
{
lean_object* v_res_641_; 
v_res_641_ = l_Std_Time_ZoneName_short_elim___redArg(v_short_640_);
lean_dec(v_short_640_);
return v_res_641_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_short_elim(lean_object* v_motive_642_, uint8_t v_t_643_, lean_object* v_h_644_, lean_object* v_short_645_){
_start:
{
lean_inc(v_short_645_);
return v_short_645_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_short_elim___boxed(lean_object* v_motive_646_, lean_object* v_t_647_, lean_object* v_h_648_, lean_object* v_short_649_){
_start:
{
uint8_t v_t_boxed_650_; lean_object* v_res_651_; 
v_t_boxed_650_ = lean_unbox(v_t_647_);
v_res_651_ = l_Std_Time_ZoneName_short_elim(v_motive_646_, v_t_boxed_650_, v_h_648_, v_short_649_);
lean_dec(v_short_649_);
return v_res_651_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_full_elim___redArg(lean_object* v_full_652_){
_start:
{
lean_inc(v_full_652_);
return v_full_652_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_full_elim___redArg___boxed(lean_object* v_full_653_){
_start:
{
lean_object* v_res_654_; 
v_res_654_ = l_Std_Time_ZoneName_full_elim___redArg(v_full_653_);
lean_dec(v_full_653_);
return v_res_654_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_full_elim(lean_object* v_motive_655_, uint8_t v_t_656_, lean_object* v_h_657_, lean_object* v_full_658_){
_start:
{
lean_inc(v_full_658_);
return v_full_658_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_full_elim___boxed(lean_object* v_motive_659_, lean_object* v_t_660_, lean_object* v_h_661_, lean_object* v_full_662_){
_start:
{
uint8_t v_t_boxed_663_; lean_object* v_res_664_; 
v_t_boxed_663_ = lean_unbox(v_t_660_);
v_res_664_ = l_Std_Time_ZoneName_full_elim(v_motive_659_, v_t_boxed_663_, v_h_661_, v_full_662_);
lean_dec(v_full_662_);
return v_res_664_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprZoneName_repr(uint8_t v_x_671_, lean_object* v_prec_672_){
_start:
{
lean_object* v___y_674_; lean_object* v___y_681_; 
if (v_x_671_ == 0)
{
lean_object* v___x_687_; uint8_t v___x_688_; 
v___x_687_ = lean_unsigned_to_nat(1024u);
v___x_688_ = lean_nat_dec_le(v___x_687_, v_prec_672_);
if (v___x_688_ == 0)
{
lean_object* v___x_689_; 
v___x_689_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_674_ = v___x_689_;
goto v___jp_673_;
}
else
{
lean_object* v___x_690_; 
v___x_690_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_674_ = v___x_690_;
goto v___jp_673_;
}
}
else
{
lean_object* v___x_691_; uint8_t v___x_692_; 
v___x_691_ = lean_unsigned_to_nat(1024u);
v___x_692_ = lean_nat_dec_le(v___x_691_, v_prec_672_);
if (v___x_692_ == 0)
{
lean_object* v___x_693_; 
v___x_693_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_681_ = v___x_693_;
goto v___jp_680_;
}
else
{
lean_object* v___x_694_; 
v___x_694_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_681_ = v___x_694_;
goto v___jp_680_;
}
}
v___jp_673_:
{
lean_object* v___x_675_; lean_object* v___x_676_; uint8_t v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; 
v___x_675_ = ((lean_object*)(l_Std_Time_instReprZoneName_repr___closed__1));
lean_inc(v___y_674_);
v___x_676_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_676_, 0, v___y_674_);
lean_ctor_set(v___x_676_, 1, v___x_675_);
v___x_677_ = 0;
v___x_678_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_678_, 0, v___x_676_);
lean_ctor_set_uint8(v___x_678_, sizeof(void*)*1, v___x_677_);
v___x_679_ = l_Repr_addAppParen(v___x_678_, v_prec_672_);
return v___x_679_;
}
v___jp_680_:
{
lean_object* v___x_682_; lean_object* v___x_683_; uint8_t v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; 
v___x_682_ = ((lean_object*)(l_Std_Time_instReprZoneName_repr___closed__3));
lean_inc(v___y_681_);
v___x_683_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_683_, 0, v___y_681_);
lean_ctor_set(v___x_683_, 1, v___x_682_);
v___x_684_ = 0;
v___x_685_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_685_, 0, v___x_683_);
lean_ctor_set_uint8(v___x_685_, sizeof(void*)*1, v___x_684_);
v___x_686_ = l_Repr_addAppParen(v___x_685_, v_prec_672_);
return v___x_686_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprZoneName_repr___boxed(lean_object* v_x_695_, lean_object* v_prec_696_){
_start:
{
uint8_t v_x_113__boxed_697_; lean_object* v_res_698_; 
v_x_113__boxed_697_ = lean_unbox(v_x_695_);
v_res_698_ = l_Std_Time_instReprZoneName_repr(v_x_113__boxed_697_, v_prec_696_);
lean_dec(v_prec_696_);
return v_res_698_;
}
}
static uint8_t _init_l_Std_Time_instInhabitedZoneName_default(void){
_start:
{
uint8_t v___x_701_; 
v___x_701_ = 0;
return v___x_701_;
}
}
static uint8_t _init_l_Std_Time_instInhabitedZoneName(void){
_start:
{
uint8_t v___x_702_; 
v___x_702_ = 0;
return v___x_702_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_classify(uint32_t v_letter_709_, lean_object* v_num_710_){
_start:
{
uint32_t v___x_711_; uint8_t v___x_712_; 
v___x_711_ = 122;
v___x_712_ = lean_uint32_dec_eq(v_letter_709_, v___x_711_);
if (v___x_712_ == 0)
{
uint32_t v___x_713_; uint8_t v___x_714_; 
v___x_713_ = 118;
v___x_714_ = lean_uint32_dec_eq(v_letter_709_, v___x_713_);
if (v___x_714_ == 0)
{
lean_object* v___x_715_; 
v___x_715_ = lean_box(0);
return v___x_715_;
}
else
{
lean_object* v___x_716_; uint8_t v___x_717_; 
v___x_716_ = lean_unsigned_to_nat(1u);
v___x_717_ = lean_nat_dec_eq(v_num_710_, v___x_716_);
if (v___x_717_ == 0)
{
lean_object* v___x_718_; uint8_t v___x_719_; 
v___x_718_ = lean_unsigned_to_nat(4u);
v___x_719_ = lean_nat_dec_eq(v_num_710_, v___x_718_);
if (v___x_719_ == 0)
{
lean_object* v___x_720_; 
v___x_720_ = lean_box(0);
return v___x_720_;
}
else
{
lean_object* v___x_721_; 
v___x_721_ = ((lean_object*)(l_Std_Time_ZoneName_classify___closed__0));
return v___x_721_;
}
}
else
{
lean_object* v___x_722_; 
v___x_722_ = ((lean_object*)(l_Std_Time_ZoneName_classify___closed__1));
return v___x_722_;
}
}
}
else
{
lean_object* v___x_723_; uint8_t v___x_724_; 
v___x_723_ = lean_unsigned_to_nat(4u);
v___x_724_ = lean_nat_dec_lt(v_num_710_, v___x_723_);
if (v___x_724_ == 0)
{
uint8_t v___x_725_; 
v___x_725_ = lean_nat_dec_eq(v_num_710_, v___x_723_);
if (v___x_725_ == 0)
{
lean_object* v___x_726_; 
v___x_726_ = lean_box(0);
return v___x_726_;
}
else
{
lean_object* v___x_727_; 
v___x_727_ = ((lean_object*)(l_Std_Time_ZoneName_classify___closed__0));
return v___x_727_;
}
}
else
{
lean_object* v___x_728_; 
v___x_728_ = ((lean_object*)(l_Std_Time_ZoneName_classify___closed__1));
return v___x_728_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_ZoneName_classify___boxed(lean_object* v_letter_729_, lean_object* v_num_730_){
_start:
{
uint32_t v_letter_boxed_731_; lean_object* v_res_732_; 
v_letter_boxed_731_ = lean_unbox_uint32(v_letter_729_);
lean_dec(v_letter_729_);
v_res_732_ = l_Std_Time_ZoneName_classify(v_letter_boxed_731_, v_num_730_);
lean_dec(v_num_730_);
return v_res_732_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_ctorIdx___impl(uint8_t v_x_733_){
_start:
{
lean_object* v___x_734_; lean_object* v___x_735_; 
v___x_734_ = lean_box(v_x_733_);
v___x_735_ = lean_obj_tag_nat(v___x_734_);
lean_dec(v___x_734_);
return v___x_735_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_ctorIdx___impl___boxed(lean_object* v_x_736_){
_start:
{
uint8_t v_x_4__boxed_737_; lean_object* v_res_738_; 
v_x_4__boxed_737_ = lean_unbox(v_x_736_);
v_res_738_ = l_Std_Time_OffsetX_ctorIdx___impl(v_x_4__boxed_737_);
return v_res_738_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_ctorElim___redArg(lean_object* v_k_739_){
_start:
{
lean_inc(v_k_739_);
return v_k_739_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_ctorElim___redArg___boxed(lean_object* v_k_740_){
_start:
{
lean_object* v_res_741_; 
v_res_741_ = l_Std_Time_OffsetX_ctorElim___redArg(v_k_740_);
lean_dec(v_k_740_);
return v_res_741_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_ctorElim(lean_object* v_motive_742_, lean_object* v_ctorIdx_743_, uint8_t v_t_744_, lean_object* v_h_745_, lean_object* v_k_746_){
_start:
{
lean_inc(v_k_746_);
return v_k_746_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_ctorElim___boxed(lean_object* v_motive_747_, lean_object* v_ctorIdx_748_, lean_object* v_t_749_, lean_object* v_h_750_, lean_object* v_k_751_){
_start:
{
uint8_t v_t_boxed_752_; lean_object* v_res_753_; 
v_t_boxed_752_ = lean_unbox(v_t_749_);
v_res_753_ = l_Std_Time_OffsetX_ctorElim(v_motive_747_, v_ctorIdx_748_, v_t_boxed_752_, v_h_750_, v_k_751_);
lean_dec(v_k_751_);
lean_dec(v_ctorIdx_748_);
return v_res_753_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hour_elim___redArg(lean_object* v_hour_754_){
_start:
{
lean_inc(v_hour_754_);
return v_hour_754_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hour_elim___redArg___boxed(lean_object* v_hour_755_){
_start:
{
lean_object* v_res_756_; 
v_res_756_ = l_Std_Time_OffsetX_hour_elim___redArg(v_hour_755_);
lean_dec(v_hour_755_);
return v_res_756_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hour_elim(lean_object* v_motive_757_, uint8_t v_t_758_, lean_object* v_h_759_, lean_object* v_hour_760_){
_start:
{
lean_inc(v_hour_760_);
return v_hour_760_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hour_elim___boxed(lean_object* v_motive_761_, lean_object* v_t_762_, lean_object* v_h_763_, lean_object* v_hour_764_){
_start:
{
uint8_t v_t_boxed_765_; lean_object* v_res_766_; 
v_t_boxed_765_ = lean_unbox(v_t_762_);
v_res_766_ = l_Std_Time_OffsetX_hour_elim(v_motive_761_, v_t_boxed_765_, v_h_763_, v_hour_764_);
lean_dec(v_hour_764_);
return v_res_766_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinute_elim___redArg(lean_object* v_hourMinute_767_){
_start:
{
lean_inc(v_hourMinute_767_);
return v_hourMinute_767_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinute_elim___redArg___boxed(lean_object* v_hourMinute_768_){
_start:
{
lean_object* v_res_769_; 
v_res_769_ = l_Std_Time_OffsetX_hourMinute_elim___redArg(v_hourMinute_768_);
lean_dec(v_hourMinute_768_);
return v_res_769_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinute_elim(lean_object* v_motive_770_, uint8_t v_t_771_, lean_object* v_h_772_, lean_object* v_hourMinute_773_){
_start:
{
lean_inc(v_hourMinute_773_);
return v_hourMinute_773_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinute_elim___boxed(lean_object* v_motive_774_, lean_object* v_t_775_, lean_object* v_h_776_, lean_object* v_hourMinute_777_){
_start:
{
uint8_t v_t_boxed_778_; lean_object* v_res_779_; 
v_t_boxed_778_ = lean_unbox(v_t_775_);
v_res_779_ = l_Std_Time_OffsetX_hourMinute_elim(v_motive_774_, v_t_boxed_778_, v_h_776_, v_hourMinute_777_);
lean_dec(v_hourMinute_777_);
return v_res_779_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinuteColon_elim___redArg(lean_object* v_hourMinuteColon_780_){
_start:
{
lean_inc(v_hourMinuteColon_780_);
return v_hourMinuteColon_780_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinuteColon_elim___redArg___boxed(lean_object* v_hourMinuteColon_781_){
_start:
{
lean_object* v_res_782_; 
v_res_782_ = l_Std_Time_OffsetX_hourMinuteColon_elim___redArg(v_hourMinuteColon_781_);
lean_dec(v_hourMinuteColon_781_);
return v_res_782_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinuteColon_elim(lean_object* v_motive_783_, uint8_t v_t_784_, lean_object* v_h_785_, lean_object* v_hourMinuteColon_786_){
_start:
{
lean_inc(v_hourMinuteColon_786_);
return v_hourMinuteColon_786_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinuteColon_elim___boxed(lean_object* v_motive_787_, lean_object* v_t_788_, lean_object* v_h_789_, lean_object* v_hourMinuteColon_790_){
_start:
{
uint8_t v_t_boxed_791_; lean_object* v_res_792_; 
v_t_boxed_791_ = lean_unbox(v_t_788_);
v_res_792_ = l_Std_Time_OffsetX_hourMinuteColon_elim(v_motive_787_, v_t_boxed_791_, v_h_789_, v_hourMinuteColon_790_);
lean_dec(v_hourMinuteColon_790_);
return v_res_792_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinuteSecond_elim___redArg(lean_object* v_hourMinuteSecond_793_){
_start:
{
lean_inc(v_hourMinuteSecond_793_);
return v_hourMinuteSecond_793_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinuteSecond_elim___redArg___boxed(lean_object* v_hourMinuteSecond_794_){
_start:
{
lean_object* v_res_795_; 
v_res_795_ = l_Std_Time_OffsetX_hourMinuteSecond_elim___redArg(v_hourMinuteSecond_794_);
lean_dec(v_hourMinuteSecond_794_);
return v_res_795_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinuteSecond_elim(lean_object* v_motive_796_, uint8_t v_t_797_, lean_object* v_h_798_, lean_object* v_hourMinuteSecond_799_){
_start:
{
lean_inc(v_hourMinuteSecond_799_);
return v_hourMinuteSecond_799_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinuteSecond_elim___boxed(lean_object* v_motive_800_, lean_object* v_t_801_, lean_object* v_h_802_, lean_object* v_hourMinuteSecond_803_){
_start:
{
uint8_t v_t_boxed_804_; lean_object* v_res_805_; 
v_t_boxed_804_ = lean_unbox(v_t_801_);
v_res_805_ = l_Std_Time_OffsetX_hourMinuteSecond_elim(v_motive_800_, v_t_boxed_804_, v_h_802_, v_hourMinuteSecond_803_);
lean_dec(v_hourMinuteSecond_803_);
return v_res_805_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinuteSecondColon_elim___redArg(lean_object* v_hourMinuteSecondColon_806_){
_start:
{
lean_inc(v_hourMinuteSecondColon_806_);
return v_hourMinuteSecondColon_806_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinuteSecondColon_elim___redArg___boxed(lean_object* v_hourMinuteSecondColon_807_){
_start:
{
lean_object* v_res_808_; 
v_res_808_ = l_Std_Time_OffsetX_hourMinuteSecondColon_elim___redArg(v_hourMinuteSecondColon_807_);
lean_dec(v_hourMinuteSecondColon_807_);
return v_res_808_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinuteSecondColon_elim(lean_object* v_motive_809_, uint8_t v_t_810_, lean_object* v_h_811_, lean_object* v_hourMinuteSecondColon_812_){
_start:
{
lean_inc(v_hourMinuteSecondColon_812_);
return v_hourMinuteSecondColon_812_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_hourMinuteSecondColon_elim___boxed(lean_object* v_motive_813_, lean_object* v_t_814_, lean_object* v_h_815_, lean_object* v_hourMinuteSecondColon_816_){
_start:
{
uint8_t v_t_boxed_817_; lean_object* v_res_818_; 
v_t_boxed_817_ = lean_unbox(v_t_814_);
v_res_818_ = l_Std_Time_OffsetX_hourMinuteSecondColon_elim(v_motive_813_, v_t_boxed_817_, v_h_815_, v_hourMinuteSecondColon_816_);
lean_dec(v_hourMinuteSecondColon_816_);
return v_res_818_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprOffsetX_repr(uint8_t v_x_834_, lean_object* v_prec_835_){
_start:
{
lean_object* v___y_837_; lean_object* v___y_844_; lean_object* v___y_851_; lean_object* v___y_858_; lean_object* v___y_865_; 
switch(v_x_834_)
{
case 0:
{
lean_object* v___x_871_; uint8_t v___x_872_; 
v___x_871_ = lean_unsigned_to_nat(1024u);
v___x_872_ = lean_nat_dec_le(v___x_871_, v_prec_835_);
if (v___x_872_ == 0)
{
lean_object* v___x_873_; 
v___x_873_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_837_ = v___x_873_;
goto v___jp_836_;
}
else
{
lean_object* v___x_874_; 
v___x_874_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_837_ = v___x_874_;
goto v___jp_836_;
}
}
case 1:
{
lean_object* v___x_875_; uint8_t v___x_876_; 
v___x_875_ = lean_unsigned_to_nat(1024u);
v___x_876_ = lean_nat_dec_le(v___x_875_, v_prec_835_);
if (v___x_876_ == 0)
{
lean_object* v___x_877_; 
v___x_877_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_844_ = v___x_877_;
goto v___jp_843_;
}
else
{
lean_object* v___x_878_; 
v___x_878_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_844_ = v___x_878_;
goto v___jp_843_;
}
}
case 2:
{
lean_object* v___x_879_; uint8_t v___x_880_; 
v___x_879_ = lean_unsigned_to_nat(1024u);
v___x_880_ = lean_nat_dec_le(v___x_879_, v_prec_835_);
if (v___x_880_ == 0)
{
lean_object* v___x_881_; 
v___x_881_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_851_ = v___x_881_;
goto v___jp_850_;
}
else
{
lean_object* v___x_882_; 
v___x_882_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_851_ = v___x_882_;
goto v___jp_850_;
}
}
case 3:
{
lean_object* v___x_883_; uint8_t v___x_884_; 
v___x_883_ = lean_unsigned_to_nat(1024u);
v___x_884_ = lean_nat_dec_le(v___x_883_, v_prec_835_);
if (v___x_884_ == 0)
{
lean_object* v___x_885_; 
v___x_885_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_858_ = v___x_885_;
goto v___jp_857_;
}
else
{
lean_object* v___x_886_; 
v___x_886_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_858_ = v___x_886_;
goto v___jp_857_;
}
}
default: 
{
lean_object* v___x_887_; uint8_t v___x_888_; 
v___x_887_ = lean_unsigned_to_nat(1024u);
v___x_888_ = lean_nat_dec_le(v___x_887_, v_prec_835_);
if (v___x_888_ == 0)
{
lean_object* v___x_889_; 
v___x_889_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_865_ = v___x_889_;
goto v___jp_864_;
}
else
{
lean_object* v___x_890_; 
v___x_890_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_865_ = v___x_890_;
goto v___jp_864_;
}
}
}
v___jp_836_:
{
lean_object* v___x_838_; lean_object* v___x_839_; uint8_t v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; 
v___x_838_ = ((lean_object*)(l_Std_Time_instReprOffsetX_repr___closed__1));
lean_inc(v___y_837_);
v___x_839_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_839_, 0, v___y_837_);
lean_ctor_set(v___x_839_, 1, v___x_838_);
v___x_840_ = 0;
v___x_841_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_841_, 0, v___x_839_);
lean_ctor_set_uint8(v___x_841_, sizeof(void*)*1, v___x_840_);
v___x_842_ = l_Repr_addAppParen(v___x_841_, v_prec_835_);
return v___x_842_;
}
v___jp_843_:
{
lean_object* v___x_845_; lean_object* v___x_846_; uint8_t v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; 
v___x_845_ = ((lean_object*)(l_Std_Time_instReprOffsetX_repr___closed__3));
lean_inc(v___y_844_);
v___x_846_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_846_, 0, v___y_844_);
lean_ctor_set(v___x_846_, 1, v___x_845_);
v___x_847_ = 0;
v___x_848_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_848_, 0, v___x_846_);
lean_ctor_set_uint8(v___x_848_, sizeof(void*)*1, v___x_847_);
v___x_849_ = l_Repr_addAppParen(v___x_848_, v_prec_835_);
return v___x_849_;
}
v___jp_850_:
{
lean_object* v___x_852_; lean_object* v___x_853_; uint8_t v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; 
v___x_852_ = ((lean_object*)(l_Std_Time_instReprOffsetX_repr___closed__5));
lean_inc(v___y_851_);
v___x_853_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_853_, 0, v___y_851_);
lean_ctor_set(v___x_853_, 1, v___x_852_);
v___x_854_ = 0;
v___x_855_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_855_, 0, v___x_853_);
lean_ctor_set_uint8(v___x_855_, sizeof(void*)*1, v___x_854_);
v___x_856_ = l_Repr_addAppParen(v___x_855_, v_prec_835_);
return v___x_856_;
}
v___jp_857_:
{
lean_object* v___x_859_; lean_object* v___x_860_; uint8_t v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; 
v___x_859_ = ((lean_object*)(l_Std_Time_instReprOffsetX_repr___closed__7));
lean_inc(v___y_858_);
v___x_860_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_860_, 0, v___y_858_);
lean_ctor_set(v___x_860_, 1, v___x_859_);
v___x_861_ = 0;
v___x_862_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_862_, 0, v___x_860_);
lean_ctor_set_uint8(v___x_862_, sizeof(void*)*1, v___x_861_);
v___x_863_ = l_Repr_addAppParen(v___x_862_, v_prec_835_);
return v___x_863_;
}
v___jp_864_:
{
lean_object* v___x_866_; lean_object* v___x_867_; uint8_t v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; 
v___x_866_ = ((lean_object*)(l_Std_Time_instReprOffsetX_repr___closed__9));
lean_inc(v___y_865_);
v___x_867_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_867_, 0, v___y_865_);
lean_ctor_set(v___x_867_, 1, v___x_866_);
v___x_868_ = 0;
v___x_869_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_869_, 0, v___x_867_);
lean_ctor_set_uint8(v___x_869_, sizeof(void*)*1, v___x_868_);
v___x_870_ = l_Repr_addAppParen(v___x_869_, v_prec_835_);
return v___x_870_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprOffsetX_repr___boxed(lean_object* v_x_891_, lean_object* v_prec_892_){
_start:
{
uint8_t v_x_275__boxed_893_; lean_object* v_res_894_; 
v_x_275__boxed_893_ = lean_unbox(v_x_891_);
v_res_894_ = l_Std_Time_instReprOffsetX_repr(v_x_275__boxed_893_, v_prec_892_);
lean_dec(v_prec_892_);
return v_res_894_;
}
}
static uint8_t _init_l_Std_Time_instInhabitedOffsetX_default(void){
_start:
{
uint8_t v___x_897_; 
v___x_897_ = 0;
return v___x_897_;
}
}
static uint8_t _init_l_Std_Time_instInhabitedOffsetX(void){
_start:
{
uint8_t v___x_898_; 
v___x_898_ = 0;
return v___x_898_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_classify(lean_object* v_num_914_){
_start:
{
lean_object* v___x_915_; uint8_t v___x_916_; 
v___x_915_ = lean_unsigned_to_nat(1u);
v___x_916_ = lean_nat_dec_eq(v_num_914_, v___x_915_);
if (v___x_916_ == 0)
{
lean_object* v___x_917_; uint8_t v___x_918_; 
v___x_917_ = lean_unsigned_to_nat(2u);
v___x_918_ = lean_nat_dec_eq(v_num_914_, v___x_917_);
if (v___x_918_ == 0)
{
lean_object* v___x_919_; uint8_t v___x_920_; 
v___x_919_ = lean_unsigned_to_nat(3u);
v___x_920_ = lean_nat_dec_eq(v_num_914_, v___x_919_);
if (v___x_920_ == 0)
{
lean_object* v___x_921_; uint8_t v___x_922_; 
v___x_921_ = lean_unsigned_to_nat(4u);
v___x_922_ = lean_nat_dec_eq(v_num_914_, v___x_921_);
if (v___x_922_ == 0)
{
lean_object* v___x_923_; uint8_t v___x_924_; 
v___x_923_ = lean_unsigned_to_nat(5u);
v___x_924_ = lean_nat_dec_eq(v_num_914_, v___x_923_);
if (v___x_924_ == 0)
{
lean_object* v___x_925_; 
v___x_925_ = lean_box(0);
return v___x_925_;
}
else
{
lean_object* v___x_926_; 
v___x_926_ = ((lean_object*)(l_Std_Time_OffsetX_classify___closed__0));
return v___x_926_;
}
}
else
{
lean_object* v___x_927_; 
v___x_927_ = ((lean_object*)(l_Std_Time_OffsetX_classify___closed__1));
return v___x_927_;
}
}
else
{
lean_object* v___x_928_; 
v___x_928_ = ((lean_object*)(l_Std_Time_OffsetX_classify___closed__2));
return v___x_928_;
}
}
else
{
lean_object* v___x_929_; 
v___x_929_ = ((lean_object*)(l_Std_Time_OffsetX_classify___closed__3));
return v___x_929_;
}
}
else
{
lean_object* v___x_930_; 
v___x_930_ = ((lean_object*)(l_Std_Time_OffsetX_classify___closed__4));
return v___x_930_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetX_classify___boxed(lean_object* v_num_931_){
_start:
{
lean_object* v_res_932_; 
v_res_932_ = l_Std_Time_OffsetX_classify(v_num_931_);
lean_dec(v_num_931_);
return v_res_932_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_ctorIdx___impl(uint8_t v_x_933_){
_start:
{
lean_object* v___x_934_; lean_object* v___x_935_; 
v___x_934_ = lean_box(v_x_933_);
v___x_935_ = lean_obj_tag_nat(v___x_934_);
lean_dec(v___x_934_);
return v___x_935_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_ctorIdx___impl___boxed(lean_object* v_x_936_){
_start:
{
uint8_t v_x_4__boxed_937_; lean_object* v_res_938_; 
v_x_4__boxed_937_ = lean_unbox(v_x_936_);
v_res_938_ = l_Std_Time_OffsetO_ctorIdx___impl(v_x_4__boxed_937_);
return v_res_938_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_ctorElim___redArg(lean_object* v_k_939_){
_start:
{
lean_inc(v_k_939_);
return v_k_939_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_ctorElim___redArg___boxed(lean_object* v_k_940_){
_start:
{
lean_object* v_res_941_; 
v_res_941_ = l_Std_Time_OffsetO_ctorElim___redArg(v_k_940_);
lean_dec(v_k_940_);
return v_res_941_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_ctorElim(lean_object* v_motive_942_, lean_object* v_ctorIdx_943_, uint8_t v_t_944_, lean_object* v_h_945_, lean_object* v_k_946_){
_start:
{
lean_inc(v_k_946_);
return v_k_946_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_ctorElim___boxed(lean_object* v_motive_947_, lean_object* v_ctorIdx_948_, lean_object* v_t_949_, lean_object* v_h_950_, lean_object* v_k_951_){
_start:
{
uint8_t v_t_boxed_952_; lean_object* v_res_953_; 
v_t_boxed_952_ = lean_unbox(v_t_949_);
v_res_953_ = l_Std_Time_OffsetO_ctorElim(v_motive_947_, v_ctorIdx_948_, v_t_boxed_952_, v_h_950_, v_k_951_);
lean_dec(v_k_951_);
lean_dec(v_ctorIdx_948_);
return v_res_953_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_short_elim___redArg(lean_object* v_short_954_){
_start:
{
lean_inc(v_short_954_);
return v_short_954_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_short_elim___redArg___boxed(lean_object* v_short_955_){
_start:
{
lean_object* v_res_956_; 
v_res_956_ = l_Std_Time_OffsetO_short_elim___redArg(v_short_955_);
lean_dec(v_short_955_);
return v_res_956_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_short_elim(lean_object* v_motive_957_, uint8_t v_t_958_, lean_object* v_h_959_, lean_object* v_short_960_){
_start:
{
lean_inc(v_short_960_);
return v_short_960_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_short_elim___boxed(lean_object* v_motive_961_, lean_object* v_t_962_, lean_object* v_h_963_, lean_object* v_short_964_){
_start:
{
uint8_t v_t_boxed_965_; lean_object* v_res_966_; 
v_t_boxed_965_ = lean_unbox(v_t_962_);
v_res_966_ = l_Std_Time_OffsetO_short_elim(v_motive_961_, v_t_boxed_965_, v_h_963_, v_short_964_);
lean_dec(v_short_964_);
return v_res_966_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_full_elim___redArg(lean_object* v_full_967_){
_start:
{
lean_inc(v_full_967_);
return v_full_967_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_full_elim___redArg___boxed(lean_object* v_full_968_){
_start:
{
lean_object* v_res_969_; 
v_res_969_ = l_Std_Time_OffsetO_full_elim___redArg(v_full_968_);
lean_dec(v_full_968_);
return v_res_969_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_full_elim(lean_object* v_motive_970_, uint8_t v_t_971_, lean_object* v_h_972_, lean_object* v_full_973_){
_start:
{
lean_inc(v_full_973_);
return v_full_973_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_full_elim___boxed(lean_object* v_motive_974_, lean_object* v_t_975_, lean_object* v_h_976_, lean_object* v_full_977_){
_start:
{
uint8_t v_t_boxed_978_; lean_object* v_res_979_; 
v_t_boxed_978_ = lean_unbox(v_t_975_);
v_res_979_ = l_Std_Time_OffsetO_full_elim(v_motive_974_, v_t_boxed_978_, v_h_976_, v_full_977_);
lean_dec(v_full_977_);
return v_res_979_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprOffsetO_repr(uint8_t v_x_986_, lean_object* v_prec_987_){
_start:
{
lean_object* v___y_989_; lean_object* v___y_996_; 
if (v_x_986_ == 0)
{
lean_object* v___x_1002_; uint8_t v___x_1003_; 
v___x_1002_ = lean_unsigned_to_nat(1024u);
v___x_1003_ = lean_nat_dec_le(v___x_1002_, v_prec_987_);
if (v___x_1003_ == 0)
{
lean_object* v___x_1004_; 
v___x_1004_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_989_ = v___x_1004_;
goto v___jp_988_;
}
else
{
lean_object* v___x_1005_; 
v___x_1005_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_989_ = v___x_1005_;
goto v___jp_988_;
}
}
else
{
lean_object* v___x_1006_; uint8_t v___x_1007_; 
v___x_1006_ = lean_unsigned_to_nat(1024u);
v___x_1007_ = lean_nat_dec_le(v___x_1006_, v_prec_987_);
if (v___x_1007_ == 0)
{
lean_object* v___x_1008_; 
v___x_1008_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_996_ = v___x_1008_;
goto v___jp_995_;
}
else
{
lean_object* v___x_1009_; 
v___x_1009_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_996_ = v___x_1009_;
goto v___jp_995_;
}
}
v___jp_988_:
{
lean_object* v___x_990_; lean_object* v___x_991_; uint8_t v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; 
v___x_990_ = ((lean_object*)(l_Std_Time_instReprOffsetO_repr___closed__1));
lean_inc(v___y_989_);
v___x_991_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_991_, 0, v___y_989_);
lean_ctor_set(v___x_991_, 1, v___x_990_);
v___x_992_ = 0;
v___x_993_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_993_, 0, v___x_991_);
lean_ctor_set_uint8(v___x_993_, sizeof(void*)*1, v___x_992_);
v___x_994_ = l_Repr_addAppParen(v___x_993_, v_prec_987_);
return v___x_994_;
}
v___jp_995_:
{
lean_object* v___x_997_; lean_object* v___x_998_; uint8_t v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; 
v___x_997_ = ((lean_object*)(l_Std_Time_instReprOffsetO_repr___closed__3));
lean_inc(v___y_996_);
v___x_998_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_998_, 0, v___y_996_);
lean_ctor_set(v___x_998_, 1, v___x_997_);
v___x_999_ = 0;
v___x_1000_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1000_, 0, v___x_998_);
lean_ctor_set_uint8(v___x_1000_, sizeof(void*)*1, v___x_999_);
v___x_1001_ = l_Repr_addAppParen(v___x_1000_, v_prec_987_);
return v___x_1001_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprOffsetO_repr___boxed(lean_object* v_x_1010_, lean_object* v_prec_1011_){
_start:
{
uint8_t v_x_113__boxed_1012_; lean_object* v_res_1013_; 
v_x_113__boxed_1012_ = lean_unbox(v_x_1010_);
v_res_1013_ = l_Std_Time_instReprOffsetO_repr(v_x_113__boxed_1012_, v_prec_1011_);
lean_dec(v_prec_1011_);
return v_res_1013_;
}
}
static uint8_t _init_l_Std_Time_instInhabitedOffsetO_default(void){
_start:
{
uint8_t v___x_1016_; 
v___x_1016_ = 0;
return v___x_1016_;
}
}
static uint8_t _init_l_Std_Time_instInhabitedOffsetO(void){
_start:
{
uint8_t v___x_1017_; 
v___x_1017_ = 0;
return v___x_1017_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_classify(lean_object* v_num_1024_){
_start:
{
lean_object* v___x_1025_; uint8_t v___x_1026_; 
v___x_1025_ = lean_unsigned_to_nat(1u);
v___x_1026_ = lean_nat_dec_eq(v_num_1024_, v___x_1025_);
if (v___x_1026_ == 0)
{
lean_object* v___x_1027_; uint8_t v___x_1028_; 
v___x_1027_ = lean_unsigned_to_nat(4u);
v___x_1028_ = lean_nat_dec_eq(v_num_1024_, v___x_1027_);
if (v___x_1028_ == 0)
{
lean_object* v___x_1029_; 
v___x_1029_ = lean_box(0);
return v___x_1029_;
}
else
{
lean_object* v___x_1030_; 
v___x_1030_ = ((lean_object*)(l_Std_Time_OffsetO_classify___closed__0));
return v___x_1030_;
}
}
else
{
lean_object* v___x_1031_; 
v___x_1031_ = ((lean_object*)(l_Std_Time_OffsetO_classify___closed__1));
return v___x_1031_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetO_classify___boxed(lean_object* v_num_1032_){
_start:
{
lean_object* v_res_1033_; 
v_res_1033_ = l_Std_Time_OffsetO_classify(v_num_1032_);
lean_dec(v_num_1032_);
return v_res_1033_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_ctorIdx___impl(uint8_t v_x_1034_){
_start:
{
lean_object* v___x_1035_; lean_object* v___x_1036_; 
v___x_1035_ = lean_box(v_x_1034_);
v___x_1036_ = lean_obj_tag_nat(v___x_1035_);
lean_dec(v___x_1035_);
return v___x_1036_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_ctorIdx___impl___boxed(lean_object* v_x_1037_){
_start:
{
uint8_t v_x_4__boxed_1038_; lean_object* v_res_1039_; 
v_x_4__boxed_1038_ = lean_unbox(v_x_1037_);
v_res_1039_ = l_Std_Time_OffsetZ_ctorIdx___impl(v_x_4__boxed_1038_);
return v_res_1039_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_ctorElim___redArg(lean_object* v_k_1040_){
_start:
{
lean_inc(v_k_1040_);
return v_k_1040_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_ctorElim___redArg___boxed(lean_object* v_k_1041_){
_start:
{
lean_object* v_res_1042_; 
v_res_1042_ = l_Std_Time_OffsetZ_ctorElim___redArg(v_k_1041_);
lean_dec(v_k_1041_);
return v_res_1042_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_ctorElim(lean_object* v_motive_1043_, lean_object* v_ctorIdx_1044_, uint8_t v_t_1045_, lean_object* v_h_1046_, lean_object* v_k_1047_){
_start:
{
lean_inc(v_k_1047_);
return v_k_1047_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_ctorElim___boxed(lean_object* v_motive_1048_, lean_object* v_ctorIdx_1049_, lean_object* v_t_1050_, lean_object* v_h_1051_, lean_object* v_k_1052_){
_start:
{
uint8_t v_t_boxed_1053_; lean_object* v_res_1054_; 
v_t_boxed_1053_ = lean_unbox(v_t_1050_);
v_res_1054_ = l_Std_Time_OffsetZ_ctorElim(v_motive_1048_, v_ctorIdx_1049_, v_t_boxed_1053_, v_h_1051_, v_k_1052_);
lean_dec(v_k_1052_);
lean_dec(v_ctorIdx_1049_);
return v_res_1054_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_hourMinute_elim___redArg(lean_object* v_hourMinute_1055_){
_start:
{
lean_inc(v_hourMinute_1055_);
return v_hourMinute_1055_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_hourMinute_elim___redArg___boxed(lean_object* v_hourMinute_1056_){
_start:
{
lean_object* v_res_1057_; 
v_res_1057_ = l_Std_Time_OffsetZ_hourMinute_elim___redArg(v_hourMinute_1056_);
lean_dec(v_hourMinute_1056_);
return v_res_1057_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_hourMinute_elim(lean_object* v_motive_1058_, uint8_t v_t_1059_, lean_object* v_h_1060_, lean_object* v_hourMinute_1061_){
_start:
{
lean_inc(v_hourMinute_1061_);
return v_hourMinute_1061_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_hourMinute_elim___boxed(lean_object* v_motive_1062_, lean_object* v_t_1063_, lean_object* v_h_1064_, lean_object* v_hourMinute_1065_){
_start:
{
uint8_t v_t_boxed_1066_; lean_object* v_res_1067_; 
v_t_boxed_1066_ = lean_unbox(v_t_1063_);
v_res_1067_ = l_Std_Time_OffsetZ_hourMinute_elim(v_motive_1062_, v_t_boxed_1066_, v_h_1064_, v_hourMinute_1065_);
lean_dec(v_hourMinute_1065_);
return v_res_1067_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_full_elim___redArg(lean_object* v_full_1068_){
_start:
{
lean_inc(v_full_1068_);
return v_full_1068_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_full_elim___redArg___boxed(lean_object* v_full_1069_){
_start:
{
lean_object* v_res_1070_; 
v_res_1070_ = l_Std_Time_OffsetZ_full_elim___redArg(v_full_1069_);
lean_dec(v_full_1069_);
return v_res_1070_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_full_elim(lean_object* v_motive_1071_, uint8_t v_t_1072_, lean_object* v_h_1073_, lean_object* v_full_1074_){
_start:
{
lean_inc(v_full_1074_);
return v_full_1074_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_full_elim___boxed(lean_object* v_motive_1075_, lean_object* v_t_1076_, lean_object* v_h_1077_, lean_object* v_full_1078_){
_start:
{
uint8_t v_t_boxed_1079_; lean_object* v_res_1080_; 
v_t_boxed_1079_ = lean_unbox(v_t_1076_);
v_res_1080_ = l_Std_Time_OffsetZ_full_elim(v_motive_1075_, v_t_boxed_1079_, v_h_1077_, v_full_1078_);
lean_dec(v_full_1078_);
return v_res_1080_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_hourMinuteSecondColon_elim___redArg(lean_object* v_hourMinuteSecondColon_1081_){
_start:
{
lean_inc(v_hourMinuteSecondColon_1081_);
return v_hourMinuteSecondColon_1081_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_hourMinuteSecondColon_elim___redArg___boxed(lean_object* v_hourMinuteSecondColon_1082_){
_start:
{
lean_object* v_res_1083_; 
v_res_1083_ = l_Std_Time_OffsetZ_hourMinuteSecondColon_elim___redArg(v_hourMinuteSecondColon_1082_);
lean_dec(v_hourMinuteSecondColon_1082_);
return v_res_1083_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_hourMinuteSecondColon_elim(lean_object* v_motive_1084_, uint8_t v_t_1085_, lean_object* v_h_1086_, lean_object* v_hourMinuteSecondColon_1087_){
_start:
{
lean_inc(v_hourMinuteSecondColon_1087_);
return v_hourMinuteSecondColon_1087_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_hourMinuteSecondColon_elim___boxed(lean_object* v_motive_1088_, lean_object* v_t_1089_, lean_object* v_h_1090_, lean_object* v_hourMinuteSecondColon_1091_){
_start:
{
uint8_t v_t_boxed_1092_; lean_object* v_res_1093_; 
v_t_boxed_1092_ = lean_unbox(v_t_1089_);
v_res_1093_ = l_Std_Time_OffsetZ_hourMinuteSecondColon_elim(v_motive_1088_, v_t_boxed_1092_, v_h_1090_, v_hourMinuteSecondColon_1091_);
lean_dec(v_hourMinuteSecondColon_1091_);
return v_res_1093_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprOffsetZ_repr(uint8_t v_x_1103_, lean_object* v_prec_1104_){
_start:
{
lean_object* v___y_1106_; lean_object* v___y_1113_; lean_object* v___y_1120_; 
switch(v_x_1103_)
{
case 0:
{
lean_object* v___x_1126_; uint8_t v___x_1127_; 
v___x_1126_ = lean_unsigned_to_nat(1024u);
v___x_1127_ = lean_nat_dec_le(v___x_1126_, v_prec_1104_);
if (v___x_1127_ == 0)
{
lean_object* v___x_1128_; 
v___x_1128_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_1106_ = v___x_1128_;
goto v___jp_1105_;
}
else
{
lean_object* v___x_1129_; 
v___x_1129_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_1106_ = v___x_1129_;
goto v___jp_1105_;
}
}
case 1:
{
lean_object* v___x_1130_; uint8_t v___x_1131_; 
v___x_1130_ = lean_unsigned_to_nat(1024u);
v___x_1131_ = lean_nat_dec_le(v___x_1130_, v_prec_1104_);
if (v___x_1131_ == 0)
{
lean_object* v___x_1132_; 
v___x_1132_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_1113_ = v___x_1132_;
goto v___jp_1112_;
}
else
{
lean_object* v___x_1133_; 
v___x_1133_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_1113_ = v___x_1133_;
goto v___jp_1112_;
}
}
default: 
{
lean_object* v___x_1134_; uint8_t v___x_1135_; 
v___x_1134_ = lean_unsigned_to_nat(1024u);
v___x_1135_ = lean_nat_dec_le(v___x_1134_, v_prec_1104_);
if (v___x_1135_ == 0)
{
lean_object* v___x_1136_; 
v___x_1136_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_1120_ = v___x_1136_;
goto v___jp_1119_;
}
else
{
lean_object* v___x_1137_; 
v___x_1137_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_1120_ = v___x_1137_;
goto v___jp_1119_;
}
}
}
v___jp_1105_:
{
lean_object* v___x_1107_; lean_object* v___x_1108_; uint8_t v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; 
v___x_1107_ = ((lean_object*)(l_Std_Time_instReprOffsetZ_repr___closed__1));
lean_inc(v___y_1106_);
v___x_1108_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1108_, 0, v___y_1106_);
lean_ctor_set(v___x_1108_, 1, v___x_1107_);
v___x_1109_ = 0;
v___x_1110_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1110_, 0, v___x_1108_);
lean_ctor_set_uint8(v___x_1110_, sizeof(void*)*1, v___x_1109_);
v___x_1111_ = l_Repr_addAppParen(v___x_1110_, v_prec_1104_);
return v___x_1111_;
}
v___jp_1112_:
{
lean_object* v___x_1114_; lean_object* v___x_1115_; uint8_t v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; 
v___x_1114_ = ((lean_object*)(l_Std_Time_instReprOffsetZ_repr___closed__3));
lean_inc(v___y_1113_);
v___x_1115_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1115_, 0, v___y_1113_);
lean_ctor_set(v___x_1115_, 1, v___x_1114_);
v___x_1116_ = 0;
v___x_1117_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1117_, 0, v___x_1115_);
lean_ctor_set_uint8(v___x_1117_, sizeof(void*)*1, v___x_1116_);
v___x_1118_ = l_Repr_addAppParen(v___x_1117_, v_prec_1104_);
return v___x_1118_;
}
v___jp_1119_:
{
lean_object* v___x_1121_; lean_object* v___x_1122_; uint8_t v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; 
v___x_1121_ = ((lean_object*)(l_Std_Time_instReprOffsetZ_repr___closed__5));
lean_inc(v___y_1120_);
v___x_1122_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1122_, 0, v___y_1120_);
lean_ctor_set(v___x_1122_, 1, v___x_1121_);
v___x_1123_ = 0;
v___x_1124_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1124_, 0, v___x_1122_);
lean_ctor_set_uint8(v___x_1124_, sizeof(void*)*1, v___x_1123_);
v___x_1125_ = l_Repr_addAppParen(v___x_1124_, v_prec_1104_);
return v___x_1125_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprOffsetZ_repr___boxed(lean_object* v_x_1138_, lean_object* v_prec_1139_){
_start:
{
uint8_t v_x_167__boxed_1140_; lean_object* v_res_1141_; 
v_x_167__boxed_1140_ = lean_unbox(v_x_1138_);
v_res_1141_ = l_Std_Time_instReprOffsetZ_repr(v_x_167__boxed_1140_, v_prec_1139_);
lean_dec(v_prec_1139_);
return v_res_1141_;
}
}
static uint8_t _init_l_Std_Time_instInhabitedOffsetZ_default(void){
_start:
{
uint8_t v___x_1144_; 
v___x_1144_ = 0;
return v___x_1144_;
}
}
static uint8_t _init_l_Std_Time_instInhabitedOffsetZ(void){
_start:
{
uint8_t v___x_1145_; 
v___x_1145_ = 0;
return v___x_1145_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_classify(lean_object* v_num_1155_){
_start:
{
lean_object* v___x_1158_; uint8_t v___x_1159_; 
v___x_1158_ = lean_unsigned_to_nat(1u);
v___x_1159_ = lean_nat_dec_eq(v_num_1155_, v___x_1158_);
if (v___x_1159_ == 0)
{
lean_object* v___x_1160_; uint8_t v___x_1161_; 
v___x_1160_ = lean_unsigned_to_nat(2u);
v___x_1161_ = lean_nat_dec_eq(v_num_1155_, v___x_1160_);
if (v___x_1161_ == 0)
{
lean_object* v___x_1162_; uint8_t v___x_1163_; 
v___x_1162_ = lean_unsigned_to_nat(3u);
v___x_1163_ = lean_nat_dec_eq(v_num_1155_, v___x_1162_);
if (v___x_1163_ == 0)
{
lean_object* v___x_1164_; uint8_t v___x_1165_; 
v___x_1164_ = lean_unsigned_to_nat(4u);
v___x_1165_ = lean_nat_dec_eq(v_num_1155_, v___x_1164_);
if (v___x_1165_ == 0)
{
lean_object* v___x_1166_; uint8_t v___x_1167_; 
v___x_1166_ = lean_unsigned_to_nat(5u);
v___x_1167_ = lean_nat_dec_eq(v_num_1155_, v___x_1166_);
if (v___x_1167_ == 0)
{
lean_object* v___x_1168_; 
v___x_1168_ = lean_box(0);
return v___x_1168_;
}
else
{
lean_object* v___x_1169_; 
v___x_1169_ = ((lean_object*)(l_Std_Time_OffsetZ_classify___closed__1));
return v___x_1169_;
}
}
else
{
lean_object* v___x_1170_; 
v___x_1170_ = ((lean_object*)(l_Std_Time_OffsetZ_classify___closed__2));
return v___x_1170_;
}
}
else
{
goto v___jp_1156_;
}
}
else
{
goto v___jp_1156_;
}
}
else
{
goto v___jp_1156_;
}
v___jp_1156_:
{
lean_object* v___x_1157_; 
v___x_1157_ = ((lean_object*)(l_Std_Time_OffsetZ_classify___closed__0));
return v___x_1157_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_OffsetZ_classify___boxed(lean_object* v_num_1171_){
_start:
{
lean_object* v_res_1172_; 
v_res_1172_ = l_Std_Time_OffsetZ_classify(v_num_1171_);
lean_dec(v_num_1171_);
return v_res_1172_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_ctorIdx___impl(uint8_t v_x_1173_){
_start:
{
lean_object* v___x_1174_; lean_object* v___x_1175_; 
v___x_1174_ = lean_box(v_x_1173_);
v___x_1175_ = lean_obj_tag_nat(v___x_1174_);
lean_dec(v___x_1174_);
return v___x_1175_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_ctorIdx___impl___boxed(lean_object* v_x_1176_){
_start:
{
uint8_t v_x_4__boxed_1177_; lean_object* v_res_1178_; 
v_x_4__boxed_1177_ = lean_unbox(v_x_1176_);
v_res_1178_ = l_Std_Time_DayPeriod_ctorIdx___impl(v_x_4__boxed_1177_);
return v_res_1178_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_ctorElim___redArg(lean_object* v_k_1179_){
_start:
{
lean_inc(v_k_1179_);
return v_k_1179_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_ctorElim___redArg___boxed(lean_object* v_k_1180_){
_start:
{
lean_object* v_res_1181_; 
v_res_1181_ = l_Std_Time_DayPeriod_ctorElim___redArg(v_k_1180_);
lean_dec(v_k_1180_);
return v_res_1181_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_ctorElim(lean_object* v_motive_1182_, lean_object* v_ctorIdx_1183_, uint8_t v_t_1184_, lean_object* v_h_1185_, lean_object* v_k_1186_){
_start:
{
lean_inc(v_k_1186_);
return v_k_1186_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_ctorElim___boxed(lean_object* v_motive_1187_, lean_object* v_ctorIdx_1188_, lean_object* v_t_1189_, lean_object* v_h_1190_, lean_object* v_k_1191_){
_start:
{
uint8_t v_t_boxed_1192_; lean_object* v_res_1193_; 
v_t_boxed_1192_ = lean_unbox(v_t_1189_);
v_res_1193_ = l_Std_Time_DayPeriod_ctorElim(v_motive_1187_, v_ctorIdx_1188_, v_t_boxed_1192_, v_h_1190_, v_k_1191_);
lean_dec(v_k_1191_);
lean_dec(v_ctorIdx_1188_);
return v_res_1193_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_am_elim___redArg(lean_object* v_am_1194_){
_start:
{
lean_inc(v_am_1194_);
return v_am_1194_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_am_elim___redArg___boxed(lean_object* v_am_1195_){
_start:
{
lean_object* v_res_1196_; 
v_res_1196_ = l_Std_Time_DayPeriod_am_elim___redArg(v_am_1195_);
lean_dec(v_am_1195_);
return v_res_1196_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_am_elim(lean_object* v_motive_1197_, uint8_t v_t_1198_, lean_object* v_h_1199_, lean_object* v_am_1200_){
_start:
{
lean_inc(v_am_1200_);
return v_am_1200_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_am_elim___boxed(lean_object* v_motive_1201_, lean_object* v_t_1202_, lean_object* v_h_1203_, lean_object* v_am_1204_){
_start:
{
uint8_t v_t_boxed_1205_; lean_object* v_res_1206_; 
v_t_boxed_1205_ = lean_unbox(v_t_1202_);
v_res_1206_ = l_Std_Time_DayPeriod_am_elim(v_motive_1201_, v_t_boxed_1205_, v_h_1203_, v_am_1204_);
lean_dec(v_am_1204_);
return v_res_1206_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_pm_elim___redArg(lean_object* v_pm_1207_){
_start:
{
lean_inc(v_pm_1207_);
return v_pm_1207_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_pm_elim___redArg___boxed(lean_object* v_pm_1208_){
_start:
{
lean_object* v_res_1209_; 
v_res_1209_ = l_Std_Time_DayPeriod_pm_elim___redArg(v_pm_1208_);
lean_dec(v_pm_1208_);
return v_res_1209_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_pm_elim(lean_object* v_motive_1210_, uint8_t v_t_1211_, lean_object* v_h_1212_, lean_object* v_pm_1213_){
_start:
{
lean_inc(v_pm_1213_);
return v_pm_1213_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_pm_elim___boxed(lean_object* v_motive_1214_, lean_object* v_t_1215_, lean_object* v_h_1216_, lean_object* v_pm_1217_){
_start:
{
uint8_t v_t_boxed_1218_; lean_object* v_res_1219_; 
v_t_boxed_1218_ = lean_unbox(v_t_1215_);
v_res_1219_ = l_Std_Time_DayPeriod_pm_elim(v_motive_1214_, v_t_boxed_1218_, v_h_1216_, v_pm_1217_);
lean_dec(v_pm_1217_);
return v_res_1219_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_noon_elim___redArg(lean_object* v_noon_1220_){
_start:
{
lean_inc(v_noon_1220_);
return v_noon_1220_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_noon_elim___redArg___boxed(lean_object* v_noon_1221_){
_start:
{
lean_object* v_res_1222_; 
v_res_1222_ = l_Std_Time_DayPeriod_noon_elim___redArg(v_noon_1221_);
lean_dec(v_noon_1221_);
return v_res_1222_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_noon_elim(lean_object* v_motive_1223_, uint8_t v_t_1224_, lean_object* v_h_1225_, lean_object* v_noon_1226_){
_start:
{
lean_inc(v_noon_1226_);
return v_noon_1226_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_noon_elim___boxed(lean_object* v_motive_1227_, lean_object* v_t_1228_, lean_object* v_h_1229_, lean_object* v_noon_1230_){
_start:
{
uint8_t v_t_boxed_1231_; lean_object* v_res_1232_; 
v_t_boxed_1231_ = lean_unbox(v_t_1228_);
v_res_1232_ = l_Std_Time_DayPeriod_noon_elim(v_motive_1227_, v_t_boxed_1231_, v_h_1229_, v_noon_1230_);
lean_dec(v_noon_1230_);
return v_res_1232_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_midnight_elim___redArg(lean_object* v_midnight_1233_){
_start:
{
lean_inc(v_midnight_1233_);
return v_midnight_1233_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_midnight_elim___redArg___boxed(lean_object* v_midnight_1234_){
_start:
{
lean_object* v_res_1235_; 
v_res_1235_ = l_Std_Time_DayPeriod_midnight_elim___redArg(v_midnight_1234_);
lean_dec(v_midnight_1234_);
return v_res_1235_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_midnight_elim(lean_object* v_motive_1236_, uint8_t v_t_1237_, lean_object* v_h_1238_, lean_object* v_midnight_1239_){
_start:
{
lean_inc(v_midnight_1239_);
return v_midnight_1239_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DayPeriod_midnight_elim___boxed(lean_object* v_motive_1240_, lean_object* v_t_1241_, lean_object* v_h_1242_, lean_object* v_midnight_1243_){
_start:
{
uint8_t v_t_boxed_1244_; lean_object* v_res_1245_; 
v_t_boxed_1244_ = lean_unbox(v_t_1241_);
v_res_1245_ = l_Std_Time_DayPeriod_midnight_elim(v_motive_1240_, v_t_boxed_1244_, v_h_1242_, v_midnight_1243_);
lean_dec(v_midnight_1243_);
return v_res_1245_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprDayPeriod_repr(uint8_t v_x_1258_, lean_object* v_prec_1259_){
_start:
{
lean_object* v___y_1261_; lean_object* v___y_1268_; lean_object* v___y_1275_; lean_object* v___y_1282_; 
switch(v_x_1258_)
{
case 0:
{
lean_object* v___x_1288_; uint8_t v___x_1289_; 
v___x_1288_ = lean_unsigned_to_nat(1024u);
v___x_1289_ = lean_nat_dec_le(v___x_1288_, v_prec_1259_);
if (v___x_1289_ == 0)
{
lean_object* v___x_1290_; 
v___x_1290_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_1261_ = v___x_1290_;
goto v___jp_1260_;
}
else
{
lean_object* v___x_1291_; 
v___x_1291_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_1261_ = v___x_1291_;
goto v___jp_1260_;
}
}
case 1:
{
lean_object* v___x_1292_; uint8_t v___x_1293_; 
v___x_1292_ = lean_unsigned_to_nat(1024u);
v___x_1293_ = lean_nat_dec_le(v___x_1292_, v_prec_1259_);
if (v___x_1293_ == 0)
{
lean_object* v___x_1294_; 
v___x_1294_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_1268_ = v___x_1294_;
goto v___jp_1267_;
}
else
{
lean_object* v___x_1295_; 
v___x_1295_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_1268_ = v___x_1295_;
goto v___jp_1267_;
}
}
case 2:
{
lean_object* v___x_1296_; uint8_t v___x_1297_; 
v___x_1296_ = lean_unsigned_to_nat(1024u);
v___x_1297_ = lean_nat_dec_le(v___x_1296_, v_prec_1259_);
if (v___x_1297_ == 0)
{
lean_object* v___x_1298_; 
v___x_1298_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_1275_ = v___x_1298_;
goto v___jp_1274_;
}
else
{
lean_object* v___x_1299_; 
v___x_1299_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_1275_ = v___x_1299_;
goto v___jp_1274_;
}
}
default: 
{
lean_object* v___x_1300_; uint8_t v___x_1301_; 
v___x_1300_ = lean_unsigned_to_nat(1024u);
v___x_1301_ = lean_nat_dec_le(v___x_1300_, v_prec_1259_);
if (v___x_1301_ == 0)
{
lean_object* v___x_1302_; 
v___x_1302_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_1282_ = v___x_1302_;
goto v___jp_1281_;
}
else
{
lean_object* v___x_1303_; 
v___x_1303_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_1282_ = v___x_1303_;
goto v___jp_1281_;
}
}
}
v___jp_1260_:
{
lean_object* v___x_1262_; lean_object* v___x_1263_; uint8_t v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; 
v___x_1262_ = ((lean_object*)(l_Std_Time_instReprDayPeriod_repr___closed__1));
lean_inc(v___y_1261_);
v___x_1263_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1263_, 0, v___y_1261_);
lean_ctor_set(v___x_1263_, 1, v___x_1262_);
v___x_1264_ = 0;
v___x_1265_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1265_, 0, v___x_1263_);
lean_ctor_set_uint8(v___x_1265_, sizeof(void*)*1, v___x_1264_);
v___x_1266_ = l_Repr_addAppParen(v___x_1265_, v_prec_1259_);
return v___x_1266_;
}
v___jp_1267_:
{
lean_object* v___x_1269_; lean_object* v___x_1270_; uint8_t v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; 
v___x_1269_ = ((lean_object*)(l_Std_Time_instReprDayPeriod_repr___closed__3));
lean_inc(v___y_1268_);
v___x_1270_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1270_, 0, v___y_1268_);
lean_ctor_set(v___x_1270_, 1, v___x_1269_);
v___x_1271_ = 0;
v___x_1272_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1272_, 0, v___x_1270_);
lean_ctor_set_uint8(v___x_1272_, sizeof(void*)*1, v___x_1271_);
v___x_1273_ = l_Repr_addAppParen(v___x_1272_, v_prec_1259_);
return v___x_1273_;
}
v___jp_1274_:
{
lean_object* v___x_1276_; lean_object* v___x_1277_; uint8_t v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; 
v___x_1276_ = ((lean_object*)(l_Std_Time_instReprDayPeriod_repr___closed__5));
lean_inc(v___y_1275_);
v___x_1277_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1277_, 0, v___y_1275_);
lean_ctor_set(v___x_1277_, 1, v___x_1276_);
v___x_1278_ = 0;
v___x_1279_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1279_, 0, v___x_1277_);
lean_ctor_set_uint8(v___x_1279_, sizeof(void*)*1, v___x_1278_);
v___x_1280_ = l_Repr_addAppParen(v___x_1279_, v_prec_1259_);
return v___x_1280_;
}
v___jp_1281_:
{
lean_object* v___x_1283_; lean_object* v___x_1284_; uint8_t v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; 
v___x_1283_ = ((lean_object*)(l_Std_Time_instReprDayPeriod_repr___closed__7));
lean_inc(v___y_1282_);
v___x_1284_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1284_, 0, v___y_1282_);
lean_ctor_set(v___x_1284_, 1, v___x_1283_);
v___x_1285_ = 0;
v___x_1286_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1286_, 0, v___x_1284_);
lean_ctor_set_uint8(v___x_1286_, sizeof(void*)*1, v___x_1285_);
v___x_1287_ = l_Repr_addAppParen(v___x_1286_, v_prec_1259_);
return v___x_1287_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprDayPeriod_repr___boxed(lean_object* v_x_1304_, lean_object* v_prec_1305_){
_start:
{
uint8_t v_x_221__boxed_1306_; lean_object* v_res_1307_; 
v_x_221__boxed_1306_ = lean_unbox(v_x_1304_);
v_res_1307_ = l_Std_Time_instReprDayPeriod_repr(v_x_221__boxed_1306_, v_prec_1305_);
lean_dec(v_prec_1305_);
return v_res_1307_;
}
}
static uint8_t _init_l_Std_Time_instInhabitedDayPeriod_default(void){
_start:
{
uint8_t v___x_1310_; 
v___x_1310_ = 0;
return v___x_1310_;
}
}
static uint8_t _init_l_Std_Time_instInhabitedDayPeriod(void){
_start:
{
uint8_t v___x_1311_; 
v___x_1311_ = 0;
return v___x_1311_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_ctorIdx___impl(uint8_t v_x_1312_){
_start:
{
lean_object* v___x_1313_; lean_object* v___x_1314_; 
v___x_1313_ = lean_box(v_x_1312_);
v___x_1314_ = lean_obj_tag_nat(v___x_1313_);
lean_dec(v___x_1313_);
return v___x_1314_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_ctorIdx___impl___boxed(lean_object* v_x_1315_){
_start:
{
uint8_t v_x_4__boxed_1316_; lean_object* v_res_1317_; 
v_x_4__boxed_1316_ = lean_unbox(v_x_1315_);
v_res_1317_ = l_Std_Time_ExtendedDayPeriod_ctorIdx___impl(v_x_4__boxed_1316_);
return v_res_1317_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_ctorElim___redArg(lean_object* v_k_1318_){
_start:
{
lean_inc(v_k_1318_);
return v_k_1318_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_ctorElim___redArg___boxed(lean_object* v_k_1319_){
_start:
{
lean_object* v_res_1320_; 
v_res_1320_ = l_Std_Time_ExtendedDayPeriod_ctorElim___redArg(v_k_1319_);
lean_dec(v_k_1319_);
return v_res_1320_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_ctorElim(lean_object* v_motive_1321_, lean_object* v_ctorIdx_1322_, uint8_t v_t_1323_, lean_object* v_h_1324_, lean_object* v_k_1325_){
_start:
{
lean_inc(v_k_1325_);
return v_k_1325_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_ctorElim___boxed(lean_object* v_motive_1326_, lean_object* v_ctorIdx_1327_, lean_object* v_t_1328_, lean_object* v_h_1329_, lean_object* v_k_1330_){
_start:
{
uint8_t v_t_boxed_1331_; lean_object* v_res_1332_; 
v_t_boxed_1331_ = lean_unbox(v_t_1328_);
v_res_1332_ = l_Std_Time_ExtendedDayPeriod_ctorElim(v_motive_1326_, v_ctorIdx_1327_, v_t_boxed_1331_, v_h_1329_, v_k_1330_);
lean_dec(v_k_1330_);
lean_dec(v_ctorIdx_1327_);
return v_res_1332_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_midnight_elim___redArg(lean_object* v_midnight_1333_){
_start:
{
lean_inc(v_midnight_1333_);
return v_midnight_1333_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_midnight_elim___redArg___boxed(lean_object* v_midnight_1334_){
_start:
{
lean_object* v_res_1335_; 
v_res_1335_ = l_Std_Time_ExtendedDayPeriod_midnight_elim___redArg(v_midnight_1334_);
lean_dec(v_midnight_1334_);
return v_res_1335_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_midnight_elim(lean_object* v_motive_1336_, uint8_t v_t_1337_, lean_object* v_h_1338_, lean_object* v_midnight_1339_){
_start:
{
lean_inc(v_midnight_1339_);
return v_midnight_1339_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_midnight_elim___boxed(lean_object* v_motive_1340_, lean_object* v_t_1341_, lean_object* v_h_1342_, lean_object* v_midnight_1343_){
_start:
{
uint8_t v_t_boxed_1344_; lean_object* v_res_1345_; 
v_t_boxed_1344_ = lean_unbox(v_t_1341_);
v_res_1345_ = l_Std_Time_ExtendedDayPeriod_midnight_elim(v_motive_1340_, v_t_boxed_1344_, v_h_1342_, v_midnight_1343_);
lean_dec(v_midnight_1343_);
return v_res_1345_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_night_elim___redArg(lean_object* v_night_1346_){
_start:
{
lean_inc(v_night_1346_);
return v_night_1346_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_night_elim___redArg___boxed(lean_object* v_night_1347_){
_start:
{
lean_object* v_res_1348_; 
v_res_1348_ = l_Std_Time_ExtendedDayPeriod_night_elim___redArg(v_night_1347_);
lean_dec(v_night_1347_);
return v_res_1348_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_night_elim(lean_object* v_motive_1349_, uint8_t v_t_1350_, lean_object* v_h_1351_, lean_object* v_night_1352_){
_start:
{
lean_inc(v_night_1352_);
return v_night_1352_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_night_elim___boxed(lean_object* v_motive_1353_, lean_object* v_t_1354_, lean_object* v_h_1355_, lean_object* v_night_1356_){
_start:
{
uint8_t v_t_boxed_1357_; lean_object* v_res_1358_; 
v_t_boxed_1357_ = lean_unbox(v_t_1354_);
v_res_1358_ = l_Std_Time_ExtendedDayPeriod_night_elim(v_motive_1353_, v_t_boxed_1357_, v_h_1355_, v_night_1356_);
lean_dec(v_night_1356_);
return v_res_1358_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_morning_elim___redArg(lean_object* v_morning_1359_){
_start:
{
lean_inc(v_morning_1359_);
return v_morning_1359_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_morning_elim___redArg___boxed(lean_object* v_morning_1360_){
_start:
{
lean_object* v_res_1361_; 
v_res_1361_ = l_Std_Time_ExtendedDayPeriod_morning_elim___redArg(v_morning_1360_);
lean_dec(v_morning_1360_);
return v_res_1361_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_morning_elim(lean_object* v_motive_1362_, uint8_t v_t_1363_, lean_object* v_h_1364_, lean_object* v_morning_1365_){
_start:
{
lean_inc(v_morning_1365_);
return v_morning_1365_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_morning_elim___boxed(lean_object* v_motive_1366_, lean_object* v_t_1367_, lean_object* v_h_1368_, lean_object* v_morning_1369_){
_start:
{
uint8_t v_t_boxed_1370_; lean_object* v_res_1371_; 
v_t_boxed_1370_ = lean_unbox(v_t_1367_);
v_res_1371_ = l_Std_Time_ExtendedDayPeriod_morning_elim(v_motive_1366_, v_t_boxed_1370_, v_h_1368_, v_morning_1369_);
lean_dec(v_morning_1369_);
return v_res_1371_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_noon_elim___redArg(lean_object* v_noon_1372_){
_start:
{
lean_inc(v_noon_1372_);
return v_noon_1372_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_noon_elim___redArg___boxed(lean_object* v_noon_1373_){
_start:
{
lean_object* v_res_1374_; 
v_res_1374_ = l_Std_Time_ExtendedDayPeriod_noon_elim___redArg(v_noon_1373_);
lean_dec(v_noon_1373_);
return v_res_1374_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_noon_elim(lean_object* v_motive_1375_, uint8_t v_t_1376_, lean_object* v_h_1377_, lean_object* v_noon_1378_){
_start:
{
lean_inc(v_noon_1378_);
return v_noon_1378_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_noon_elim___boxed(lean_object* v_motive_1379_, lean_object* v_t_1380_, lean_object* v_h_1381_, lean_object* v_noon_1382_){
_start:
{
uint8_t v_t_boxed_1383_; lean_object* v_res_1384_; 
v_t_boxed_1383_ = lean_unbox(v_t_1380_);
v_res_1384_ = l_Std_Time_ExtendedDayPeriod_noon_elim(v_motive_1379_, v_t_boxed_1383_, v_h_1381_, v_noon_1382_);
lean_dec(v_noon_1382_);
return v_res_1384_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_afternoon_elim___redArg(lean_object* v_afternoon_1385_){
_start:
{
lean_inc(v_afternoon_1385_);
return v_afternoon_1385_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_afternoon_elim___redArg___boxed(lean_object* v_afternoon_1386_){
_start:
{
lean_object* v_res_1387_; 
v_res_1387_ = l_Std_Time_ExtendedDayPeriod_afternoon_elim___redArg(v_afternoon_1386_);
lean_dec(v_afternoon_1386_);
return v_res_1387_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_afternoon_elim(lean_object* v_motive_1388_, uint8_t v_t_1389_, lean_object* v_h_1390_, lean_object* v_afternoon_1391_){
_start:
{
lean_inc(v_afternoon_1391_);
return v_afternoon_1391_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_afternoon_elim___boxed(lean_object* v_motive_1392_, lean_object* v_t_1393_, lean_object* v_h_1394_, lean_object* v_afternoon_1395_){
_start:
{
uint8_t v_t_boxed_1396_; lean_object* v_res_1397_; 
v_t_boxed_1396_ = lean_unbox(v_t_1393_);
v_res_1397_ = l_Std_Time_ExtendedDayPeriod_afternoon_elim(v_motive_1392_, v_t_boxed_1396_, v_h_1394_, v_afternoon_1395_);
lean_dec(v_afternoon_1395_);
return v_res_1397_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_evening_elim___redArg(lean_object* v_evening_1398_){
_start:
{
lean_inc(v_evening_1398_);
return v_evening_1398_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_evening_elim___redArg___boxed(lean_object* v_evening_1399_){
_start:
{
lean_object* v_res_1400_; 
v_res_1400_ = l_Std_Time_ExtendedDayPeriod_evening_elim___redArg(v_evening_1399_);
lean_dec(v_evening_1399_);
return v_res_1400_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_evening_elim(lean_object* v_motive_1401_, uint8_t v_t_1402_, lean_object* v_h_1403_, lean_object* v_evening_1404_){
_start:
{
lean_inc(v_evening_1404_);
return v_evening_1404_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_ExtendedDayPeriod_evening_elim___boxed(lean_object* v_motive_1405_, lean_object* v_t_1406_, lean_object* v_h_1407_, lean_object* v_evening_1408_){
_start:
{
uint8_t v_t_boxed_1409_; lean_object* v_res_1410_; 
v_t_boxed_1409_ = lean_unbox(v_t_1406_);
v_res_1410_ = l_Std_Time_ExtendedDayPeriod_evening_elim(v_motive_1405_, v_t_boxed_1409_, v_h_1407_, v_evening_1408_);
lean_dec(v_evening_1408_);
return v_res_1410_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprExtendedDayPeriod_repr(uint8_t v_x_1429_, lean_object* v_prec_1430_){
_start:
{
lean_object* v___y_1432_; lean_object* v___y_1439_; lean_object* v___y_1446_; lean_object* v___y_1453_; lean_object* v___y_1460_; lean_object* v___y_1467_; 
switch(v_x_1429_)
{
case 0:
{
lean_object* v___x_1473_; uint8_t v___x_1474_; 
v___x_1473_ = lean_unsigned_to_nat(1024u);
v___x_1474_ = lean_nat_dec_le(v___x_1473_, v_prec_1430_);
if (v___x_1474_ == 0)
{
lean_object* v___x_1475_; 
v___x_1475_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_1432_ = v___x_1475_;
goto v___jp_1431_;
}
else
{
lean_object* v___x_1476_; 
v___x_1476_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_1432_ = v___x_1476_;
goto v___jp_1431_;
}
}
case 1:
{
lean_object* v___x_1477_; uint8_t v___x_1478_; 
v___x_1477_ = lean_unsigned_to_nat(1024u);
v___x_1478_ = lean_nat_dec_le(v___x_1477_, v_prec_1430_);
if (v___x_1478_ == 0)
{
lean_object* v___x_1479_; 
v___x_1479_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_1439_ = v___x_1479_;
goto v___jp_1438_;
}
else
{
lean_object* v___x_1480_; 
v___x_1480_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_1439_ = v___x_1480_;
goto v___jp_1438_;
}
}
case 2:
{
lean_object* v___x_1481_; uint8_t v___x_1482_; 
v___x_1481_ = lean_unsigned_to_nat(1024u);
v___x_1482_ = lean_nat_dec_le(v___x_1481_, v_prec_1430_);
if (v___x_1482_ == 0)
{
lean_object* v___x_1483_; 
v___x_1483_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_1446_ = v___x_1483_;
goto v___jp_1445_;
}
else
{
lean_object* v___x_1484_; 
v___x_1484_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_1446_ = v___x_1484_;
goto v___jp_1445_;
}
}
case 3:
{
lean_object* v___x_1485_; uint8_t v___x_1486_; 
v___x_1485_ = lean_unsigned_to_nat(1024u);
v___x_1486_ = lean_nat_dec_le(v___x_1485_, v_prec_1430_);
if (v___x_1486_ == 0)
{
lean_object* v___x_1487_; 
v___x_1487_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_1453_ = v___x_1487_;
goto v___jp_1452_;
}
else
{
lean_object* v___x_1488_; 
v___x_1488_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_1453_ = v___x_1488_;
goto v___jp_1452_;
}
}
case 4:
{
lean_object* v___x_1489_; uint8_t v___x_1490_; 
v___x_1489_ = lean_unsigned_to_nat(1024u);
v___x_1490_ = lean_nat_dec_le(v___x_1489_, v_prec_1430_);
if (v___x_1490_ == 0)
{
lean_object* v___x_1491_; 
v___x_1491_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_1460_ = v___x_1491_;
goto v___jp_1459_;
}
else
{
lean_object* v___x_1492_; 
v___x_1492_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_1460_ = v___x_1492_;
goto v___jp_1459_;
}
}
default: 
{
lean_object* v___x_1493_; uint8_t v___x_1494_; 
v___x_1493_ = lean_unsigned_to_nat(1024u);
v___x_1494_ = lean_nat_dec_le(v___x_1493_, v_prec_1430_);
if (v___x_1494_ == 0)
{
lean_object* v___x_1495_; 
v___x_1495_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_1467_ = v___x_1495_;
goto v___jp_1466_;
}
else
{
lean_object* v___x_1496_; 
v___x_1496_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_1467_ = v___x_1496_;
goto v___jp_1466_;
}
}
}
v___jp_1431_:
{
lean_object* v___x_1433_; lean_object* v___x_1434_; uint8_t v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; 
v___x_1433_ = ((lean_object*)(l_Std_Time_instReprExtendedDayPeriod_repr___closed__1));
lean_inc(v___y_1432_);
v___x_1434_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1434_, 0, v___y_1432_);
lean_ctor_set(v___x_1434_, 1, v___x_1433_);
v___x_1435_ = 0;
v___x_1436_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1436_, 0, v___x_1434_);
lean_ctor_set_uint8(v___x_1436_, sizeof(void*)*1, v___x_1435_);
v___x_1437_ = l_Repr_addAppParen(v___x_1436_, v_prec_1430_);
return v___x_1437_;
}
v___jp_1438_:
{
lean_object* v___x_1440_; lean_object* v___x_1441_; uint8_t v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; 
v___x_1440_ = ((lean_object*)(l_Std_Time_instReprExtendedDayPeriod_repr___closed__3));
lean_inc(v___y_1439_);
v___x_1441_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1441_, 0, v___y_1439_);
lean_ctor_set(v___x_1441_, 1, v___x_1440_);
v___x_1442_ = 0;
v___x_1443_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1443_, 0, v___x_1441_);
lean_ctor_set_uint8(v___x_1443_, sizeof(void*)*1, v___x_1442_);
v___x_1444_ = l_Repr_addAppParen(v___x_1443_, v_prec_1430_);
return v___x_1444_;
}
v___jp_1445_:
{
lean_object* v___x_1447_; lean_object* v___x_1448_; uint8_t v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; 
v___x_1447_ = ((lean_object*)(l_Std_Time_instReprExtendedDayPeriod_repr___closed__5));
lean_inc(v___y_1446_);
v___x_1448_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1448_, 0, v___y_1446_);
lean_ctor_set(v___x_1448_, 1, v___x_1447_);
v___x_1449_ = 0;
v___x_1450_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1450_, 0, v___x_1448_);
lean_ctor_set_uint8(v___x_1450_, sizeof(void*)*1, v___x_1449_);
v___x_1451_ = l_Repr_addAppParen(v___x_1450_, v_prec_1430_);
return v___x_1451_;
}
v___jp_1452_:
{
lean_object* v___x_1454_; lean_object* v___x_1455_; uint8_t v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; 
v___x_1454_ = ((lean_object*)(l_Std_Time_instReprExtendedDayPeriod_repr___closed__7));
lean_inc(v___y_1453_);
v___x_1455_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1455_, 0, v___y_1453_);
lean_ctor_set(v___x_1455_, 1, v___x_1454_);
v___x_1456_ = 0;
v___x_1457_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1457_, 0, v___x_1455_);
lean_ctor_set_uint8(v___x_1457_, sizeof(void*)*1, v___x_1456_);
v___x_1458_ = l_Repr_addAppParen(v___x_1457_, v_prec_1430_);
return v___x_1458_;
}
v___jp_1459_:
{
lean_object* v___x_1461_; lean_object* v___x_1462_; uint8_t v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; 
v___x_1461_ = ((lean_object*)(l_Std_Time_instReprExtendedDayPeriod_repr___closed__9));
lean_inc(v___y_1460_);
v___x_1462_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1462_, 0, v___y_1460_);
lean_ctor_set(v___x_1462_, 1, v___x_1461_);
v___x_1463_ = 0;
v___x_1464_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1464_, 0, v___x_1462_);
lean_ctor_set_uint8(v___x_1464_, sizeof(void*)*1, v___x_1463_);
v___x_1465_ = l_Repr_addAppParen(v___x_1464_, v_prec_1430_);
return v___x_1465_;
}
v___jp_1466_:
{
lean_object* v___x_1468_; lean_object* v___x_1469_; uint8_t v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; 
v___x_1468_ = ((lean_object*)(l_Std_Time_instReprExtendedDayPeriod_repr___closed__11));
lean_inc(v___y_1467_);
v___x_1469_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1469_, 0, v___y_1467_);
lean_ctor_set(v___x_1469_, 1, v___x_1468_);
v___x_1470_ = 0;
v___x_1471_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1471_, 0, v___x_1469_);
lean_ctor_set_uint8(v___x_1471_, sizeof(void*)*1, v___x_1470_);
v___x_1472_ = l_Repr_addAppParen(v___x_1471_, v_prec_1430_);
return v___x_1472_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprExtendedDayPeriod_repr___boxed(lean_object* v_x_1497_, lean_object* v_prec_1498_){
_start:
{
uint8_t v_x_329__boxed_1499_; lean_object* v_res_1500_; 
v_x_329__boxed_1499_ = lean_unbox(v_x_1497_);
v_res_1500_ = l_Std_Time_instReprExtendedDayPeriod_repr(v_x_329__boxed_1499_, v_prec_1498_);
lean_dec(v_prec_1498_);
return v_res_1500_;
}
}
static uint8_t _init_l_Std_Time_instInhabitedExtendedDayPeriod_default(void){
_start:
{
uint8_t v___x_1503_; 
v___x_1503_ = 0;
return v___x_1503_;
}
}
static uint8_t _init_l_Std_Time_instInhabitedExtendedDayPeriod(void){
_start:
{
uint8_t v___x_1504_; 
v___x_1504_ = 0;
return v___x_1504_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_ctorIdx___impl(lean_object* v_x_1505_){
_start:
{
lean_object* v___x_1506_; 
v___x_1506_ = lean_obj_tag_nat(v_x_1505_);
return v___x_1506_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_ctorIdx___impl___boxed(lean_object* v_x_1507_){
_start:
{
lean_object* v_res_1508_; 
v_res_1508_ = l_Std_Time_Modifier_ctorIdx___impl(v_x_1507_);
lean_dec_ref(v_x_1507_);
return v_res_1508_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_ctorElim___redArg(lean_object* v_t_1509_, lean_object* v_k_1510_){
_start:
{
switch(lean_obj_tag(v_t_1509_))
{
case 0:
{
uint8_t v_presentation_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; 
v_presentation_1511_ = lean_ctor_get_uint8(v_t_1509_, 0);
lean_dec_ref_known(v_t_1509_, 0);
v___x_1512_ = lean_box(v_presentation_1511_);
v___x_1513_ = lean_apply_1(v_k_1510_, v___x_1512_);
return v___x_1513_;
}
case 4:
{
lean_object* v_presentation_1514_; lean_object* v___x_1515_; 
v_presentation_1514_ = lean_ctor_get(v_t_1509_, 0);
lean_inc_ref(v_presentation_1514_);
lean_dec_ref_known(v_t_1509_, 1);
v___x_1515_ = lean_apply_1(v_k_1510_, v_presentation_1514_);
return v___x_1515_;
}
case 5:
{
lean_object* v_presentation_1516_; lean_object* v___x_1517_; 
v_presentation_1516_ = lean_ctor_get(v_t_1509_, 0);
lean_inc_ref(v_presentation_1516_);
lean_dec_ref_known(v_t_1509_, 1);
v___x_1517_ = lean_apply_1(v_k_1510_, v_presentation_1516_);
return v___x_1517_;
}
case 7:
{
lean_object* v_presentation_1518_; lean_object* v___x_1519_; 
v_presentation_1518_ = lean_ctor_get(v_t_1509_, 0);
lean_inc_ref(v_presentation_1518_);
lean_dec_ref_known(v_t_1509_, 1);
v___x_1519_ = lean_apply_1(v_k_1510_, v_presentation_1518_);
return v___x_1519_;
}
case 8:
{
lean_object* v_presentation_1520_; lean_object* v___x_1521_; 
v_presentation_1520_ = lean_ctor_get(v_t_1509_, 0);
lean_inc_ref(v_presentation_1520_);
lean_dec_ref_known(v_t_1509_, 1);
v___x_1521_ = lean_apply_1(v_k_1510_, v_presentation_1520_);
return v___x_1521_;
}
case 12:
{
uint8_t v_presentation_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; 
v_presentation_1522_ = lean_ctor_get_uint8(v_t_1509_, 0);
lean_dec_ref_known(v_t_1509_, 0);
v___x_1523_ = lean_box(v_presentation_1522_);
v___x_1524_ = lean_apply_1(v_k_1510_, v___x_1523_);
return v___x_1524_;
}
case 13:
{
lean_object* v_presentation_1525_; lean_object* v___x_1526_; 
v_presentation_1525_ = lean_ctor_get(v_t_1509_, 0);
lean_inc_ref(v_presentation_1525_);
lean_dec_ref_known(v_t_1509_, 1);
v___x_1526_ = lean_apply_1(v_k_1510_, v_presentation_1525_);
return v___x_1526_;
}
case 14:
{
lean_object* v_presentation_1527_; lean_object* v___x_1528_; 
v_presentation_1527_ = lean_ctor_get(v_t_1509_, 0);
lean_inc_ref(v_presentation_1527_);
lean_dec_ref_known(v_t_1509_, 1);
v___x_1528_ = lean_apply_1(v_k_1510_, v_presentation_1527_);
return v___x_1528_;
}
case 16:
{
uint8_t v_presentation_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; 
v_presentation_1529_ = lean_ctor_get_uint8(v_t_1509_, 0);
lean_dec_ref_known(v_t_1509_, 0);
v___x_1530_ = lean_box(v_presentation_1529_);
v___x_1531_ = lean_apply_1(v_k_1510_, v___x_1530_);
return v___x_1531_;
}
case 17:
{
uint8_t v_presentation_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; 
v_presentation_1532_ = lean_ctor_get_uint8(v_t_1509_, 0);
lean_dec_ref_known(v_t_1509_, 0);
v___x_1533_ = lean_box(v_presentation_1532_);
v___x_1534_ = lean_apply_1(v_k_1510_, v___x_1533_);
return v___x_1534_;
}
case 18:
{
uint8_t v_presentation_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; 
v_presentation_1535_ = lean_ctor_get_uint8(v_t_1509_, 0);
lean_dec_ref_known(v_t_1509_, 0);
v___x_1536_ = lean_box(v_presentation_1535_);
v___x_1537_ = lean_apply_1(v_k_1510_, v___x_1536_);
return v___x_1537_;
}
case 29:
{
uint8_t v_presentation_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; 
v_presentation_1538_ = lean_ctor_get_uint8(v_t_1509_, 0);
lean_dec_ref_known(v_t_1509_, 0);
v___x_1539_ = lean_box(v_presentation_1538_);
v___x_1540_ = lean_apply_1(v_k_1510_, v___x_1539_);
return v___x_1540_;
}
case 30:
{
uint8_t v_presentation_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; 
v_presentation_1541_ = lean_ctor_get_uint8(v_t_1509_, 0);
lean_dec_ref_known(v_t_1509_, 0);
v___x_1542_ = lean_box(v_presentation_1541_);
v___x_1543_ = lean_apply_1(v_k_1510_, v___x_1542_);
return v___x_1543_;
}
case 31:
{
uint8_t v_presentation_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; 
v_presentation_1544_ = lean_ctor_get_uint8(v_t_1509_, 0);
lean_dec_ref_known(v_t_1509_, 0);
v___x_1545_ = lean_box(v_presentation_1544_);
v___x_1546_ = lean_apply_1(v_k_1510_, v___x_1545_);
return v___x_1546_;
}
case 32:
{
uint8_t v_presentation_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; 
v_presentation_1547_ = lean_ctor_get_uint8(v_t_1509_, 0);
lean_dec_ref_known(v_t_1509_, 0);
v___x_1548_ = lean_box(v_presentation_1547_);
v___x_1549_ = lean_apply_1(v_k_1510_, v___x_1548_);
return v___x_1549_;
}
case 33:
{
uint8_t v_presentation_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; 
v_presentation_1550_ = lean_ctor_get_uint8(v_t_1509_, 0);
lean_dec_ref_known(v_t_1509_, 0);
v___x_1551_ = lean_box(v_presentation_1550_);
v___x_1552_ = lean_apply_1(v_k_1510_, v___x_1551_);
return v___x_1552_;
}
case 34:
{
uint8_t v_presentation_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; 
v_presentation_1553_ = lean_ctor_get_uint8(v_t_1509_, 0);
lean_dec_ref_known(v_t_1509_, 0);
v___x_1554_ = lean_box(v_presentation_1553_);
v___x_1555_ = lean_apply_1(v_k_1510_, v___x_1554_);
return v___x_1555_;
}
case 35:
{
uint8_t v_presentation_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; 
v_presentation_1556_ = lean_ctor_get_uint8(v_t_1509_, 0);
lean_dec_ref_known(v_t_1509_, 0);
v___x_1557_ = lean_box(v_presentation_1556_);
v___x_1558_ = lean_apply_1(v_k_1510_, v___x_1557_);
return v___x_1558_;
}
default: 
{
lean_object* v_presentation_1559_; lean_object* v___x_1560_; 
v_presentation_1559_ = lean_ctor_get(v_t_1509_, 0);
lean_inc(v_presentation_1559_);
lean_dec_ref(v_t_1509_);
v___x_1560_ = lean_apply_1(v_k_1510_, v_presentation_1559_);
return v___x_1560_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_ctorElim(lean_object* v_motive_1561_, lean_object* v_ctorIdx_1562_, lean_object* v_t_1563_, lean_object* v_h_1564_, lean_object* v_k_1565_){
_start:
{
lean_object* v___x_1566_; 
v___x_1566_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1563_, v_k_1565_);
return v___x_1566_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_ctorElim___boxed(lean_object* v_motive_1567_, lean_object* v_ctorIdx_1568_, lean_object* v_t_1569_, lean_object* v_h_1570_, lean_object* v_k_1571_){
_start:
{
lean_object* v_res_1572_; 
v_res_1572_ = l_Std_Time_Modifier_ctorElim(v_motive_1567_, v_ctorIdx_1568_, v_t_1569_, v_h_1570_, v_k_1571_);
lean_dec(v_ctorIdx_1568_);
return v_res_1572_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_G_elim___redArg(lean_object* v_t_1573_, lean_object* v_G_1574_){
_start:
{
lean_object* v___x_1575_; 
v___x_1575_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1573_, v_G_1574_);
return v___x_1575_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_G_elim(lean_object* v_motive_1576_, lean_object* v_t_1577_, lean_object* v_h_1578_, lean_object* v_G_1579_){
_start:
{
lean_object* v___x_1580_; 
v___x_1580_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1577_, v_G_1579_);
return v___x_1580_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_u_elim___redArg(lean_object* v_t_1581_, lean_object* v_u_1582_){
_start:
{
lean_object* v___x_1583_; 
v___x_1583_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1581_, v_u_1582_);
return v___x_1583_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_u_elim(lean_object* v_motive_1584_, lean_object* v_t_1585_, lean_object* v_h_1586_, lean_object* v_u_1587_){
_start:
{
lean_object* v___x_1588_; 
v___x_1588_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1585_, v_u_1587_);
return v___x_1588_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_y_elim___redArg(lean_object* v_t_1589_, lean_object* v_y_1590_){
_start:
{
lean_object* v___x_1591_; 
v___x_1591_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1589_, v_y_1590_);
return v___x_1591_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_y_elim(lean_object* v_motive_1592_, lean_object* v_t_1593_, lean_object* v_h_1594_, lean_object* v_y_1595_){
_start:
{
lean_object* v___x_1596_; 
v___x_1596_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1593_, v_y_1595_);
return v___x_1596_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_D_elim___redArg(lean_object* v_t_1597_, lean_object* v_D_1598_){
_start:
{
lean_object* v___x_1599_; 
v___x_1599_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1597_, v_D_1598_);
return v___x_1599_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_D_elim(lean_object* v_motive_1600_, lean_object* v_t_1601_, lean_object* v_h_1602_, lean_object* v_D_1603_){
_start:
{
lean_object* v___x_1604_; 
v___x_1604_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1601_, v_D_1603_);
return v___x_1604_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_M_elim___redArg(lean_object* v_t_1605_, lean_object* v_M_1606_){
_start:
{
lean_object* v___x_1607_; 
v___x_1607_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1605_, v_M_1606_);
return v___x_1607_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_M_elim(lean_object* v_motive_1608_, lean_object* v_t_1609_, lean_object* v_h_1610_, lean_object* v_M_1611_){
_start:
{
lean_object* v___x_1612_; 
v___x_1612_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1609_, v_M_1611_);
return v___x_1612_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_L_elim___redArg(lean_object* v_t_1613_, lean_object* v_L_1614_){
_start:
{
lean_object* v___x_1615_; 
v___x_1615_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1613_, v_L_1614_);
return v___x_1615_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_L_elim(lean_object* v_motive_1616_, lean_object* v_t_1617_, lean_object* v_h_1618_, lean_object* v_L_1619_){
_start:
{
lean_object* v___x_1620_; 
v___x_1620_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1617_, v_L_1619_);
return v___x_1620_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_d_elim___redArg(lean_object* v_t_1621_, lean_object* v_d_1622_){
_start:
{
lean_object* v___x_1623_; 
v___x_1623_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1621_, v_d_1622_);
return v___x_1623_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_d_elim(lean_object* v_motive_1624_, lean_object* v_t_1625_, lean_object* v_h_1626_, lean_object* v_d_1627_){
_start:
{
lean_object* v___x_1628_; 
v___x_1628_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1625_, v_d_1627_);
return v___x_1628_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_Q_elim___redArg(lean_object* v_t_1629_, lean_object* v_Q_1630_){
_start:
{
lean_object* v___x_1631_; 
v___x_1631_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1629_, v_Q_1630_);
return v___x_1631_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_Q_elim(lean_object* v_motive_1632_, lean_object* v_t_1633_, lean_object* v_h_1634_, lean_object* v_Q_1635_){
_start:
{
lean_object* v___x_1636_; 
v___x_1636_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1633_, v_Q_1635_);
return v___x_1636_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_q_elim___redArg(lean_object* v_t_1637_, lean_object* v_q_1638_){
_start:
{
lean_object* v___x_1639_; 
v___x_1639_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1637_, v_q_1638_);
return v___x_1639_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_q_elim(lean_object* v_motive_1640_, lean_object* v_t_1641_, lean_object* v_h_1642_, lean_object* v_q_1643_){
_start:
{
lean_object* v___x_1644_; 
v___x_1644_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1641_, v_q_1643_);
return v___x_1644_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_Y_elim___redArg(lean_object* v_t_1645_, lean_object* v_Y_1646_){
_start:
{
lean_object* v___x_1647_; 
v___x_1647_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1645_, v_Y_1646_);
return v___x_1647_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_Y_elim(lean_object* v_motive_1648_, lean_object* v_t_1649_, lean_object* v_h_1650_, lean_object* v_Y_1651_){
_start:
{
lean_object* v___x_1652_; 
v___x_1652_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1649_, v_Y_1651_);
return v___x_1652_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_w_elim___redArg(lean_object* v_t_1653_, lean_object* v_w_1654_){
_start:
{
lean_object* v___x_1655_; 
v___x_1655_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1653_, v_w_1654_);
return v___x_1655_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_w_elim(lean_object* v_motive_1656_, lean_object* v_t_1657_, lean_object* v_h_1658_, lean_object* v_w_1659_){
_start:
{
lean_object* v___x_1660_; 
v___x_1660_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1657_, v_w_1659_);
return v___x_1660_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_W_elim___redArg(lean_object* v_t_1661_, lean_object* v_W_1662_){
_start:
{
lean_object* v___x_1663_; 
v___x_1663_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1661_, v_W_1662_);
return v___x_1663_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_W_elim(lean_object* v_motive_1664_, lean_object* v_t_1665_, lean_object* v_h_1666_, lean_object* v_W_1667_){
_start:
{
lean_object* v___x_1668_; 
v___x_1668_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1665_, v_W_1667_);
return v___x_1668_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_E_elim___redArg(lean_object* v_t_1669_, lean_object* v_E_1670_){
_start:
{
lean_object* v___x_1671_; 
v___x_1671_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1669_, v_E_1670_);
return v___x_1671_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_E_elim(lean_object* v_motive_1672_, lean_object* v_t_1673_, lean_object* v_h_1674_, lean_object* v_E_1675_){
_start:
{
lean_object* v___x_1676_; 
v___x_1676_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1673_, v_E_1675_);
return v___x_1676_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_e_elim___redArg(lean_object* v_t_1677_, lean_object* v_e_1678_){
_start:
{
lean_object* v___x_1679_; 
v___x_1679_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1677_, v_e_1678_);
return v___x_1679_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_e_elim(lean_object* v_motive_1680_, lean_object* v_t_1681_, lean_object* v_h_1682_, lean_object* v_e_1683_){
_start:
{
lean_object* v___x_1684_; 
v___x_1684_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1681_, v_e_1683_);
return v___x_1684_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_c_elim___redArg(lean_object* v_t_1685_, lean_object* v_c_1686_){
_start:
{
lean_object* v___x_1687_; 
v___x_1687_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1685_, v_c_1686_);
return v___x_1687_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_c_elim(lean_object* v_motive_1688_, lean_object* v_t_1689_, lean_object* v_h_1690_, lean_object* v_c_1691_){
_start:
{
lean_object* v___x_1692_; 
v___x_1692_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1689_, v_c_1691_);
return v___x_1692_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_F_elim___redArg(lean_object* v_t_1693_, lean_object* v_F_1694_){
_start:
{
lean_object* v___x_1695_; 
v___x_1695_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1693_, v_F_1694_);
return v___x_1695_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_F_elim(lean_object* v_motive_1696_, lean_object* v_t_1697_, lean_object* v_h_1698_, lean_object* v_F_1699_){
_start:
{
lean_object* v___x_1700_; 
v___x_1700_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1697_, v_F_1699_);
return v___x_1700_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_a_elim___redArg(lean_object* v_t_1701_, lean_object* v_a_1702_){
_start:
{
lean_object* v___x_1703_; 
v___x_1703_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1701_, v_a_1702_);
return v___x_1703_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_a_elim(lean_object* v_motive_1704_, lean_object* v_t_1705_, lean_object* v_h_1706_, lean_object* v_a_1707_){
_start:
{
lean_object* v___x_1708_; 
v___x_1708_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1705_, v_a_1707_);
return v___x_1708_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_b_elim___redArg(lean_object* v_t_1709_, lean_object* v_b_1710_){
_start:
{
lean_object* v___x_1711_; 
v___x_1711_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1709_, v_b_1710_);
return v___x_1711_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_b_elim(lean_object* v_motive_1712_, lean_object* v_t_1713_, lean_object* v_h_1714_, lean_object* v_b_1715_){
_start:
{
lean_object* v___x_1716_; 
v___x_1716_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1713_, v_b_1715_);
return v___x_1716_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_B_elim___redArg(lean_object* v_t_1717_, lean_object* v_B_1718_){
_start:
{
lean_object* v___x_1719_; 
v___x_1719_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1717_, v_B_1718_);
return v___x_1719_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_B_elim(lean_object* v_motive_1720_, lean_object* v_t_1721_, lean_object* v_h_1722_, lean_object* v_B_1723_){
_start:
{
lean_object* v___x_1724_; 
v___x_1724_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1721_, v_B_1723_);
return v___x_1724_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_h_elim___redArg(lean_object* v_t_1725_, lean_object* v_h_1726_){
_start:
{
lean_object* v___x_1727_; 
v___x_1727_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1725_, v_h_1726_);
return v___x_1727_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_h_elim(lean_object* v_motive_1728_, lean_object* v_t_1729_, lean_object* v_h_1730_, lean_object* v_h_1731_){
_start:
{
lean_object* v___x_1732_; 
v___x_1732_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1729_, v_h_1731_);
return v___x_1732_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_K_elim___redArg(lean_object* v_t_1733_, lean_object* v_K_1734_){
_start:
{
lean_object* v___x_1735_; 
v___x_1735_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1733_, v_K_1734_);
return v___x_1735_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_K_elim(lean_object* v_motive_1736_, lean_object* v_t_1737_, lean_object* v_h_1738_, lean_object* v_K_1739_){
_start:
{
lean_object* v___x_1740_; 
v___x_1740_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1737_, v_K_1739_);
return v___x_1740_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_k_elim___redArg(lean_object* v_t_1741_, lean_object* v_k_1742_){
_start:
{
lean_object* v___x_1743_; 
v___x_1743_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1741_, v_k_1742_);
return v___x_1743_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_k_elim(lean_object* v_motive_1744_, lean_object* v_t_1745_, lean_object* v_h_1746_, lean_object* v_k_1747_){
_start:
{
lean_object* v___x_1748_; 
v___x_1748_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1745_, v_k_1747_);
return v___x_1748_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_H_elim___redArg(lean_object* v_t_1749_, lean_object* v_H_1750_){
_start:
{
lean_object* v___x_1751_; 
v___x_1751_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1749_, v_H_1750_);
return v___x_1751_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_H_elim(lean_object* v_motive_1752_, lean_object* v_t_1753_, lean_object* v_h_1754_, lean_object* v_H_1755_){
_start:
{
lean_object* v___x_1756_; 
v___x_1756_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1753_, v_H_1755_);
return v___x_1756_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_m_elim___redArg(lean_object* v_t_1757_, lean_object* v_m_1758_){
_start:
{
lean_object* v___x_1759_; 
v___x_1759_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1757_, v_m_1758_);
return v___x_1759_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_m_elim(lean_object* v_motive_1760_, lean_object* v_t_1761_, lean_object* v_h_1762_, lean_object* v_m_1763_){
_start:
{
lean_object* v___x_1764_; 
v___x_1764_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1761_, v_m_1763_);
return v___x_1764_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_s_elim___redArg(lean_object* v_t_1765_, lean_object* v_s_1766_){
_start:
{
lean_object* v___x_1767_; 
v___x_1767_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1765_, v_s_1766_);
return v___x_1767_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_s_elim(lean_object* v_motive_1768_, lean_object* v_t_1769_, lean_object* v_h_1770_, lean_object* v_s_1771_){
_start:
{
lean_object* v___x_1772_; 
v___x_1772_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1769_, v_s_1771_);
return v___x_1772_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_S_elim___redArg(lean_object* v_t_1773_, lean_object* v_S_1774_){
_start:
{
lean_object* v___x_1775_; 
v___x_1775_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1773_, v_S_1774_);
return v___x_1775_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_S_elim(lean_object* v_motive_1776_, lean_object* v_t_1777_, lean_object* v_h_1778_, lean_object* v_S_1779_){
_start:
{
lean_object* v___x_1780_; 
v___x_1780_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1777_, v_S_1779_);
return v___x_1780_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_A_elim___redArg(lean_object* v_t_1781_, lean_object* v_A_1782_){
_start:
{
lean_object* v___x_1783_; 
v___x_1783_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1781_, v_A_1782_);
return v___x_1783_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_A_elim(lean_object* v_motive_1784_, lean_object* v_t_1785_, lean_object* v_h_1786_, lean_object* v_A_1787_){
_start:
{
lean_object* v___x_1788_; 
v___x_1788_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1785_, v_A_1787_);
return v___x_1788_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_n_elim___redArg(lean_object* v_t_1789_, lean_object* v_n_1790_){
_start:
{
lean_object* v___x_1791_; 
v___x_1791_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1789_, v_n_1790_);
return v___x_1791_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_n_elim(lean_object* v_motive_1792_, lean_object* v_t_1793_, lean_object* v_h_1794_, lean_object* v_n_1795_){
_start:
{
lean_object* v___x_1796_; 
v___x_1796_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1793_, v_n_1795_);
return v___x_1796_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_N_elim___redArg(lean_object* v_t_1797_, lean_object* v_N_1798_){
_start:
{
lean_object* v___x_1799_; 
v___x_1799_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1797_, v_N_1798_);
return v___x_1799_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_N_elim(lean_object* v_motive_1800_, lean_object* v_t_1801_, lean_object* v_h_1802_, lean_object* v_N_1803_){
_start:
{
lean_object* v___x_1804_; 
v___x_1804_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1801_, v_N_1803_);
return v___x_1804_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_V_elim___redArg(lean_object* v_t_1805_, lean_object* v_V_1806_){
_start:
{
lean_object* v___x_1807_; 
v___x_1807_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1805_, v_V_1806_);
return v___x_1807_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_V_elim(lean_object* v_motive_1808_, lean_object* v_t_1809_, lean_object* v_h_1810_, lean_object* v_V_1811_){
_start:
{
lean_object* v___x_1812_; 
v___x_1812_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1809_, v_V_1811_);
return v___x_1812_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_z_elim___redArg(lean_object* v_t_1813_, lean_object* v_z_1814_){
_start:
{
lean_object* v___x_1815_; 
v___x_1815_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1813_, v_z_1814_);
return v___x_1815_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_z_elim(lean_object* v_motive_1816_, lean_object* v_t_1817_, lean_object* v_h_1818_, lean_object* v_z_1819_){
_start:
{
lean_object* v___x_1820_; 
v___x_1820_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1817_, v_z_1819_);
return v___x_1820_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_v_elim___redArg(lean_object* v_t_1821_, lean_object* v_v_1822_){
_start:
{
lean_object* v___x_1823_; 
v___x_1823_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1821_, v_v_1822_);
return v___x_1823_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_v_elim(lean_object* v_motive_1824_, lean_object* v_t_1825_, lean_object* v_h_1826_, lean_object* v_v_1827_){
_start:
{
lean_object* v___x_1828_; 
v___x_1828_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1825_, v_v_1827_);
return v___x_1828_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_O_elim___redArg(lean_object* v_t_1829_, lean_object* v_O_1830_){
_start:
{
lean_object* v___x_1831_; 
v___x_1831_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1829_, v_O_1830_);
return v___x_1831_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_O_elim(lean_object* v_motive_1832_, lean_object* v_t_1833_, lean_object* v_h_1834_, lean_object* v_O_1835_){
_start:
{
lean_object* v___x_1836_; 
v___x_1836_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1833_, v_O_1835_);
return v___x_1836_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_X_elim___redArg(lean_object* v_t_1837_, lean_object* v_X_1838_){
_start:
{
lean_object* v___x_1839_; 
v___x_1839_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1837_, v_X_1838_);
return v___x_1839_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_X_elim(lean_object* v_motive_1840_, lean_object* v_t_1841_, lean_object* v_h_1842_, lean_object* v_X_1843_){
_start:
{
lean_object* v___x_1844_; 
v___x_1844_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1841_, v_X_1843_);
return v___x_1844_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_x_elim___redArg(lean_object* v_t_1845_, lean_object* v_x_1846_){
_start:
{
lean_object* v___x_1847_; 
v___x_1847_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1845_, v_x_1846_);
return v___x_1847_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_x_elim(lean_object* v_motive_1848_, lean_object* v_t_1849_, lean_object* v_h_1850_, lean_object* v_x_1851_){
_start:
{
lean_object* v___x_1852_; 
v___x_1852_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1849_, v_x_1851_);
return v___x_1852_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_Z_elim___redArg(lean_object* v_t_1853_, lean_object* v_Z_1854_){
_start:
{
lean_object* v___x_1855_; 
v___x_1855_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1853_, v_Z_1854_);
return v___x_1855_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Modifier_Z_elim(lean_object* v_motive_1856_, lean_object* v_t_1857_, lean_object* v_h_1858_, lean_object* v_Z_1859_){
_start:
{
lean_object* v___x_1860_; 
v___x_1860_ = l_Std_Time_Modifier_ctorElim___redArg(v_t_1857_, v_Z_1859_);
return v___x_1860_;
}
}
LEAN_EXPORT lean_object* l_Sum_repr___at___00Std_Time_instReprModifier_repr_spec__0(lean_object* v_x_1867_, lean_object* v_x_1868_){
_start:
{
if (lean_obj_tag(v_x_1867_) == 0)
{
lean_object* v_val_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; 
v_val_1869_ = lean_ctor_get(v_x_1867_, 0);
v___x_1870_ = ((lean_object*)(l_Sum_repr___at___00Std_Time_instReprModifier_repr_spec__0___closed__1));
v___x_1871_ = l_Std_Time_instReprNumber_repr___redArg(v_val_1869_);
v___x_1872_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1872_, 0, v___x_1870_);
lean_ctor_set(v___x_1872_, 1, v___x_1871_);
v___x_1873_ = l_Repr_addAppParen(v___x_1872_, v_x_1868_);
return v___x_1873_;
}
else
{
lean_object* v_val_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; uint8_t v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; 
v_val_1874_ = lean_ctor_get(v_x_1867_, 0);
v___x_1875_ = ((lean_object*)(l_Sum_repr___at___00Std_Time_instReprModifier_repr_spec__0___closed__3));
v___x_1876_ = lean_unsigned_to_nat(1024u);
v___x_1877_ = lean_unbox(v_val_1874_);
v___x_1878_ = l_Std_Time_instReprText_repr(v___x_1877_, v___x_1876_);
v___x_1879_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1879_, 0, v___x_1875_);
lean_ctor_set(v___x_1879_, 1, v___x_1878_);
v___x_1880_ = l_Repr_addAppParen(v___x_1879_, v_x_1868_);
return v___x_1880_;
}
}
}
LEAN_EXPORT lean_object* l_Sum_repr___at___00Std_Time_instReprModifier_repr_spec__0___boxed(lean_object* v_x_1881_, lean_object* v_x_1882_){
_start:
{
lean_object* v_res_1883_; 
v_res_1883_ = l_Sum_repr___at___00Std_Time_instReprModifier_repr_spec__0(v_x_1881_, v_x_1882_);
lean_dec(v_x_1882_);
lean_dec_ref(v_x_1881_);
return v_res_1883_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprModifier_repr(lean_object* v_x_2100_, lean_object* v_prec_2101_){
_start:
{
switch(lean_obj_tag(v_x_2100_))
{
case 0:
{
uint8_t v_presentation_2102_; lean_object* v___y_2104_; lean_object* v___x_2113_; uint8_t v___x_2114_; 
v_presentation_2102_ = lean_ctor_get_uint8(v_x_2100_, 0);
lean_dec_ref_known(v_x_2100_, 0);
v___x_2113_ = lean_unsigned_to_nat(1024u);
v___x_2114_ = lean_nat_dec_le(v___x_2113_, v_prec_2101_);
if (v___x_2114_ == 0)
{
lean_object* v___x_2115_; 
v___x_2115_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2104_ = v___x_2115_;
goto v___jp_2103_;
}
else
{
lean_object* v___x_2116_; 
v___x_2116_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2104_ = v___x_2116_;
goto v___jp_2103_;
}
v___jp_2103_:
{
lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; uint8_t v___x_2110_; lean_object* v___x_2111_; lean_object* v___x_2112_; 
v___x_2105_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__2));
v___x_2106_ = lean_unsigned_to_nat(1024u);
v___x_2107_ = l_Std_Time_instReprText_repr(v_presentation_2102_, v___x_2106_);
v___x_2108_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2108_, 0, v___x_2105_);
lean_ctor_set(v___x_2108_, 1, v___x_2107_);
lean_inc(v___y_2104_);
v___x_2109_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2109_, 0, v___y_2104_);
lean_ctor_set(v___x_2109_, 1, v___x_2108_);
v___x_2110_ = 0;
v___x_2111_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2111_, 0, v___x_2109_);
lean_ctor_set_uint8(v___x_2111_, sizeof(void*)*1, v___x_2110_);
v___x_2112_ = l_Repr_addAppParen(v___x_2111_, v_prec_2101_);
return v___x_2112_;
}
}
case 1:
{
lean_object* v_presentation_2117_; lean_object* v___y_2119_; lean_object* v___x_2128_; uint8_t v___x_2129_; 
v_presentation_2117_ = lean_ctor_get(v_x_2100_, 0);
lean_inc(v_presentation_2117_);
lean_dec_ref_known(v_x_2100_, 1);
v___x_2128_ = lean_unsigned_to_nat(1024u);
v___x_2129_ = lean_nat_dec_le(v___x_2128_, v_prec_2101_);
if (v___x_2129_ == 0)
{
lean_object* v___x_2130_; 
v___x_2130_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2119_ = v___x_2130_;
goto v___jp_2118_;
}
else
{
lean_object* v___x_2131_; 
v___x_2131_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2119_ = v___x_2131_;
goto v___jp_2118_;
}
v___jp_2118_:
{
lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; uint8_t v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; 
v___x_2120_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__5));
v___x_2121_ = lean_unsigned_to_nat(1024u);
v___x_2122_ = l_Std_Time_instReprYear_repr(v_presentation_2117_, v___x_2121_);
v___x_2123_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2123_, 0, v___x_2120_);
lean_ctor_set(v___x_2123_, 1, v___x_2122_);
lean_inc(v___y_2119_);
v___x_2124_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2124_, 0, v___y_2119_);
lean_ctor_set(v___x_2124_, 1, v___x_2123_);
v___x_2125_ = 0;
v___x_2126_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2126_, 0, v___x_2124_);
lean_ctor_set_uint8(v___x_2126_, sizeof(void*)*1, v___x_2125_);
v___x_2127_ = l_Repr_addAppParen(v___x_2126_, v_prec_2101_);
return v___x_2127_;
}
}
case 2:
{
lean_object* v_presentation_2132_; lean_object* v___y_2134_; lean_object* v___x_2143_; uint8_t v___x_2144_; 
v_presentation_2132_ = lean_ctor_get(v_x_2100_, 0);
lean_inc(v_presentation_2132_);
lean_dec_ref_known(v_x_2100_, 1);
v___x_2143_ = lean_unsigned_to_nat(1024u);
v___x_2144_ = lean_nat_dec_le(v___x_2143_, v_prec_2101_);
if (v___x_2144_ == 0)
{
lean_object* v___x_2145_; 
v___x_2145_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2134_ = v___x_2145_;
goto v___jp_2133_;
}
else
{
lean_object* v___x_2146_; 
v___x_2146_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2134_ = v___x_2146_;
goto v___jp_2133_;
}
v___jp_2133_:
{
lean_object* v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; uint8_t v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; 
v___x_2135_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__8));
v___x_2136_ = lean_unsigned_to_nat(1024u);
v___x_2137_ = l_Std_Time_instReprYear_repr(v_presentation_2132_, v___x_2136_);
v___x_2138_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2138_, 0, v___x_2135_);
lean_ctor_set(v___x_2138_, 1, v___x_2137_);
lean_inc(v___y_2134_);
v___x_2139_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2139_, 0, v___y_2134_);
lean_ctor_set(v___x_2139_, 1, v___x_2138_);
v___x_2140_ = 0;
v___x_2141_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2141_, 0, v___x_2139_);
lean_ctor_set_uint8(v___x_2141_, sizeof(void*)*1, v___x_2140_);
v___x_2142_ = l_Repr_addAppParen(v___x_2141_, v_prec_2101_);
return v___x_2142_;
}
}
case 3:
{
lean_object* v_presentation_2147_; lean_object* v___y_2149_; lean_object* v___x_2157_; uint8_t v___x_2158_; 
v_presentation_2147_ = lean_ctor_get(v_x_2100_, 0);
lean_inc(v_presentation_2147_);
lean_dec_ref_known(v_x_2100_, 1);
v___x_2157_ = lean_unsigned_to_nat(1024u);
v___x_2158_ = lean_nat_dec_le(v___x_2157_, v_prec_2101_);
if (v___x_2158_ == 0)
{
lean_object* v___x_2159_; 
v___x_2159_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2149_ = v___x_2159_;
goto v___jp_2148_;
}
else
{
lean_object* v___x_2160_; 
v___x_2160_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2149_ = v___x_2160_;
goto v___jp_2148_;
}
v___jp_2148_:
{
lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; uint8_t v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; 
v___x_2150_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__11));
v___x_2151_ = l_Std_Time_instReprNumber_repr___redArg(v_presentation_2147_);
lean_dec(v_presentation_2147_);
v___x_2152_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2152_, 0, v___x_2150_);
lean_ctor_set(v___x_2152_, 1, v___x_2151_);
lean_inc(v___y_2149_);
v___x_2153_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2153_, 0, v___y_2149_);
lean_ctor_set(v___x_2153_, 1, v___x_2152_);
v___x_2154_ = 0;
v___x_2155_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2155_, 0, v___x_2153_);
lean_ctor_set_uint8(v___x_2155_, sizeof(void*)*1, v___x_2154_);
v___x_2156_ = l_Repr_addAppParen(v___x_2155_, v_prec_2101_);
return v___x_2156_;
}
}
case 4:
{
lean_object* v_presentation_2161_; lean_object* v___y_2163_; lean_object* v___x_2172_; uint8_t v___x_2173_; 
v_presentation_2161_ = lean_ctor_get(v_x_2100_, 0);
lean_inc_ref(v_presentation_2161_);
lean_dec_ref_known(v_x_2100_, 1);
v___x_2172_ = lean_unsigned_to_nat(1024u);
v___x_2173_ = lean_nat_dec_le(v___x_2172_, v_prec_2101_);
if (v___x_2173_ == 0)
{
lean_object* v___x_2174_; 
v___x_2174_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2163_ = v___x_2174_;
goto v___jp_2162_;
}
else
{
lean_object* v___x_2175_; 
v___x_2175_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2163_ = v___x_2175_;
goto v___jp_2162_;
}
v___jp_2162_:
{
lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; uint8_t v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; 
v___x_2164_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__14));
v___x_2165_ = lean_unsigned_to_nat(1024u);
v___x_2166_ = l_Sum_repr___at___00Std_Time_instReprModifier_repr_spec__0(v_presentation_2161_, v___x_2165_);
lean_dec_ref(v_presentation_2161_);
v___x_2167_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2167_, 0, v___x_2164_);
lean_ctor_set(v___x_2167_, 1, v___x_2166_);
lean_inc(v___y_2163_);
v___x_2168_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2168_, 0, v___y_2163_);
lean_ctor_set(v___x_2168_, 1, v___x_2167_);
v___x_2169_ = 0;
v___x_2170_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2170_, 0, v___x_2168_);
lean_ctor_set_uint8(v___x_2170_, sizeof(void*)*1, v___x_2169_);
v___x_2171_ = l_Repr_addAppParen(v___x_2170_, v_prec_2101_);
return v___x_2171_;
}
}
case 5:
{
lean_object* v_presentation_2176_; lean_object* v___y_2178_; lean_object* v___x_2187_; uint8_t v___x_2188_; 
v_presentation_2176_ = lean_ctor_get(v_x_2100_, 0);
lean_inc_ref(v_presentation_2176_);
lean_dec_ref_known(v_x_2100_, 1);
v___x_2187_ = lean_unsigned_to_nat(1024u);
v___x_2188_ = lean_nat_dec_le(v___x_2187_, v_prec_2101_);
if (v___x_2188_ == 0)
{
lean_object* v___x_2189_; 
v___x_2189_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2178_ = v___x_2189_;
goto v___jp_2177_;
}
else
{
lean_object* v___x_2190_; 
v___x_2190_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2178_ = v___x_2190_;
goto v___jp_2177_;
}
v___jp_2177_:
{
lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; uint8_t v___x_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; 
v___x_2179_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__17));
v___x_2180_ = lean_unsigned_to_nat(1024u);
v___x_2181_ = l_Sum_repr___at___00Std_Time_instReprModifier_repr_spec__0(v_presentation_2176_, v___x_2180_);
lean_dec_ref(v_presentation_2176_);
v___x_2182_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2182_, 0, v___x_2179_);
lean_ctor_set(v___x_2182_, 1, v___x_2181_);
lean_inc(v___y_2178_);
v___x_2183_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2183_, 0, v___y_2178_);
lean_ctor_set(v___x_2183_, 1, v___x_2182_);
v___x_2184_ = 0;
v___x_2185_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2185_, 0, v___x_2183_);
lean_ctor_set_uint8(v___x_2185_, sizeof(void*)*1, v___x_2184_);
v___x_2186_ = l_Repr_addAppParen(v___x_2185_, v_prec_2101_);
return v___x_2186_;
}
}
case 6:
{
lean_object* v_presentation_2191_; lean_object* v___y_2193_; lean_object* v___x_2201_; uint8_t v___x_2202_; 
v_presentation_2191_ = lean_ctor_get(v_x_2100_, 0);
lean_inc(v_presentation_2191_);
lean_dec_ref_known(v_x_2100_, 1);
v___x_2201_ = lean_unsigned_to_nat(1024u);
v___x_2202_ = lean_nat_dec_le(v___x_2201_, v_prec_2101_);
if (v___x_2202_ == 0)
{
lean_object* v___x_2203_; 
v___x_2203_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2193_ = v___x_2203_;
goto v___jp_2192_;
}
else
{
lean_object* v___x_2204_; 
v___x_2204_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2193_ = v___x_2204_;
goto v___jp_2192_;
}
v___jp_2192_:
{
lean_object* v___x_2194_; lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; uint8_t v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; 
v___x_2194_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__20));
v___x_2195_ = l_Std_Time_instReprNumber_repr___redArg(v_presentation_2191_);
lean_dec(v_presentation_2191_);
v___x_2196_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2196_, 0, v___x_2194_);
lean_ctor_set(v___x_2196_, 1, v___x_2195_);
lean_inc(v___y_2193_);
v___x_2197_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2197_, 0, v___y_2193_);
lean_ctor_set(v___x_2197_, 1, v___x_2196_);
v___x_2198_ = 0;
v___x_2199_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2199_, 0, v___x_2197_);
lean_ctor_set_uint8(v___x_2199_, sizeof(void*)*1, v___x_2198_);
v___x_2200_ = l_Repr_addAppParen(v___x_2199_, v_prec_2101_);
return v___x_2200_;
}
}
case 7:
{
lean_object* v_presentation_2205_; lean_object* v___y_2207_; lean_object* v___x_2216_; uint8_t v___x_2217_; 
v_presentation_2205_ = lean_ctor_get(v_x_2100_, 0);
lean_inc_ref(v_presentation_2205_);
lean_dec_ref_known(v_x_2100_, 1);
v___x_2216_ = lean_unsigned_to_nat(1024u);
v___x_2217_ = lean_nat_dec_le(v___x_2216_, v_prec_2101_);
if (v___x_2217_ == 0)
{
lean_object* v___x_2218_; 
v___x_2218_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2207_ = v___x_2218_;
goto v___jp_2206_;
}
else
{
lean_object* v___x_2219_; 
v___x_2219_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2207_ = v___x_2219_;
goto v___jp_2206_;
}
v___jp_2206_:
{
lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; uint8_t v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; 
v___x_2208_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__23));
v___x_2209_ = lean_unsigned_to_nat(1024u);
v___x_2210_ = l_Sum_repr___at___00Std_Time_instReprModifier_repr_spec__0(v_presentation_2205_, v___x_2209_);
lean_dec_ref(v_presentation_2205_);
v___x_2211_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2211_, 0, v___x_2208_);
lean_ctor_set(v___x_2211_, 1, v___x_2210_);
lean_inc(v___y_2207_);
v___x_2212_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2212_, 0, v___y_2207_);
lean_ctor_set(v___x_2212_, 1, v___x_2211_);
v___x_2213_ = 0;
v___x_2214_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2214_, 0, v___x_2212_);
lean_ctor_set_uint8(v___x_2214_, sizeof(void*)*1, v___x_2213_);
v___x_2215_ = l_Repr_addAppParen(v___x_2214_, v_prec_2101_);
return v___x_2215_;
}
}
case 8:
{
lean_object* v_presentation_2220_; lean_object* v___y_2222_; lean_object* v___x_2231_; uint8_t v___x_2232_; 
v_presentation_2220_ = lean_ctor_get(v_x_2100_, 0);
lean_inc_ref(v_presentation_2220_);
lean_dec_ref_known(v_x_2100_, 1);
v___x_2231_ = lean_unsigned_to_nat(1024u);
v___x_2232_ = lean_nat_dec_le(v___x_2231_, v_prec_2101_);
if (v___x_2232_ == 0)
{
lean_object* v___x_2233_; 
v___x_2233_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2222_ = v___x_2233_;
goto v___jp_2221_;
}
else
{
lean_object* v___x_2234_; 
v___x_2234_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2222_ = v___x_2234_;
goto v___jp_2221_;
}
v___jp_2221_:
{
lean_object* v___x_2223_; lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; uint8_t v___x_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; 
v___x_2223_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__26));
v___x_2224_ = lean_unsigned_to_nat(1024u);
v___x_2225_ = l_Sum_repr___at___00Std_Time_instReprModifier_repr_spec__0(v_presentation_2220_, v___x_2224_);
lean_dec_ref(v_presentation_2220_);
v___x_2226_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2226_, 0, v___x_2223_);
lean_ctor_set(v___x_2226_, 1, v___x_2225_);
lean_inc(v___y_2222_);
v___x_2227_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2227_, 0, v___y_2222_);
lean_ctor_set(v___x_2227_, 1, v___x_2226_);
v___x_2228_ = 0;
v___x_2229_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2229_, 0, v___x_2227_);
lean_ctor_set_uint8(v___x_2229_, sizeof(void*)*1, v___x_2228_);
v___x_2230_ = l_Repr_addAppParen(v___x_2229_, v_prec_2101_);
return v___x_2230_;
}
}
case 9:
{
lean_object* v_presentation_2235_; lean_object* v___y_2237_; lean_object* v___x_2246_; uint8_t v___x_2247_; 
v_presentation_2235_ = lean_ctor_get(v_x_2100_, 0);
lean_inc(v_presentation_2235_);
lean_dec_ref_known(v_x_2100_, 1);
v___x_2246_ = lean_unsigned_to_nat(1024u);
v___x_2247_ = lean_nat_dec_le(v___x_2246_, v_prec_2101_);
if (v___x_2247_ == 0)
{
lean_object* v___x_2248_; 
v___x_2248_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2237_ = v___x_2248_;
goto v___jp_2236_;
}
else
{
lean_object* v___x_2249_; 
v___x_2249_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2237_ = v___x_2249_;
goto v___jp_2236_;
}
v___jp_2236_:
{
lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; lean_object* v___x_2242_; uint8_t v___x_2243_; lean_object* v___x_2244_; lean_object* v___x_2245_; 
v___x_2238_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__29));
v___x_2239_ = lean_unsigned_to_nat(1024u);
v___x_2240_ = l_Std_Time_instReprYear_repr(v_presentation_2235_, v___x_2239_);
v___x_2241_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2241_, 0, v___x_2238_);
lean_ctor_set(v___x_2241_, 1, v___x_2240_);
lean_inc(v___y_2237_);
v___x_2242_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2242_, 0, v___y_2237_);
lean_ctor_set(v___x_2242_, 1, v___x_2241_);
v___x_2243_ = 0;
v___x_2244_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2244_, 0, v___x_2242_);
lean_ctor_set_uint8(v___x_2244_, sizeof(void*)*1, v___x_2243_);
v___x_2245_ = l_Repr_addAppParen(v___x_2244_, v_prec_2101_);
return v___x_2245_;
}
}
case 10:
{
lean_object* v_presentation_2250_; lean_object* v___y_2252_; lean_object* v___x_2260_; uint8_t v___x_2261_; 
v_presentation_2250_ = lean_ctor_get(v_x_2100_, 0);
lean_inc(v_presentation_2250_);
lean_dec_ref_known(v_x_2100_, 1);
v___x_2260_ = lean_unsigned_to_nat(1024u);
v___x_2261_ = lean_nat_dec_le(v___x_2260_, v_prec_2101_);
if (v___x_2261_ == 0)
{
lean_object* v___x_2262_; 
v___x_2262_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2252_ = v___x_2262_;
goto v___jp_2251_;
}
else
{
lean_object* v___x_2263_; 
v___x_2263_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2252_ = v___x_2263_;
goto v___jp_2251_;
}
v___jp_2251_:
{
lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; uint8_t v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; 
v___x_2253_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__32));
v___x_2254_ = l_Std_Time_instReprNumber_repr___redArg(v_presentation_2250_);
lean_dec(v_presentation_2250_);
v___x_2255_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2255_, 0, v___x_2253_);
lean_ctor_set(v___x_2255_, 1, v___x_2254_);
lean_inc(v___y_2252_);
v___x_2256_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2256_, 0, v___y_2252_);
lean_ctor_set(v___x_2256_, 1, v___x_2255_);
v___x_2257_ = 0;
v___x_2258_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2258_, 0, v___x_2256_);
lean_ctor_set_uint8(v___x_2258_, sizeof(void*)*1, v___x_2257_);
v___x_2259_ = l_Repr_addAppParen(v___x_2258_, v_prec_2101_);
return v___x_2259_;
}
}
case 11:
{
lean_object* v_presentation_2264_; lean_object* v___y_2266_; lean_object* v___x_2274_; uint8_t v___x_2275_; 
v_presentation_2264_ = lean_ctor_get(v_x_2100_, 0);
lean_inc(v_presentation_2264_);
lean_dec_ref_known(v_x_2100_, 1);
v___x_2274_ = lean_unsigned_to_nat(1024u);
v___x_2275_ = lean_nat_dec_le(v___x_2274_, v_prec_2101_);
if (v___x_2275_ == 0)
{
lean_object* v___x_2276_; 
v___x_2276_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2266_ = v___x_2276_;
goto v___jp_2265_;
}
else
{
lean_object* v___x_2277_; 
v___x_2277_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2266_ = v___x_2277_;
goto v___jp_2265_;
}
v___jp_2265_:
{
lean_object* v___x_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; uint8_t v___x_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; 
v___x_2267_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__35));
v___x_2268_ = l_Std_Time_instReprNumber_repr___redArg(v_presentation_2264_);
lean_dec(v_presentation_2264_);
v___x_2269_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2269_, 0, v___x_2267_);
lean_ctor_set(v___x_2269_, 1, v___x_2268_);
lean_inc(v___y_2266_);
v___x_2270_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2270_, 0, v___y_2266_);
lean_ctor_set(v___x_2270_, 1, v___x_2269_);
v___x_2271_ = 0;
v___x_2272_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2272_, 0, v___x_2270_);
lean_ctor_set_uint8(v___x_2272_, sizeof(void*)*1, v___x_2271_);
v___x_2273_ = l_Repr_addAppParen(v___x_2272_, v_prec_2101_);
return v___x_2273_;
}
}
case 12:
{
uint8_t v_presentation_2278_; lean_object* v___y_2280_; lean_object* v___x_2289_; uint8_t v___x_2290_; 
v_presentation_2278_ = lean_ctor_get_uint8(v_x_2100_, 0);
lean_dec_ref_known(v_x_2100_, 0);
v___x_2289_ = lean_unsigned_to_nat(1024u);
v___x_2290_ = lean_nat_dec_le(v___x_2289_, v_prec_2101_);
if (v___x_2290_ == 0)
{
lean_object* v___x_2291_; 
v___x_2291_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2280_ = v___x_2291_;
goto v___jp_2279_;
}
else
{
lean_object* v___x_2292_; 
v___x_2292_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2280_ = v___x_2292_;
goto v___jp_2279_;
}
v___jp_2279_:
{
lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; uint8_t v___x_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; 
v___x_2281_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__38));
v___x_2282_ = lean_unsigned_to_nat(1024u);
v___x_2283_ = l_Std_Time_instReprText_repr(v_presentation_2278_, v___x_2282_);
v___x_2284_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2284_, 0, v___x_2281_);
lean_ctor_set(v___x_2284_, 1, v___x_2283_);
lean_inc(v___y_2280_);
v___x_2285_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2285_, 0, v___y_2280_);
lean_ctor_set(v___x_2285_, 1, v___x_2284_);
v___x_2286_ = 0;
v___x_2287_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2287_, 0, v___x_2285_);
lean_ctor_set_uint8(v___x_2287_, sizeof(void*)*1, v___x_2286_);
v___x_2288_ = l_Repr_addAppParen(v___x_2287_, v_prec_2101_);
return v___x_2288_;
}
}
case 13:
{
lean_object* v_presentation_2293_; lean_object* v___y_2295_; lean_object* v___x_2304_; uint8_t v___x_2305_; 
v_presentation_2293_ = lean_ctor_get(v_x_2100_, 0);
lean_inc_ref(v_presentation_2293_);
lean_dec_ref_known(v_x_2100_, 1);
v___x_2304_ = lean_unsigned_to_nat(1024u);
v___x_2305_ = lean_nat_dec_le(v___x_2304_, v_prec_2101_);
if (v___x_2305_ == 0)
{
lean_object* v___x_2306_; 
v___x_2306_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2295_ = v___x_2306_;
goto v___jp_2294_;
}
else
{
lean_object* v___x_2307_; 
v___x_2307_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2295_ = v___x_2307_;
goto v___jp_2294_;
}
v___jp_2294_:
{
lean_object* v___x_2296_; lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; uint8_t v___x_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; 
v___x_2296_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__41));
v___x_2297_ = lean_unsigned_to_nat(1024u);
v___x_2298_ = l_Sum_repr___at___00Std_Time_instReprModifier_repr_spec__0(v_presentation_2293_, v___x_2297_);
lean_dec_ref(v_presentation_2293_);
v___x_2299_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2299_, 0, v___x_2296_);
lean_ctor_set(v___x_2299_, 1, v___x_2298_);
lean_inc(v___y_2295_);
v___x_2300_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2300_, 0, v___y_2295_);
lean_ctor_set(v___x_2300_, 1, v___x_2299_);
v___x_2301_ = 0;
v___x_2302_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2302_, 0, v___x_2300_);
lean_ctor_set_uint8(v___x_2302_, sizeof(void*)*1, v___x_2301_);
v___x_2303_ = l_Repr_addAppParen(v___x_2302_, v_prec_2101_);
return v___x_2303_;
}
}
case 14:
{
lean_object* v_presentation_2308_; lean_object* v___y_2310_; lean_object* v___x_2319_; uint8_t v___x_2320_; 
v_presentation_2308_ = lean_ctor_get(v_x_2100_, 0);
lean_inc_ref(v_presentation_2308_);
lean_dec_ref_known(v_x_2100_, 1);
v___x_2319_ = lean_unsigned_to_nat(1024u);
v___x_2320_ = lean_nat_dec_le(v___x_2319_, v_prec_2101_);
if (v___x_2320_ == 0)
{
lean_object* v___x_2321_; 
v___x_2321_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2310_ = v___x_2321_;
goto v___jp_2309_;
}
else
{
lean_object* v___x_2322_; 
v___x_2322_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2310_ = v___x_2322_;
goto v___jp_2309_;
}
v___jp_2309_:
{
lean_object* v___x_2311_; lean_object* v___x_2312_; lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; uint8_t v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2318_; 
v___x_2311_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__44));
v___x_2312_ = lean_unsigned_to_nat(1024u);
v___x_2313_ = l_Sum_repr___at___00Std_Time_instReprModifier_repr_spec__0(v_presentation_2308_, v___x_2312_);
lean_dec_ref(v_presentation_2308_);
v___x_2314_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2314_, 0, v___x_2311_);
lean_ctor_set(v___x_2314_, 1, v___x_2313_);
lean_inc(v___y_2310_);
v___x_2315_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2315_, 0, v___y_2310_);
lean_ctor_set(v___x_2315_, 1, v___x_2314_);
v___x_2316_ = 0;
v___x_2317_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2317_, 0, v___x_2315_);
lean_ctor_set_uint8(v___x_2317_, sizeof(void*)*1, v___x_2316_);
v___x_2318_ = l_Repr_addAppParen(v___x_2317_, v_prec_2101_);
return v___x_2318_;
}
}
case 15:
{
lean_object* v_presentation_2323_; lean_object* v___y_2325_; lean_object* v___x_2333_; uint8_t v___x_2334_; 
v_presentation_2323_ = lean_ctor_get(v_x_2100_, 0);
lean_inc(v_presentation_2323_);
lean_dec_ref_known(v_x_2100_, 1);
v___x_2333_ = lean_unsigned_to_nat(1024u);
v___x_2334_ = lean_nat_dec_le(v___x_2333_, v_prec_2101_);
if (v___x_2334_ == 0)
{
lean_object* v___x_2335_; 
v___x_2335_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2325_ = v___x_2335_;
goto v___jp_2324_;
}
else
{
lean_object* v___x_2336_; 
v___x_2336_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2325_ = v___x_2336_;
goto v___jp_2324_;
}
v___jp_2324_:
{
lean_object* v___x_2326_; lean_object* v___x_2327_; lean_object* v___x_2328_; lean_object* v___x_2329_; uint8_t v___x_2330_; lean_object* v___x_2331_; lean_object* v___x_2332_; 
v___x_2326_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__47));
v___x_2327_ = l_Std_Time_instReprNumber_repr___redArg(v_presentation_2323_);
lean_dec(v_presentation_2323_);
v___x_2328_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2328_, 0, v___x_2326_);
lean_ctor_set(v___x_2328_, 1, v___x_2327_);
lean_inc(v___y_2325_);
v___x_2329_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2329_, 0, v___y_2325_);
lean_ctor_set(v___x_2329_, 1, v___x_2328_);
v___x_2330_ = 0;
v___x_2331_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2331_, 0, v___x_2329_);
lean_ctor_set_uint8(v___x_2331_, sizeof(void*)*1, v___x_2330_);
v___x_2332_ = l_Repr_addAppParen(v___x_2331_, v_prec_2101_);
return v___x_2332_;
}
}
case 16:
{
uint8_t v_presentation_2337_; lean_object* v___y_2339_; lean_object* v___x_2348_; uint8_t v___x_2349_; 
v_presentation_2337_ = lean_ctor_get_uint8(v_x_2100_, 0);
lean_dec_ref_known(v_x_2100_, 0);
v___x_2348_ = lean_unsigned_to_nat(1024u);
v___x_2349_ = lean_nat_dec_le(v___x_2348_, v_prec_2101_);
if (v___x_2349_ == 0)
{
lean_object* v___x_2350_; 
v___x_2350_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2339_ = v___x_2350_;
goto v___jp_2338_;
}
else
{
lean_object* v___x_2351_; 
v___x_2351_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2339_ = v___x_2351_;
goto v___jp_2338_;
}
v___jp_2338_:
{
lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; uint8_t v___x_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; 
v___x_2340_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__50));
v___x_2341_ = lean_unsigned_to_nat(1024u);
v___x_2342_ = l_Std_Time_instReprText_repr(v_presentation_2337_, v___x_2341_);
v___x_2343_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2343_, 0, v___x_2340_);
lean_ctor_set(v___x_2343_, 1, v___x_2342_);
lean_inc(v___y_2339_);
v___x_2344_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2344_, 0, v___y_2339_);
lean_ctor_set(v___x_2344_, 1, v___x_2343_);
v___x_2345_ = 0;
v___x_2346_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2346_, 0, v___x_2344_);
lean_ctor_set_uint8(v___x_2346_, sizeof(void*)*1, v___x_2345_);
v___x_2347_ = l_Repr_addAppParen(v___x_2346_, v_prec_2101_);
return v___x_2347_;
}
}
case 17:
{
uint8_t v_presentation_2352_; lean_object* v___y_2354_; lean_object* v___x_2363_; uint8_t v___x_2364_; 
v_presentation_2352_ = lean_ctor_get_uint8(v_x_2100_, 0);
lean_dec_ref_known(v_x_2100_, 0);
v___x_2363_ = lean_unsigned_to_nat(1024u);
v___x_2364_ = lean_nat_dec_le(v___x_2363_, v_prec_2101_);
if (v___x_2364_ == 0)
{
lean_object* v___x_2365_; 
v___x_2365_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2354_ = v___x_2365_;
goto v___jp_2353_;
}
else
{
lean_object* v___x_2366_; 
v___x_2366_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2354_ = v___x_2366_;
goto v___jp_2353_;
}
v___jp_2353_:
{
lean_object* v___x_2355_; lean_object* v___x_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; uint8_t v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; 
v___x_2355_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__53));
v___x_2356_ = lean_unsigned_to_nat(1024u);
v___x_2357_ = l_Std_Time_instReprText_repr(v_presentation_2352_, v___x_2356_);
v___x_2358_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2358_, 0, v___x_2355_);
lean_ctor_set(v___x_2358_, 1, v___x_2357_);
lean_inc(v___y_2354_);
v___x_2359_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2359_, 0, v___y_2354_);
lean_ctor_set(v___x_2359_, 1, v___x_2358_);
v___x_2360_ = 0;
v___x_2361_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2361_, 0, v___x_2359_);
lean_ctor_set_uint8(v___x_2361_, sizeof(void*)*1, v___x_2360_);
v___x_2362_ = l_Repr_addAppParen(v___x_2361_, v_prec_2101_);
return v___x_2362_;
}
}
case 18:
{
uint8_t v_presentation_2367_; lean_object* v___y_2369_; lean_object* v___x_2378_; uint8_t v___x_2379_; 
v_presentation_2367_ = lean_ctor_get_uint8(v_x_2100_, 0);
lean_dec_ref_known(v_x_2100_, 0);
v___x_2378_ = lean_unsigned_to_nat(1024u);
v___x_2379_ = lean_nat_dec_le(v___x_2378_, v_prec_2101_);
if (v___x_2379_ == 0)
{
lean_object* v___x_2380_; 
v___x_2380_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2369_ = v___x_2380_;
goto v___jp_2368_;
}
else
{
lean_object* v___x_2381_; 
v___x_2381_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2369_ = v___x_2381_;
goto v___jp_2368_;
}
v___jp_2368_:
{
lean_object* v___x_2370_; lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v___x_2373_; lean_object* v___x_2374_; uint8_t v___x_2375_; lean_object* v___x_2376_; lean_object* v___x_2377_; 
v___x_2370_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__56));
v___x_2371_ = lean_unsigned_to_nat(1024u);
v___x_2372_ = l_Std_Time_instReprText_repr(v_presentation_2367_, v___x_2371_);
v___x_2373_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2373_, 0, v___x_2370_);
lean_ctor_set(v___x_2373_, 1, v___x_2372_);
lean_inc(v___y_2369_);
v___x_2374_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2374_, 0, v___y_2369_);
lean_ctor_set(v___x_2374_, 1, v___x_2373_);
v___x_2375_ = 0;
v___x_2376_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2376_, 0, v___x_2374_);
lean_ctor_set_uint8(v___x_2376_, sizeof(void*)*1, v___x_2375_);
v___x_2377_ = l_Repr_addAppParen(v___x_2376_, v_prec_2101_);
return v___x_2377_;
}
}
case 19:
{
lean_object* v_presentation_2382_; lean_object* v___y_2384_; lean_object* v___x_2392_; uint8_t v___x_2393_; 
v_presentation_2382_ = lean_ctor_get(v_x_2100_, 0);
lean_inc(v_presentation_2382_);
lean_dec_ref_known(v_x_2100_, 1);
v___x_2392_ = lean_unsigned_to_nat(1024u);
v___x_2393_ = lean_nat_dec_le(v___x_2392_, v_prec_2101_);
if (v___x_2393_ == 0)
{
lean_object* v___x_2394_; 
v___x_2394_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2384_ = v___x_2394_;
goto v___jp_2383_;
}
else
{
lean_object* v___x_2395_; 
v___x_2395_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2384_ = v___x_2395_;
goto v___jp_2383_;
}
v___jp_2383_:
{
lean_object* v___x_2385_; lean_object* v___x_2386_; lean_object* v___x_2387_; lean_object* v___x_2388_; uint8_t v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; 
v___x_2385_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__59));
v___x_2386_ = l_Std_Time_instReprNumber_repr___redArg(v_presentation_2382_);
lean_dec(v_presentation_2382_);
v___x_2387_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2387_, 0, v___x_2385_);
lean_ctor_set(v___x_2387_, 1, v___x_2386_);
lean_inc(v___y_2384_);
v___x_2388_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2388_, 0, v___y_2384_);
lean_ctor_set(v___x_2388_, 1, v___x_2387_);
v___x_2389_ = 0;
v___x_2390_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2390_, 0, v___x_2388_);
lean_ctor_set_uint8(v___x_2390_, sizeof(void*)*1, v___x_2389_);
v___x_2391_ = l_Repr_addAppParen(v___x_2390_, v_prec_2101_);
return v___x_2391_;
}
}
case 20:
{
lean_object* v_presentation_2396_; lean_object* v___y_2398_; lean_object* v___x_2406_; uint8_t v___x_2407_; 
v_presentation_2396_ = lean_ctor_get(v_x_2100_, 0);
lean_inc(v_presentation_2396_);
lean_dec_ref_known(v_x_2100_, 1);
v___x_2406_ = lean_unsigned_to_nat(1024u);
v___x_2407_ = lean_nat_dec_le(v___x_2406_, v_prec_2101_);
if (v___x_2407_ == 0)
{
lean_object* v___x_2408_; 
v___x_2408_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2398_ = v___x_2408_;
goto v___jp_2397_;
}
else
{
lean_object* v___x_2409_; 
v___x_2409_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2398_ = v___x_2409_;
goto v___jp_2397_;
}
v___jp_2397_:
{
lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; uint8_t v___x_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; 
v___x_2399_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__62));
v___x_2400_ = l_Std_Time_instReprNumber_repr___redArg(v_presentation_2396_);
lean_dec(v_presentation_2396_);
v___x_2401_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2401_, 0, v___x_2399_);
lean_ctor_set(v___x_2401_, 1, v___x_2400_);
lean_inc(v___y_2398_);
v___x_2402_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2402_, 0, v___y_2398_);
lean_ctor_set(v___x_2402_, 1, v___x_2401_);
v___x_2403_ = 0;
v___x_2404_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2404_, 0, v___x_2402_);
lean_ctor_set_uint8(v___x_2404_, sizeof(void*)*1, v___x_2403_);
v___x_2405_ = l_Repr_addAppParen(v___x_2404_, v_prec_2101_);
return v___x_2405_;
}
}
case 21:
{
lean_object* v_presentation_2410_; lean_object* v___y_2412_; lean_object* v___x_2420_; uint8_t v___x_2421_; 
v_presentation_2410_ = lean_ctor_get(v_x_2100_, 0);
lean_inc(v_presentation_2410_);
lean_dec_ref_known(v_x_2100_, 1);
v___x_2420_ = lean_unsigned_to_nat(1024u);
v___x_2421_ = lean_nat_dec_le(v___x_2420_, v_prec_2101_);
if (v___x_2421_ == 0)
{
lean_object* v___x_2422_; 
v___x_2422_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2412_ = v___x_2422_;
goto v___jp_2411_;
}
else
{
lean_object* v___x_2423_; 
v___x_2423_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2412_ = v___x_2423_;
goto v___jp_2411_;
}
v___jp_2411_:
{
lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; uint8_t v___x_2417_; lean_object* v___x_2418_; lean_object* v___x_2419_; 
v___x_2413_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__65));
v___x_2414_ = l_Std_Time_instReprNumber_repr___redArg(v_presentation_2410_);
lean_dec(v_presentation_2410_);
v___x_2415_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2415_, 0, v___x_2413_);
lean_ctor_set(v___x_2415_, 1, v___x_2414_);
lean_inc(v___y_2412_);
v___x_2416_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2416_, 0, v___y_2412_);
lean_ctor_set(v___x_2416_, 1, v___x_2415_);
v___x_2417_ = 0;
v___x_2418_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2418_, 0, v___x_2416_);
lean_ctor_set_uint8(v___x_2418_, sizeof(void*)*1, v___x_2417_);
v___x_2419_ = l_Repr_addAppParen(v___x_2418_, v_prec_2101_);
return v___x_2419_;
}
}
case 22:
{
lean_object* v_presentation_2424_; lean_object* v___y_2426_; lean_object* v___x_2434_; uint8_t v___x_2435_; 
v_presentation_2424_ = lean_ctor_get(v_x_2100_, 0);
lean_inc(v_presentation_2424_);
lean_dec_ref_known(v_x_2100_, 1);
v___x_2434_ = lean_unsigned_to_nat(1024u);
v___x_2435_ = lean_nat_dec_le(v___x_2434_, v_prec_2101_);
if (v___x_2435_ == 0)
{
lean_object* v___x_2436_; 
v___x_2436_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2426_ = v___x_2436_;
goto v___jp_2425_;
}
else
{
lean_object* v___x_2437_; 
v___x_2437_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2426_ = v___x_2437_;
goto v___jp_2425_;
}
v___jp_2425_:
{
lean_object* v___x_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; uint8_t v___x_2431_; lean_object* v___x_2432_; lean_object* v___x_2433_; 
v___x_2427_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__68));
v___x_2428_ = l_Std_Time_instReprNumber_repr___redArg(v_presentation_2424_);
lean_dec(v_presentation_2424_);
v___x_2429_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2429_, 0, v___x_2427_);
lean_ctor_set(v___x_2429_, 1, v___x_2428_);
lean_inc(v___y_2426_);
v___x_2430_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2430_, 0, v___y_2426_);
lean_ctor_set(v___x_2430_, 1, v___x_2429_);
v___x_2431_ = 0;
v___x_2432_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2432_, 0, v___x_2430_);
lean_ctor_set_uint8(v___x_2432_, sizeof(void*)*1, v___x_2431_);
v___x_2433_ = l_Repr_addAppParen(v___x_2432_, v_prec_2101_);
return v___x_2433_;
}
}
case 23:
{
lean_object* v_presentation_2438_; lean_object* v___y_2440_; lean_object* v___x_2448_; uint8_t v___x_2449_; 
v_presentation_2438_ = lean_ctor_get(v_x_2100_, 0);
lean_inc(v_presentation_2438_);
lean_dec_ref_known(v_x_2100_, 1);
v___x_2448_ = lean_unsigned_to_nat(1024u);
v___x_2449_ = lean_nat_dec_le(v___x_2448_, v_prec_2101_);
if (v___x_2449_ == 0)
{
lean_object* v___x_2450_; 
v___x_2450_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2440_ = v___x_2450_;
goto v___jp_2439_;
}
else
{
lean_object* v___x_2451_; 
v___x_2451_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2440_ = v___x_2451_;
goto v___jp_2439_;
}
v___jp_2439_:
{
lean_object* v___x_2441_; lean_object* v___x_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; uint8_t v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; 
v___x_2441_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__71));
v___x_2442_ = l_Std_Time_instReprNumber_repr___redArg(v_presentation_2438_);
lean_dec(v_presentation_2438_);
v___x_2443_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2443_, 0, v___x_2441_);
lean_ctor_set(v___x_2443_, 1, v___x_2442_);
lean_inc(v___y_2440_);
v___x_2444_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2444_, 0, v___y_2440_);
lean_ctor_set(v___x_2444_, 1, v___x_2443_);
v___x_2445_ = 0;
v___x_2446_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2446_, 0, v___x_2444_);
lean_ctor_set_uint8(v___x_2446_, sizeof(void*)*1, v___x_2445_);
v___x_2447_ = l_Repr_addAppParen(v___x_2446_, v_prec_2101_);
return v___x_2447_;
}
}
case 24:
{
lean_object* v_presentation_2452_; lean_object* v___y_2454_; lean_object* v___x_2462_; uint8_t v___x_2463_; 
v_presentation_2452_ = lean_ctor_get(v_x_2100_, 0);
lean_inc(v_presentation_2452_);
lean_dec_ref_known(v_x_2100_, 1);
v___x_2462_ = lean_unsigned_to_nat(1024u);
v___x_2463_ = lean_nat_dec_le(v___x_2462_, v_prec_2101_);
if (v___x_2463_ == 0)
{
lean_object* v___x_2464_; 
v___x_2464_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2454_ = v___x_2464_;
goto v___jp_2453_;
}
else
{
lean_object* v___x_2465_; 
v___x_2465_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2454_ = v___x_2465_;
goto v___jp_2453_;
}
v___jp_2453_:
{
lean_object* v___x_2455_; lean_object* v___x_2456_; lean_object* v___x_2457_; lean_object* v___x_2458_; uint8_t v___x_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; 
v___x_2455_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__74));
v___x_2456_ = l_Std_Time_instReprNumber_repr___redArg(v_presentation_2452_);
lean_dec(v_presentation_2452_);
v___x_2457_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2457_, 0, v___x_2455_);
lean_ctor_set(v___x_2457_, 1, v___x_2456_);
lean_inc(v___y_2454_);
v___x_2458_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2458_, 0, v___y_2454_);
lean_ctor_set(v___x_2458_, 1, v___x_2457_);
v___x_2459_ = 0;
v___x_2460_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2460_, 0, v___x_2458_);
lean_ctor_set_uint8(v___x_2460_, sizeof(void*)*1, v___x_2459_);
v___x_2461_ = l_Repr_addAppParen(v___x_2460_, v_prec_2101_);
return v___x_2461_;
}
}
case 25:
{
lean_object* v_presentation_2466_; lean_object* v___y_2468_; lean_object* v___x_2477_; uint8_t v___x_2478_; 
v_presentation_2466_ = lean_ctor_get(v_x_2100_, 0);
lean_inc(v_presentation_2466_);
lean_dec_ref_known(v_x_2100_, 1);
v___x_2477_ = lean_unsigned_to_nat(1024u);
v___x_2478_ = lean_nat_dec_le(v___x_2477_, v_prec_2101_);
if (v___x_2478_ == 0)
{
lean_object* v___x_2479_; 
v___x_2479_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2468_ = v___x_2479_;
goto v___jp_2467_;
}
else
{
lean_object* v___x_2480_; 
v___x_2480_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2468_ = v___x_2480_;
goto v___jp_2467_;
}
v___jp_2467_:
{
lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; uint8_t v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; 
v___x_2469_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__77));
v___x_2470_ = lean_unsigned_to_nat(1024u);
v___x_2471_ = l_Std_Time_instReprFraction_repr(v_presentation_2466_, v___x_2470_);
v___x_2472_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2472_, 0, v___x_2469_);
lean_ctor_set(v___x_2472_, 1, v___x_2471_);
lean_inc(v___y_2468_);
v___x_2473_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2473_, 0, v___y_2468_);
lean_ctor_set(v___x_2473_, 1, v___x_2472_);
v___x_2474_ = 0;
v___x_2475_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2475_, 0, v___x_2473_);
lean_ctor_set_uint8(v___x_2475_, sizeof(void*)*1, v___x_2474_);
v___x_2476_ = l_Repr_addAppParen(v___x_2475_, v_prec_2101_);
return v___x_2476_;
}
}
case 26:
{
lean_object* v_presentation_2481_; lean_object* v___y_2483_; lean_object* v___x_2491_; uint8_t v___x_2492_; 
v_presentation_2481_ = lean_ctor_get(v_x_2100_, 0);
lean_inc(v_presentation_2481_);
lean_dec_ref_known(v_x_2100_, 1);
v___x_2491_ = lean_unsigned_to_nat(1024u);
v___x_2492_ = lean_nat_dec_le(v___x_2491_, v_prec_2101_);
if (v___x_2492_ == 0)
{
lean_object* v___x_2493_; 
v___x_2493_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2483_ = v___x_2493_;
goto v___jp_2482_;
}
else
{
lean_object* v___x_2494_; 
v___x_2494_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2483_ = v___x_2494_;
goto v___jp_2482_;
}
v___jp_2482_:
{
lean_object* v___x_2484_; lean_object* v___x_2485_; lean_object* v___x_2486_; lean_object* v___x_2487_; uint8_t v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; 
v___x_2484_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__80));
v___x_2485_ = l_Std_Time_instReprNumber_repr___redArg(v_presentation_2481_);
lean_dec(v_presentation_2481_);
v___x_2486_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2486_, 0, v___x_2484_);
lean_ctor_set(v___x_2486_, 1, v___x_2485_);
lean_inc(v___y_2483_);
v___x_2487_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2487_, 0, v___y_2483_);
lean_ctor_set(v___x_2487_, 1, v___x_2486_);
v___x_2488_ = 0;
v___x_2489_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2489_, 0, v___x_2487_);
lean_ctor_set_uint8(v___x_2489_, sizeof(void*)*1, v___x_2488_);
v___x_2490_ = l_Repr_addAppParen(v___x_2489_, v_prec_2101_);
return v___x_2490_;
}
}
case 27:
{
lean_object* v_presentation_2495_; lean_object* v___y_2497_; lean_object* v___x_2505_; uint8_t v___x_2506_; 
v_presentation_2495_ = lean_ctor_get(v_x_2100_, 0);
lean_inc(v_presentation_2495_);
lean_dec_ref_known(v_x_2100_, 1);
v___x_2505_ = lean_unsigned_to_nat(1024u);
v___x_2506_ = lean_nat_dec_le(v___x_2505_, v_prec_2101_);
if (v___x_2506_ == 0)
{
lean_object* v___x_2507_; 
v___x_2507_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2497_ = v___x_2507_;
goto v___jp_2496_;
}
else
{
lean_object* v___x_2508_; 
v___x_2508_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2497_ = v___x_2508_;
goto v___jp_2496_;
}
v___jp_2496_:
{
lean_object* v___x_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; uint8_t v___x_2502_; lean_object* v___x_2503_; lean_object* v___x_2504_; 
v___x_2498_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__83));
v___x_2499_ = l_Std_Time_instReprNumber_repr___redArg(v_presentation_2495_);
lean_dec(v_presentation_2495_);
v___x_2500_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2500_, 0, v___x_2498_);
lean_ctor_set(v___x_2500_, 1, v___x_2499_);
lean_inc(v___y_2497_);
v___x_2501_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2501_, 0, v___y_2497_);
lean_ctor_set(v___x_2501_, 1, v___x_2500_);
v___x_2502_ = 0;
v___x_2503_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2503_, 0, v___x_2501_);
lean_ctor_set_uint8(v___x_2503_, sizeof(void*)*1, v___x_2502_);
v___x_2504_ = l_Repr_addAppParen(v___x_2503_, v_prec_2101_);
return v___x_2504_;
}
}
case 28:
{
lean_object* v_presentation_2509_; lean_object* v___y_2511_; lean_object* v___x_2519_; uint8_t v___x_2520_; 
v_presentation_2509_ = lean_ctor_get(v_x_2100_, 0);
lean_inc(v_presentation_2509_);
lean_dec_ref_known(v_x_2100_, 1);
v___x_2519_ = lean_unsigned_to_nat(1024u);
v___x_2520_ = lean_nat_dec_le(v___x_2519_, v_prec_2101_);
if (v___x_2520_ == 0)
{
lean_object* v___x_2521_; 
v___x_2521_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2511_ = v___x_2521_;
goto v___jp_2510_;
}
else
{
lean_object* v___x_2522_; 
v___x_2522_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2511_ = v___x_2522_;
goto v___jp_2510_;
}
v___jp_2510_:
{
lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; uint8_t v___x_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; 
v___x_2512_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__86));
v___x_2513_ = l_Std_Time_instReprNumber_repr___redArg(v_presentation_2509_);
lean_dec(v_presentation_2509_);
v___x_2514_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2514_, 0, v___x_2512_);
lean_ctor_set(v___x_2514_, 1, v___x_2513_);
lean_inc(v___y_2511_);
v___x_2515_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2515_, 0, v___y_2511_);
lean_ctor_set(v___x_2515_, 1, v___x_2514_);
v___x_2516_ = 0;
v___x_2517_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2517_, 0, v___x_2515_);
lean_ctor_set_uint8(v___x_2517_, sizeof(void*)*1, v___x_2516_);
v___x_2518_ = l_Repr_addAppParen(v___x_2517_, v_prec_2101_);
return v___x_2518_;
}
}
case 29:
{
uint8_t v_presentation_2523_; lean_object* v___y_2525_; lean_object* v___x_2534_; uint8_t v___x_2535_; 
v_presentation_2523_ = lean_ctor_get_uint8(v_x_2100_, 0);
lean_dec_ref_known(v_x_2100_, 0);
v___x_2534_ = lean_unsigned_to_nat(1024u);
v___x_2535_ = lean_nat_dec_le(v___x_2534_, v_prec_2101_);
if (v___x_2535_ == 0)
{
lean_object* v___x_2536_; 
v___x_2536_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2525_ = v___x_2536_;
goto v___jp_2524_;
}
else
{
lean_object* v___x_2537_; 
v___x_2537_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2525_ = v___x_2537_;
goto v___jp_2524_;
}
v___jp_2524_:
{
lean_object* v___x_2526_; lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; uint8_t v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2533_; 
v___x_2526_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__89));
v___x_2527_ = lean_unsigned_to_nat(1024u);
v___x_2528_ = l_Std_Time_instReprZoneId_repr(v_presentation_2523_, v___x_2527_);
v___x_2529_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2529_, 0, v___x_2526_);
lean_ctor_set(v___x_2529_, 1, v___x_2528_);
lean_inc(v___y_2525_);
v___x_2530_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2530_, 0, v___y_2525_);
lean_ctor_set(v___x_2530_, 1, v___x_2529_);
v___x_2531_ = 0;
v___x_2532_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2532_, 0, v___x_2530_);
lean_ctor_set_uint8(v___x_2532_, sizeof(void*)*1, v___x_2531_);
v___x_2533_ = l_Repr_addAppParen(v___x_2532_, v_prec_2101_);
return v___x_2533_;
}
}
case 30:
{
uint8_t v_presentation_2538_; lean_object* v___y_2540_; lean_object* v___x_2549_; uint8_t v___x_2550_; 
v_presentation_2538_ = lean_ctor_get_uint8(v_x_2100_, 0);
lean_dec_ref_known(v_x_2100_, 0);
v___x_2549_ = lean_unsigned_to_nat(1024u);
v___x_2550_ = lean_nat_dec_le(v___x_2549_, v_prec_2101_);
if (v___x_2550_ == 0)
{
lean_object* v___x_2551_; 
v___x_2551_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2540_ = v___x_2551_;
goto v___jp_2539_;
}
else
{
lean_object* v___x_2552_; 
v___x_2552_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2540_ = v___x_2552_;
goto v___jp_2539_;
}
v___jp_2539_:
{
lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; uint8_t v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; 
v___x_2541_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__92));
v___x_2542_ = lean_unsigned_to_nat(1024u);
v___x_2543_ = l_Std_Time_instReprZoneName_repr(v_presentation_2538_, v___x_2542_);
v___x_2544_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2544_, 0, v___x_2541_);
lean_ctor_set(v___x_2544_, 1, v___x_2543_);
lean_inc(v___y_2540_);
v___x_2545_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2545_, 0, v___y_2540_);
lean_ctor_set(v___x_2545_, 1, v___x_2544_);
v___x_2546_ = 0;
v___x_2547_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2547_, 0, v___x_2545_);
lean_ctor_set_uint8(v___x_2547_, sizeof(void*)*1, v___x_2546_);
v___x_2548_ = l_Repr_addAppParen(v___x_2547_, v_prec_2101_);
return v___x_2548_;
}
}
case 31:
{
uint8_t v_presentation_2553_; lean_object* v___y_2555_; lean_object* v___x_2564_; uint8_t v___x_2565_; 
v_presentation_2553_ = lean_ctor_get_uint8(v_x_2100_, 0);
lean_dec_ref_known(v_x_2100_, 0);
v___x_2564_ = lean_unsigned_to_nat(1024u);
v___x_2565_ = lean_nat_dec_le(v___x_2564_, v_prec_2101_);
if (v___x_2565_ == 0)
{
lean_object* v___x_2566_; 
v___x_2566_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2555_ = v___x_2566_;
goto v___jp_2554_;
}
else
{
lean_object* v___x_2567_; 
v___x_2567_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2555_ = v___x_2567_;
goto v___jp_2554_;
}
v___jp_2554_:
{
lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; uint8_t v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; 
v___x_2556_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__95));
v___x_2557_ = lean_unsigned_to_nat(1024u);
v___x_2558_ = l_Std_Time_instReprZoneName_repr(v_presentation_2553_, v___x_2557_);
v___x_2559_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2559_, 0, v___x_2556_);
lean_ctor_set(v___x_2559_, 1, v___x_2558_);
lean_inc(v___y_2555_);
v___x_2560_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2560_, 0, v___y_2555_);
lean_ctor_set(v___x_2560_, 1, v___x_2559_);
v___x_2561_ = 0;
v___x_2562_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2562_, 0, v___x_2560_);
lean_ctor_set_uint8(v___x_2562_, sizeof(void*)*1, v___x_2561_);
v___x_2563_ = l_Repr_addAppParen(v___x_2562_, v_prec_2101_);
return v___x_2563_;
}
}
case 32:
{
uint8_t v_presentation_2568_; lean_object* v___y_2570_; lean_object* v___x_2579_; uint8_t v___x_2580_; 
v_presentation_2568_ = lean_ctor_get_uint8(v_x_2100_, 0);
lean_dec_ref_known(v_x_2100_, 0);
v___x_2579_ = lean_unsigned_to_nat(1024u);
v___x_2580_ = lean_nat_dec_le(v___x_2579_, v_prec_2101_);
if (v___x_2580_ == 0)
{
lean_object* v___x_2581_; 
v___x_2581_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2570_ = v___x_2581_;
goto v___jp_2569_;
}
else
{
lean_object* v___x_2582_; 
v___x_2582_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2570_ = v___x_2582_;
goto v___jp_2569_;
}
v___jp_2569_:
{
lean_object* v___x_2571_; lean_object* v___x_2572_; lean_object* v___x_2573_; lean_object* v___x_2574_; lean_object* v___x_2575_; uint8_t v___x_2576_; lean_object* v___x_2577_; lean_object* v___x_2578_; 
v___x_2571_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__98));
v___x_2572_ = lean_unsigned_to_nat(1024u);
v___x_2573_ = l_Std_Time_instReprOffsetO_repr(v_presentation_2568_, v___x_2572_);
v___x_2574_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2574_, 0, v___x_2571_);
lean_ctor_set(v___x_2574_, 1, v___x_2573_);
lean_inc(v___y_2570_);
v___x_2575_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2575_, 0, v___y_2570_);
lean_ctor_set(v___x_2575_, 1, v___x_2574_);
v___x_2576_ = 0;
v___x_2577_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2577_, 0, v___x_2575_);
lean_ctor_set_uint8(v___x_2577_, sizeof(void*)*1, v___x_2576_);
v___x_2578_ = l_Repr_addAppParen(v___x_2577_, v_prec_2101_);
return v___x_2578_;
}
}
case 33:
{
uint8_t v_presentation_2583_; lean_object* v___y_2585_; lean_object* v___x_2594_; uint8_t v___x_2595_; 
v_presentation_2583_ = lean_ctor_get_uint8(v_x_2100_, 0);
lean_dec_ref_known(v_x_2100_, 0);
v___x_2594_ = lean_unsigned_to_nat(1024u);
v___x_2595_ = lean_nat_dec_le(v___x_2594_, v_prec_2101_);
if (v___x_2595_ == 0)
{
lean_object* v___x_2596_; 
v___x_2596_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2585_ = v___x_2596_;
goto v___jp_2584_;
}
else
{
lean_object* v___x_2597_; 
v___x_2597_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2585_ = v___x_2597_;
goto v___jp_2584_;
}
v___jp_2584_:
{
lean_object* v___x_2586_; lean_object* v___x_2587_; lean_object* v___x_2588_; lean_object* v___x_2589_; lean_object* v___x_2590_; uint8_t v___x_2591_; lean_object* v___x_2592_; lean_object* v___x_2593_; 
v___x_2586_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__101));
v___x_2587_ = lean_unsigned_to_nat(1024u);
v___x_2588_ = l_Std_Time_instReprOffsetX_repr(v_presentation_2583_, v___x_2587_);
v___x_2589_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2589_, 0, v___x_2586_);
lean_ctor_set(v___x_2589_, 1, v___x_2588_);
lean_inc(v___y_2585_);
v___x_2590_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2590_, 0, v___y_2585_);
lean_ctor_set(v___x_2590_, 1, v___x_2589_);
v___x_2591_ = 0;
v___x_2592_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2592_, 0, v___x_2590_);
lean_ctor_set_uint8(v___x_2592_, sizeof(void*)*1, v___x_2591_);
v___x_2593_ = l_Repr_addAppParen(v___x_2592_, v_prec_2101_);
return v___x_2593_;
}
}
case 34:
{
uint8_t v_presentation_2598_; lean_object* v___y_2600_; lean_object* v___x_2609_; uint8_t v___x_2610_; 
v_presentation_2598_ = lean_ctor_get_uint8(v_x_2100_, 0);
lean_dec_ref_known(v_x_2100_, 0);
v___x_2609_ = lean_unsigned_to_nat(1024u);
v___x_2610_ = lean_nat_dec_le(v___x_2609_, v_prec_2101_);
if (v___x_2610_ == 0)
{
lean_object* v___x_2611_; 
v___x_2611_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2600_ = v___x_2611_;
goto v___jp_2599_;
}
else
{
lean_object* v___x_2612_; 
v___x_2612_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2600_ = v___x_2612_;
goto v___jp_2599_;
}
v___jp_2599_:
{
lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; lean_object* v___x_2605_; uint8_t v___x_2606_; lean_object* v___x_2607_; lean_object* v___x_2608_; 
v___x_2601_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__104));
v___x_2602_ = lean_unsigned_to_nat(1024u);
v___x_2603_ = l_Std_Time_instReprOffsetX_repr(v_presentation_2598_, v___x_2602_);
v___x_2604_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2604_, 0, v___x_2601_);
lean_ctor_set(v___x_2604_, 1, v___x_2603_);
lean_inc(v___y_2600_);
v___x_2605_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2605_, 0, v___y_2600_);
lean_ctor_set(v___x_2605_, 1, v___x_2604_);
v___x_2606_ = 0;
v___x_2607_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2607_, 0, v___x_2605_);
lean_ctor_set_uint8(v___x_2607_, sizeof(void*)*1, v___x_2606_);
v___x_2608_ = l_Repr_addAppParen(v___x_2607_, v_prec_2101_);
return v___x_2608_;
}
}
default: 
{
uint8_t v_presentation_2613_; lean_object* v___y_2615_; lean_object* v___x_2624_; uint8_t v___x_2625_; 
v_presentation_2613_ = lean_ctor_get_uint8(v_x_2100_, 0);
lean_dec_ref_known(v_x_2100_, 0);
v___x_2624_ = lean_unsigned_to_nat(1024u);
v___x_2625_ = lean_nat_dec_le(v___x_2624_, v_prec_2101_);
if (v___x_2625_ == 0)
{
lean_object* v___x_2626_; 
v___x_2626_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__8, &l_Std_Time_instReprText_repr___closed__8_once, _init_l_Std_Time_instReprText_repr___closed__8);
v___y_2615_ = v___x_2626_;
goto v___jp_2614_;
}
else
{
lean_object* v___x_2627_; 
v___x_2627_ = lean_obj_once(&l_Std_Time_instReprText_repr___closed__9, &l_Std_Time_instReprText_repr___closed__9_once, _init_l_Std_Time_instReprText_repr___closed__9);
v___y_2615_ = v___x_2627_;
goto v___jp_2614_;
}
v___jp_2614_:
{
lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; uint8_t v___x_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; 
v___x_2616_ = ((lean_object*)(l_Std_Time_instReprModifier_repr___closed__107));
v___x_2617_ = lean_unsigned_to_nat(1024u);
v___x_2618_ = l_Std_Time_instReprOffsetZ_repr(v_presentation_2613_, v___x_2617_);
v___x_2619_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2619_, 0, v___x_2616_);
lean_ctor_set(v___x_2619_, 1, v___x_2618_);
lean_inc(v___y_2615_);
v___x_2620_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2620_, 0, v___y_2615_);
lean_ctor_set(v___x_2620_, 1, v___x_2619_);
v___x_2621_ = 0;
v___x_2622_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2622_, 0, v___x_2620_);
lean_ctor_set_uint8(v___x_2622_, sizeof(void*)*1, v___x_2621_);
v___x_2623_ = l_Repr_addAppParen(v___x_2622_, v_prec_2101_);
return v___x_2623_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprModifier_repr___boxed(lean_object* v_x_2628_, lean_object* v_prec_2629_){
_start:
{
lean_object* v_res_2630_; 
v_res_2630_ = l_Std_Time_instReprModifier_repr(v_x_2628_, v_prec_2629_);
lean_dec(v_prec_2629_);
return v_res_2630_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg(lean_object* v_constructor_2640_, lean_object* v_classify_2641_, lean_object* v_p_2642_, lean_object* v_a_2643_){
_start:
{
lean_object* v_len_2644_; lean_object* v___x_2645_; 
v_len_2644_ = lean_string_length(v_p_2642_);
v___x_2645_ = lean_apply_1(v_classify_2641_, v_len_2644_);
if (lean_obj_tag(v___x_2645_) == 0)
{
lean_object* v___x_2646_; uint32_t v___y_2648_; lean_object* v___x_2656_; lean_object* v___x_2657_; lean_object* v___x_2658_; lean_object* v___x_2659_; 
lean_dec_ref(v_constructor_2640_);
v___x_2646_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg___closed__0));
v___x_2656_ = lean_unsigned_to_nat(0u);
v___x_2657_ = lean_string_utf8_byte_size(v_p_2642_);
v___x_2658_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2658_, 0, v_p_2642_);
lean_ctor_set(v___x_2658_, 1, v___x_2656_);
lean_ctor_set(v___x_2658_, 2, v___x_2657_);
v___x_2659_ = l_String_Slice_Pos_get_x3f(v___x_2658_, v___x_2656_);
lean_dec_ref_known(v___x_2658_, 3);
if (lean_obj_tag(v___x_2659_) == 0)
{
uint32_t v___x_2660_; 
v___x_2660_ = 65;
v___y_2648_ = v___x_2660_;
goto v___jp_2647_;
}
else
{
lean_object* v_val_2661_; uint32_t v___x_2662_; 
v_val_2661_ = lean_ctor_get(v___x_2659_, 0);
lean_inc(v_val_2661_);
lean_dec_ref_known(v___x_2659_, 1);
v___x_2662_ = lean_unbox_uint32(v_val_2661_);
lean_dec(v_val_2661_);
v___y_2648_ = v___x_2662_;
goto v___jp_2647_;
}
v___jp_2647_:
{
lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; lean_object* v___x_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; 
v___x_2649_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg___closed__1));
v___x_2650_ = lean_string_push(v___x_2649_, v___y_2648_);
v___x_2651_ = lean_string_append(v___x_2646_, v___x_2650_);
lean_dec_ref(v___x_2650_);
v___x_2652_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg___closed__2));
v___x_2653_ = lean_string_append(v___x_2651_, v___x_2652_);
v___x_2654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2654_, 0, v___x_2653_);
v___x_2655_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2655_, 0, v_a_2643_);
lean_ctor_set(v___x_2655_, 1, v___x_2654_);
return v___x_2655_;
}
}
else
{
lean_object* v_val_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; 
lean_dec_ref(v_p_2642_);
v_val_2663_ = lean_ctor_get(v___x_2645_, 0);
lean_inc(v_val_2663_);
lean_dec_ref_known(v___x_2645_, 1);
v___x_2664_ = lean_apply_1(v_constructor_2640_, v_val_2663_);
v___x_2665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2665_, 0, v_a_2643_);
lean_ctor_set(v___x_2665_, 1, v___x_2664_);
return v___x_2665_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod(lean_object* v_00_u03b1_2666_, lean_object* v_constructor_2667_, lean_object* v_classify_2668_, lean_object* v_p_2669_, lean_object* v_a_2670_){
_start:
{
lean_object* v___x_2671_; 
v___x_2671_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg(v_constructor_2667_, v_classify_2668_, v_p_2669_, v_a_2670_);
return v___x_2671_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseText(lean_object* v_constructor_2673_, lean_object* v_p_2674_, lean_object* v_a_2675_){
_start:
{
lean_object* v___x_2676_; lean_object* v___x_2677_; 
v___x_2676_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_parseText___closed__0));
v___x_2677_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg(v_constructor_2673_, v___x_2676_, v_p_2674_, v_a_2675_);
return v___x_2677_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_classifyNumberMax(lean_object* v_max_2678_, lean_object* v_x_2679_){
_start:
{
uint8_t v___x_2680_; 
v___x_2680_ = lean_nat_dec_le(v_x_2679_, v_max_2678_);
if (v___x_2680_ == 0)
{
lean_object* v___x_2681_; 
lean_dec(v_x_2679_);
v___x_2681_ = lean_box(0);
return v___x_2681_;
}
else
{
lean_object* v___x_2682_; 
v___x_2682_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2682_, 0, v_x_2679_);
return v___x_2682_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_classifyNumberMax___boxed(lean_object* v_max_2683_, lean_object* v_x_2684_){
_start:
{
lean_object* v_res_2685_; 
v_res_2685_ = l___private_Std_Time_Format_Modifier_0__Std_Time_classifyNumberMax(v_max_2683_, v_x_2684_);
lean_dec(v_max_2683_);
return v_res_2685_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_classifySingleNumber(lean_object* v_x_2688_){
_start:
{
lean_object* v___x_2689_; uint8_t v___x_2690_; 
v___x_2689_ = lean_unsigned_to_nat(1u);
v___x_2690_ = lean_nat_dec_eq(v_x_2688_, v___x_2689_);
if (v___x_2690_ == 0)
{
lean_object* v___x_2691_; 
v___x_2691_ = lean_box(0);
return v___x_2691_;
}
else
{
lean_object* v___x_2692_; 
v___x_2692_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_classifySingleNumber___closed__0));
return v___x_2692_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_classifySingleNumber___boxed(lean_object* v_x_2693_){
_start:
{
lean_object* v_res_2694_; 
v_res_2694_ = l___private_Std_Time_Format_Modifier_0__Std_Time_classifySingleNumber(v_x_2693_);
lean_dec(v_x_2693_);
return v_res_2694_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_classifyWeekdayText(lean_object* v_x_2698_){
_start:
{
lean_object* v___x_2699_; uint8_t v___x_2700_; 
v___x_2699_ = lean_unsigned_to_nat(6u);
v___x_2700_ = lean_nat_dec_eq(v_x_2698_, v___x_2699_);
if (v___x_2700_ == 0)
{
lean_object* v___x_2701_; 
v___x_2701_ = l_Std_Time_Text_classify(v_x_2698_);
return v___x_2701_;
}
else
{
lean_object* v___x_2702_; 
v___x_2702_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_classifyWeekdayText___closed__0));
return v___x_2702_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_classifyWeekdayText___boxed(lean_object* v_x_2703_){
_start:
{
lean_object* v_res_2704_; 
v_res_2704_ = l___private_Std_Time_Format_Modifier_0__Std_Time_classifyWeekdayText(v_x_2703_);
lean_dec(v_x_2703_);
return v_res_2704_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseWeekdayText(lean_object* v_constructor_2706_, lean_object* v_p_2707_, lean_object* v_a_2708_){
_start:
{
lean_object* v___x_2709_; lean_object* v___x_2710_; 
v___x_2709_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_parseWeekdayText___closed__0));
v___x_2710_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg(v_constructor_2706_, v___x_2709_, v_p_2707_, v_a_2708_);
return v___x_2710_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseFraction(lean_object* v_constructor_2712_, lean_object* v_p_2713_, lean_object* v_a_2714_){
_start:
{
lean_object* v___x_2715_; lean_object* v___x_2716_; 
v___x_2715_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_parseFraction___closed__0));
v___x_2716_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg(v_constructor_2712_, v___x_2715_, v_p_2713_, v_a_2714_);
return v___x_2716_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseNumber(lean_object* v_constructor_2717_, lean_object* v_p_2718_, lean_object* v_a_2719_){
_start:
{
lean_object* v___x_2720_; lean_object* v___x_2721_; lean_object* v___x_2722_; 
v___x_2720_ = lean_string_length(v_p_2718_);
v___x_2721_ = lean_apply_1(v_constructor_2717_, v___x_2720_);
v___x_2722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2722_, 0, v_a_2719_);
lean_ctor_set(v___x_2722_, 1, v___x_2721_);
return v___x_2722_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseNumber___boxed(lean_object* v_constructor_2723_, lean_object* v_p_2724_, lean_object* v_a_2725_){
_start:
{
lean_object* v_res_2726_; 
v_res_2726_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseNumber(v_constructor_2723_, v_p_2724_, v_a_2725_);
lean_dec_ref(v_p_2724_);
return v_res_2726_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseYear(lean_object* v_constructor_2728_, lean_object* v_p_2729_, lean_object* v_a_2730_){
_start:
{
lean_object* v___x_2731_; lean_object* v___x_2732_; 
v___x_2731_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_parseYear___closed__0));
v___x_2732_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg(v_constructor_2728_, v___x_2731_, v_p_2729_, v_a_2730_);
return v___x_2732_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseOffsetX(lean_object* v_constructor_2734_, lean_object* v_p_2735_, lean_object* v_a_2736_){
_start:
{
lean_object* v___x_2737_; lean_object* v___x_2738_; 
v___x_2737_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_parseOffsetX___closed__0));
v___x_2738_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg(v_constructor_2734_, v___x_2737_, v_p_2735_, v_a_2736_);
return v___x_2738_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseOffsetZ(lean_object* v_constructor_2740_, lean_object* v_p_2741_, lean_object* v_a_2742_){
_start:
{
lean_object* v___x_2743_; lean_object* v___x_2744_; 
v___x_2743_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_parseOffsetZ___closed__0));
v___x_2744_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg(v_constructor_2740_, v___x_2743_, v_p_2741_, v_a_2742_);
return v___x_2744_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseOffsetO(lean_object* v_constructor_2746_, lean_object* v_p_2747_, lean_object* v_a_2748_){
_start:
{
lean_object* v___x_2749_; lean_object* v___x_2750_; 
v___x_2749_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_parseOffsetO___closed__0));
v___x_2750_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg(v_constructor_2746_, v___x_2749_, v_p_2747_, v_a_2748_);
return v___x_2750_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseZoneId(lean_object* v_p_2756_, lean_object* v_a_2757_){
_start:
{
lean_object* v___x_2758_; lean_object* v___x_2759_; uint8_t v___x_2760_; 
v___x_2758_ = lean_string_length(v_p_2756_);
v___x_2759_ = lean_unsigned_to_nat(1u);
v___x_2760_ = lean_nat_dec_eq(v___x_2758_, v___x_2759_);
if (v___x_2760_ == 0)
{
lean_object* v___x_2761_; uint8_t v___x_2762_; 
v___x_2761_ = lean_unsigned_to_nat(2u);
v___x_2762_ = lean_nat_dec_eq(v___x_2758_, v___x_2761_);
if (v___x_2762_ == 0)
{
lean_object* v___x_2763_; uint32_t v___y_2765_; lean_object* v___x_2773_; lean_object* v___x_2774_; lean_object* v___x_2775_; lean_object* v___x_2776_; 
v___x_2763_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg___closed__0));
v___x_2773_ = lean_unsigned_to_nat(0u);
v___x_2774_ = lean_string_utf8_byte_size(v_p_2756_);
v___x_2775_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2775_, 0, v_p_2756_);
lean_ctor_set(v___x_2775_, 1, v___x_2773_);
lean_ctor_set(v___x_2775_, 2, v___x_2774_);
v___x_2776_ = l_String_Slice_Pos_get_x3f(v___x_2775_, v___x_2773_);
lean_dec_ref_known(v___x_2775_, 3);
if (lean_obj_tag(v___x_2776_) == 0)
{
uint32_t v___x_2777_; 
v___x_2777_ = 65;
v___y_2765_ = v___x_2777_;
goto v___jp_2764_;
}
else
{
lean_object* v_val_2778_; uint32_t v___x_2779_; 
v_val_2778_ = lean_ctor_get(v___x_2776_, 0);
lean_inc(v_val_2778_);
lean_dec_ref_known(v___x_2776_, 1);
v___x_2779_ = lean_unbox_uint32(v_val_2778_);
lean_dec(v_val_2778_);
v___y_2765_ = v___x_2779_;
goto v___jp_2764_;
}
v___jp_2764_:
{
lean_object* v___x_2766_; lean_object* v___x_2767_; lean_object* v___x_2768_; lean_object* v___x_2769_; lean_object* v___x_2770_; lean_object* v___x_2771_; lean_object* v___x_2772_; 
v___x_2766_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg___closed__1));
v___x_2767_ = lean_string_push(v___x_2766_, v___y_2765_);
v___x_2768_ = lean_string_append(v___x_2763_, v___x_2767_);
lean_dec_ref(v___x_2767_);
v___x_2769_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_parseZoneId___closed__0));
v___x_2770_ = lean_string_append(v___x_2768_, v___x_2769_);
v___x_2771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2771_, 0, v___x_2770_);
v___x_2772_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2772_, 0, v_a_2757_);
lean_ctor_set(v___x_2772_, 1, v___x_2771_);
return v___x_2772_;
}
}
else
{
lean_object* v___x_2780_; lean_object* v___x_2781_; 
lean_dec_ref(v_p_2756_);
v___x_2780_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_parseZoneId___closed__1));
v___x_2781_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2781_, 0, v_a_2757_);
lean_ctor_set(v___x_2781_, 1, v___x_2780_);
return v___x_2781_;
}
}
else
{
lean_object* v___x_2782_; lean_object* v___x_2783_; 
lean_dec_ref(v_p_2756_);
v___x_2782_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_parseZoneId___closed__2));
v___x_2783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2783_, 0, v_a_2757_);
lean_ctor_set(v___x_2783_, 1, v___x_2782_);
return v___x_2783_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseNumberText(lean_object* v_constructor_2785_, lean_object* v_p_2786_, lean_object* v_a_2787_){
_start:
{
lean_object* v___x_2788_; lean_object* v___x_2789_; 
v___x_2788_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_parseNumberText___closed__0));
v___x_2789_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg(v_constructor_2785_, v___x_2788_, v_p_2786_, v_a_2787_);
return v___x_2789_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_classifyWeekdayNumberText(lean_object* v_x_2795_){
_start:
{
lean_object* v___x_2796_; uint8_t v___x_2797_; 
v___x_2796_ = lean_unsigned_to_nat(3u);
v___x_2797_ = lean_nat_dec_lt(v_x_2795_, v___x_2796_);
if (v___x_2797_ == 0)
{
lean_object* v___x_2798_; uint8_t v___x_2799_; 
v___x_2798_ = lean_unsigned_to_nat(6u);
v___x_2799_ = lean_nat_dec_eq(v_x_2795_, v___x_2798_);
if (v___x_2799_ == 0)
{
lean_object* v___x_2800_; 
v___x_2800_ = l_Std_Time_Text_classify(v_x_2795_);
lean_dec(v_x_2795_);
if (lean_obj_tag(v___x_2800_) == 0)
{
lean_object* v___x_2801_; 
v___x_2801_ = lean_box(0);
return v___x_2801_;
}
else
{
lean_object* v_val_2802_; lean_object* v___x_2804_; uint8_t v_isShared_2805_; uint8_t v_isSharedCheck_2810_; 
v_val_2802_ = lean_ctor_get(v___x_2800_, 0);
v_isSharedCheck_2810_ = !lean_is_exclusive(v___x_2800_);
if (v_isSharedCheck_2810_ == 0)
{
v___x_2804_ = v___x_2800_;
v_isShared_2805_ = v_isSharedCheck_2810_;
goto v_resetjp_2803_;
}
else
{
lean_inc(v_val_2802_);
lean_dec(v___x_2800_);
v___x_2804_ = lean_box(0);
v_isShared_2805_ = v_isSharedCheck_2810_;
goto v_resetjp_2803_;
}
v_resetjp_2803_:
{
lean_object* v___x_2806_; lean_object* v___x_2808_; 
v___x_2806_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2806_, 0, v_val_2802_);
if (v_isShared_2805_ == 0)
{
lean_ctor_set(v___x_2804_, 0, v___x_2806_);
v___x_2808_ = v___x_2804_;
goto v_reusejp_2807_;
}
else
{
lean_object* v_reuseFailAlloc_2809_; 
v_reuseFailAlloc_2809_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2809_, 0, v___x_2806_);
v___x_2808_ = v_reuseFailAlloc_2809_;
goto v_reusejp_2807_;
}
v_reusejp_2807_:
{
return v___x_2808_;
}
}
}
}
else
{
lean_object* v___x_2811_; 
lean_dec(v_x_2795_);
v___x_2811_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_classifyWeekdayNumberText___closed__1));
return v___x_2811_;
}
}
else
{
lean_object* v___x_2812_; lean_object* v___x_2813_; 
v___x_2812_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2812_, 0, v_x_2795_);
v___x_2813_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2813_, 0, v___x_2812_);
return v___x_2813_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseWeekdayNumberText(lean_object* v_constructor_2815_, lean_object* v_p_2816_, lean_object* v_a_2817_){
_start:
{
lean_object* v___x_2818_; lean_object* v___x_2819_; 
v___x_2818_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_parseWeekdayNumberText___closed__0));
v___x_2819_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg(v_constructor_2815_, v___x_2818_, v_p_2816_, v_a_2817_);
return v___x_2819_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_classifyStandaloneWeekdayNumberText(lean_object* v_x_2824_){
_start:
{
lean_object* v___x_2825_; uint8_t v___x_2826_; 
v___x_2825_ = lean_unsigned_to_nat(1u);
v___x_2826_ = lean_nat_dec_eq(v_x_2824_, v___x_2825_);
if (v___x_2826_ == 0)
{
lean_object* v___x_2827_; uint8_t v___x_2828_; 
v___x_2827_ = lean_unsigned_to_nat(6u);
v___x_2828_ = lean_nat_dec_eq(v_x_2824_, v___x_2827_);
if (v___x_2828_ == 0)
{
lean_object* v___x_2829_; uint8_t v___x_2830_; 
v___x_2829_ = lean_unsigned_to_nat(3u);
v___x_2830_ = lean_nat_dec_le(v___x_2829_, v_x_2824_);
if (v___x_2830_ == 0)
{
lean_object* v___x_2831_; 
v___x_2831_ = lean_box(0);
return v___x_2831_;
}
else
{
lean_object* v___x_2832_; 
v___x_2832_ = l_Std_Time_Text_classify(v_x_2824_);
if (lean_obj_tag(v___x_2832_) == 0)
{
lean_object* v___x_2833_; 
v___x_2833_ = lean_box(0);
return v___x_2833_;
}
else
{
lean_object* v_val_2834_; lean_object* v___x_2836_; uint8_t v_isShared_2837_; uint8_t v_isSharedCheck_2842_; 
v_val_2834_ = lean_ctor_get(v___x_2832_, 0);
v_isSharedCheck_2842_ = !lean_is_exclusive(v___x_2832_);
if (v_isSharedCheck_2842_ == 0)
{
v___x_2836_ = v___x_2832_;
v_isShared_2837_ = v_isSharedCheck_2842_;
goto v_resetjp_2835_;
}
else
{
lean_inc(v_val_2834_);
lean_dec(v___x_2832_);
v___x_2836_ = lean_box(0);
v_isShared_2837_ = v_isSharedCheck_2842_;
goto v_resetjp_2835_;
}
v_resetjp_2835_:
{
lean_object* v___x_2838_; lean_object* v___x_2840_; 
v___x_2838_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2838_, 0, v_val_2834_);
if (v_isShared_2837_ == 0)
{
lean_ctor_set(v___x_2836_, 0, v___x_2838_);
v___x_2840_ = v___x_2836_;
goto v_reusejp_2839_;
}
else
{
lean_object* v_reuseFailAlloc_2841_; 
v_reuseFailAlloc_2841_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2841_, 0, v___x_2838_);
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
}
else
{
lean_object* v___x_2843_; 
v___x_2843_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_classifyWeekdayNumberText___closed__1));
return v___x_2843_;
}
}
else
{
lean_object* v___x_2844_; 
v___x_2844_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_classifyStandaloneWeekdayNumberText___closed__1));
return v___x_2844_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_classifyStandaloneWeekdayNumberText___boxed(lean_object* v_x_2845_){
_start:
{
lean_object* v_res_2846_; 
v_res_2846_ = l___private_Std_Time_Format_Modifier_0__Std_Time_classifyStandaloneWeekdayNumberText(v_x_2845_);
lean_dec(v_x_2845_);
return v_res_2846_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseStandaloneWeekdayNumberText(lean_object* v_constructor_2848_, lean_object* v_p_2849_, lean_object* v_a_2850_){
_start:
{
lean_object* v___x_2851_; lean_object* v___x_2852_; 
v___x_2851_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_parseStandaloneWeekdayNumberText___closed__0));
v___x_2852_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg(v_constructor_2848_, v___x_2851_, v_p_2849_, v_a_2850_);
return v___x_2852_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseAMPM___lam__0(uint8_t v_presentation_2853_){
_start:
{
lean_object* v___x_2854_; 
v___x_2854_ = lean_alloc_ctor(16, 0, 1);
lean_ctor_set_uint8(v___x_2854_, 0, v_presentation_2853_);
return v___x_2854_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseAMPM___lam__0___boxed(lean_object* v_presentation_2855_){
_start:
{
uint8_t v_presentation_boxed_2856_; lean_object* v_res_2857_; 
v_presentation_boxed_2856_ = lean_unbox(v_presentation_2855_);
v_res_2857_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseAMPM___lam__0(v_presentation_boxed_2856_);
return v_res_2857_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseAMPM(lean_object* v_p_2859_, lean_object* v_a_2860_){
_start:
{
lean_object* v___f_2861_; lean_object* v___x_2862_; 
v___f_2861_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_parseAMPM___closed__0));
v___x_2862_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseText(v___f_2861_, v_p_2859_, v_a_2860_);
return v___x_2862_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseDayPeriod___lam__0(uint8_t v_presentation_2863_){
_start:
{
lean_object* v___x_2864_; 
v___x_2864_ = lean_alloc_ctor(17, 0, 1);
lean_ctor_set_uint8(v___x_2864_, 0, v_presentation_2863_);
return v___x_2864_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseDayPeriod___lam__0___boxed(lean_object* v_presentation_2865_){
_start:
{
uint8_t v_presentation_boxed_2866_; lean_object* v_res_2867_; 
v_presentation_boxed_2866_ = lean_unbox(v_presentation_2865_);
v_res_2867_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseDayPeriod___lam__0(v_presentation_boxed_2866_);
return v_res_2867_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseDayPeriod(lean_object* v_p_2869_, lean_object* v_a_2870_){
_start:
{
lean_object* v___f_2871_; lean_object* v___x_2872_; 
v___f_2871_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_parseDayPeriod___closed__0));
v___x_2872_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseText(v___f_2871_, v_p_2869_, v_a_2870_);
return v___x_2872_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseBPeriod___lam__0(uint8_t v_presentation_2873_){
_start:
{
lean_object* v___x_2874_; 
v___x_2874_ = lean_alloc_ctor(18, 0, 1);
lean_ctor_set_uint8(v___x_2874_, 0, v_presentation_2873_);
return v___x_2874_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseBPeriod___lam__0___boxed(lean_object* v_presentation_2875_){
_start:
{
uint8_t v_presentation_boxed_2876_; lean_object* v_res_2877_; 
v_presentation_boxed_2876_ = lean_unbox(v_presentation_2875_);
v_res_2877_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseBPeriod___lam__0(v_presentation_boxed_2876_);
return v_res_2877_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseBPeriod(lean_object* v_p_2879_, lean_object* v_a_2880_){
_start:
{
lean_object* v___f_2881_; lean_object* v___x_2882_; 
v___f_2881_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_parseBPeriod___closed__0));
v___x_2882_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseText(v___f_2881_, v_p_2879_, v_a_2880_);
return v___x_2882_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Modifier_0__Std_Time_parseZoneName(lean_object* v_constructor_2883_, lean_object* v_p_2884_, lean_object* v_a_2885_){
_start:
{
lean_object* v___y_2887_; uint32_t v___y_2888_; lean_object* v_len_2896_; uint32_t v___y_2898_; lean_object* v___x_2911_; lean_object* v___x_2912_; lean_object* v___x_2913_; lean_object* v___x_2914_; 
v_len_2896_ = lean_string_length(v_p_2884_);
v___x_2911_ = lean_unsigned_to_nat(0u);
v___x_2912_ = lean_string_utf8_byte_size(v_p_2884_);
lean_inc_ref(v_p_2884_);
v___x_2913_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2913_, 0, v_p_2884_);
lean_ctor_set(v___x_2913_, 1, v___x_2911_);
lean_ctor_set(v___x_2913_, 2, v___x_2912_);
v___x_2914_ = l_String_Slice_Pos_get_x3f(v___x_2913_, v___x_2911_);
lean_dec_ref_known(v___x_2913_, 3);
if (lean_obj_tag(v___x_2914_) == 0)
{
uint32_t v___x_2915_; 
v___x_2915_ = 65;
v___y_2898_ = v___x_2915_;
goto v___jp_2897_;
}
else
{
lean_object* v_val_2916_; uint32_t v___x_2917_; 
v_val_2916_ = lean_ctor_get(v___x_2914_, 0);
lean_inc(v_val_2916_);
lean_dec_ref_known(v___x_2914_, 1);
v___x_2917_ = lean_unbox_uint32(v_val_2916_);
lean_dec(v_val_2916_);
v___y_2898_ = v___x_2917_;
goto v___jp_2897_;
}
v___jp_2886_:
{
lean_object* v___x_2889_; lean_object* v___x_2890_; lean_object* v___x_2891_; lean_object* v___x_2892_; lean_object* v___x_2893_; lean_object* v___x_2894_; lean_object* v___x_2895_; 
v___x_2889_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg___closed__1));
v___x_2890_ = lean_string_push(v___x_2889_, v___y_2888_);
lean_inc_ref(v___y_2887_);
v___x_2891_ = lean_string_append(v___y_2887_, v___x_2890_);
lean_dec_ref(v___x_2890_);
v___x_2892_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg___closed__2));
v___x_2893_ = lean_string_append(v___x_2891_, v___x_2892_);
v___x_2894_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2894_, 0, v___x_2893_);
v___x_2895_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2895_, 0, v_a_2885_);
lean_ctor_set(v___x_2895_, 1, v___x_2894_);
return v___x_2895_;
}
v___jp_2897_:
{
lean_object* v___x_2899_; 
v___x_2899_ = l_Std_Time_ZoneName_classify(v___y_2898_, v_len_2896_);
if (lean_obj_tag(v___x_2899_) == 0)
{
lean_object* v___x_2900_; lean_object* v___x_2901_; lean_object* v___x_2902_; lean_object* v___x_2903_; lean_object* v___x_2904_; 
lean_dec_ref(v_constructor_2883_);
v___x_2900_ = ((lean_object*)(l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg___closed__0));
v___x_2901_ = lean_unsigned_to_nat(0u);
v___x_2902_ = lean_string_utf8_byte_size(v_p_2884_);
v___x_2903_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2903_, 0, v_p_2884_);
lean_ctor_set(v___x_2903_, 1, v___x_2901_);
lean_ctor_set(v___x_2903_, 2, v___x_2902_);
v___x_2904_ = l_String_Slice_Pos_get_x3f(v___x_2903_, v___x_2901_);
lean_dec_ref_known(v___x_2903_, 3);
if (lean_obj_tag(v___x_2904_) == 0)
{
uint32_t v___x_2905_; 
v___x_2905_ = 65;
v___y_2887_ = v___x_2900_;
v___y_2888_ = v___x_2905_;
goto v___jp_2886_;
}
else
{
lean_object* v_val_2906_; uint32_t v___x_2907_; 
v_val_2906_ = lean_ctor_get(v___x_2904_, 0);
lean_inc(v_val_2906_);
lean_dec_ref_known(v___x_2904_, 1);
v___x_2907_ = lean_unbox_uint32(v_val_2906_);
lean_dec(v_val_2906_);
v___y_2887_ = v___x_2900_;
v___y_2888_ = v___x_2907_;
goto v___jp_2886_;
}
}
else
{
lean_object* v_val_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; 
lean_dec_ref(v_p_2884_);
v_val_2908_ = lean_ctor_get(v___x_2899_, 0);
lean_inc(v_val_2908_);
lean_dec_ref_known(v___x_2899_, 1);
v___x_2909_ = lean_apply_1(v_constructor_2883_, v_val_2908_);
v___x_2910_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2910_, 0, v_a_2885_);
lean_ctor_set(v___x_2910_, 1, v___x_2909_);
return v___x_2910_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__0(uint8_t v_presentation_2918_){
_start:
{
lean_object* v___x_2919_; 
v___x_2919_ = lean_alloc_ctor(35, 0, 1);
lean_ctor_set_uint8(v___x_2919_, 0, v_presentation_2918_);
return v___x_2919_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__0___boxed(lean_object* v_presentation_2920_){
_start:
{
uint8_t v_presentation_boxed_2921_; lean_object* v_res_2922_; 
v_presentation_boxed_2921_ = lean_unbox(v_presentation_2920_);
v_res_2922_ = l_Std_Time_parseModifier___lam__0(v_presentation_boxed_2921_);
return v_res_2922_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__1(uint8_t v_presentation_2923_){
_start:
{
lean_object* v___x_2924_; 
v___x_2924_ = lean_alloc_ctor(34, 0, 1);
lean_ctor_set_uint8(v___x_2924_, 0, v_presentation_2923_);
return v___x_2924_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__1___boxed(lean_object* v_presentation_2925_){
_start:
{
uint8_t v_presentation_boxed_2926_; lean_object* v_res_2927_; 
v_presentation_boxed_2926_ = lean_unbox(v_presentation_2925_);
v_res_2927_ = l_Std_Time_parseModifier___lam__1(v_presentation_boxed_2926_);
return v_res_2927_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__2(uint8_t v_presentation_2928_){
_start:
{
lean_object* v___x_2929_; 
v___x_2929_ = lean_alloc_ctor(33, 0, 1);
lean_ctor_set_uint8(v___x_2929_, 0, v_presentation_2928_);
return v___x_2929_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__2___boxed(lean_object* v_presentation_2930_){
_start:
{
uint8_t v_presentation_boxed_2931_; lean_object* v_res_2932_; 
v_presentation_boxed_2931_ = lean_unbox(v_presentation_2930_);
v_res_2932_ = l_Std_Time_parseModifier___lam__2(v_presentation_boxed_2931_);
return v_res_2932_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__3(uint8_t v_presentation_2933_){
_start:
{
lean_object* v___x_2934_; 
v___x_2934_ = lean_alloc_ctor(32, 0, 1);
lean_ctor_set_uint8(v___x_2934_, 0, v_presentation_2933_);
return v___x_2934_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__3___boxed(lean_object* v_presentation_2935_){
_start:
{
uint8_t v_presentation_boxed_2936_; lean_object* v_res_2937_; 
v_presentation_boxed_2936_ = lean_unbox(v_presentation_2935_);
v_res_2937_ = l_Std_Time_parseModifier___lam__3(v_presentation_boxed_2936_);
return v_res_2937_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__4(uint8_t v_presentation_2938_){
_start:
{
lean_object* v___x_2939_; 
v___x_2939_ = lean_alloc_ctor(31, 0, 1);
lean_ctor_set_uint8(v___x_2939_, 0, v_presentation_2938_);
return v___x_2939_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__4___boxed(lean_object* v_presentation_2940_){
_start:
{
uint8_t v_presentation_boxed_2941_; lean_object* v_res_2942_; 
v_presentation_boxed_2941_ = lean_unbox(v_presentation_2940_);
v_res_2942_ = l_Std_Time_parseModifier___lam__4(v_presentation_boxed_2941_);
return v_res_2942_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__5(uint8_t v_presentation_2943_){
_start:
{
lean_object* v___x_2944_; 
v___x_2944_ = lean_alloc_ctor(30, 0, 1);
lean_ctor_set_uint8(v___x_2944_, 0, v_presentation_2943_);
return v___x_2944_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__5___boxed(lean_object* v_presentation_2945_){
_start:
{
uint8_t v_presentation_boxed_2946_; lean_object* v_res_2947_; 
v_presentation_boxed_2946_ = lean_unbox(v_presentation_2945_);
v_res_2947_ = l_Std_Time_parseModifier___lam__5(v_presentation_boxed_2946_);
return v_res_2947_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__6(lean_object* v_presentation_2948_){
_start:
{
lean_object* v___x_2949_; 
v___x_2949_ = lean_alloc_ctor(28, 1, 0);
lean_ctor_set(v___x_2949_, 0, v_presentation_2948_);
return v___x_2949_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__7(lean_object* v_presentation_2950_){
_start:
{
lean_object* v___x_2951_; 
v___x_2951_ = lean_alloc_ctor(27, 1, 0);
lean_ctor_set(v___x_2951_, 0, v_presentation_2950_);
return v___x_2951_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__8(lean_object* v_presentation_2952_){
_start:
{
lean_object* v___x_2953_; 
v___x_2953_ = lean_alloc_ctor(26, 1, 0);
lean_ctor_set(v___x_2953_, 0, v_presentation_2952_);
return v___x_2953_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__9(lean_object* v_presentation_2954_){
_start:
{
lean_object* v___x_2955_; 
v___x_2955_ = lean_alloc_ctor(25, 1, 0);
lean_ctor_set(v___x_2955_, 0, v_presentation_2954_);
return v___x_2955_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__10(lean_object* v_presentation_2956_){
_start:
{
lean_object* v___x_2957_; 
v___x_2957_ = lean_alloc_ctor(24, 1, 0);
lean_ctor_set(v___x_2957_, 0, v_presentation_2956_);
return v___x_2957_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__11(lean_object* v_presentation_2958_){
_start:
{
lean_object* v___x_2959_; 
v___x_2959_ = lean_alloc_ctor(23, 1, 0);
lean_ctor_set(v___x_2959_, 0, v_presentation_2958_);
return v___x_2959_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__12(lean_object* v_presentation_2960_){
_start:
{
lean_object* v___x_2961_; 
v___x_2961_ = lean_alloc_ctor(22, 1, 0);
lean_ctor_set(v___x_2961_, 0, v_presentation_2960_);
return v___x_2961_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__13(lean_object* v_presentation_2962_){
_start:
{
lean_object* v___x_2963_; 
v___x_2963_ = lean_alloc_ctor(21, 1, 0);
lean_ctor_set(v___x_2963_, 0, v_presentation_2962_);
return v___x_2963_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__14(lean_object* v_presentation_2964_){
_start:
{
lean_object* v___x_2965_; 
v___x_2965_ = lean_alloc_ctor(20, 1, 0);
lean_ctor_set(v___x_2965_, 0, v_presentation_2964_);
return v___x_2965_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__15(lean_object* v_presentation_2966_){
_start:
{
lean_object* v___x_2967_; 
v___x_2967_ = lean_alloc_ctor(19, 1, 0);
lean_ctor_set(v___x_2967_, 0, v_presentation_2966_);
return v___x_2967_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__16(lean_object* v_presentation_2968_){
_start:
{
lean_object* v___x_2969_; 
v___x_2969_ = lean_alloc_ctor(15, 1, 0);
lean_ctor_set(v___x_2969_, 0, v_presentation_2968_);
return v___x_2969_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__17(lean_object* v_presentation_2970_){
_start:
{
lean_object* v___x_2971_; 
v___x_2971_ = lean_alloc_ctor(14, 1, 0);
lean_ctor_set(v___x_2971_, 0, v_presentation_2970_);
return v___x_2971_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__18(lean_object* v_presentation_2972_){
_start:
{
lean_object* v___x_2973_; 
v___x_2973_ = lean_alloc_ctor(13, 1, 0);
lean_ctor_set(v___x_2973_, 0, v_presentation_2972_);
return v___x_2973_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__19(uint8_t v_presentation_2974_){
_start:
{
lean_object* v___x_2975_; 
v___x_2975_ = lean_alloc_ctor(12, 0, 1);
lean_ctor_set_uint8(v___x_2975_, 0, v_presentation_2974_);
return v___x_2975_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__19___boxed(lean_object* v_presentation_2976_){
_start:
{
uint8_t v_presentation_boxed_2977_; lean_object* v_res_2978_; 
v_presentation_boxed_2977_ = lean_unbox(v_presentation_2976_);
v_res_2978_ = l_Std_Time_parseModifier___lam__19(v_presentation_boxed_2977_);
return v_res_2978_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__20(lean_object* v_presentation_2979_){
_start:
{
lean_object* v___x_2980_; 
v___x_2980_ = lean_alloc_ctor(11, 1, 0);
lean_ctor_set(v___x_2980_, 0, v_presentation_2979_);
return v___x_2980_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__21(lean_object* v_presentation_2981_){
_start:
{
lean_object* v___x_2982_; 
v___x_2982_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v___x_2982_, 0, v_presentation_2981_);
return v___x_2982_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__22(lean_object* v_presentation_2983_){
_start:
{
lean_object* v___x_2984_; 
v___x_2984_ = lean_alloc_ctor(8, 1, 0);
lean_ctor_set(v___x_2984_, 0, v_presentation_2983_);
return v___x_2984_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__23(lean_object* v_presentation_2985_){
_start:
{
lean_object* v___x_2986_; 
v___x_2986_ = lean_alloc_ctor(7, 1, 0);
lean_ctor_set(v___x_2986_, 0, v_presentation_2985_);
return v___x_2986_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__24(lean_object* v_presentation_2987_){
_start:
{
lean_object* v___x_2988_; 
v___x_2988_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v___x_2988_, 0, v_presentation_2987_);
return v___x_2988_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__25(lean_object* v_presentation_2989_){
_start:
{
lean_object* v___x_2990_; 
v___x_2990_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_2990_, 0, v_presentation_2989_);
return v___x_2990_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__26(lean_object* v_presentation_2991_){
_start:
{
lean_object* v___x_2992_; 
v___x_2992_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2992_, 0, v_presentation_2991_);
return v___x_2992_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__27(lean_object* v_presentation_2993_){
_start:
{
lean_object* v___x_2994_; 
v___x_2994_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2994_, 0, v_presentation_2993_);
return v___x_2994_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__28(lean_object* v_presentation_2995_){
_start:
{
lean_object* v___x_2996_; 
v___x_2996_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2996_, 0, v_presentation_2995_);
return v___x_2996_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__29(lean_object* v_presentation_2997_){
_start:
{
lean_object* v___x_2998_; 
v___x_2998_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v___x_2998_, 0, v_presentation_2997_);
return v___x_2998_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__30(lean_object* v_presentation_2999_){
_start:
{
lean_object* v___x_3000_; 
v___x_3000_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3000_, 0, v_presentation_2999_);
return v___x_3000_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__31(uint8_t v_presentation_3001_){
_start:
{
lean_object* v___x_3002_; 
v___x_3002_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_3002_, 0, v_presentation_3001_);
return v___x_3002_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier___lam__31___boxed(lean_object* v_presentation_3003_){
_start:
{
uint8_t v_presentation_boxed_3004_; lean_object* v_res_3005_; 
v_presentation_boxed_3004_ = lean_unbox(v_presentation_3003_);
v_res_3005_ = l_Std_Time_parseModifier___lam__31(v_presentation_boxed_3004_);
return v_res_3005_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__1(lean_object* v_acc_3009_, lean_object* v_a_3010_){
_start:
{
lean_object* v_fst_3011_; lean_object* v_snd_3012_; lean_object* v_pos_3014_; lean_object* v_snd_3015_; lean_object* v_err_3016_; lean_object* v___x_3020_; uint8_t v_decide_3021_; 
v_fst_3011_ = lean_ctor_get(v_a_3010_, 0);
v_snd_3012_ = lean_ctor_get(v_a_3010_, 1);
lean_inc(v_snd_3012_);
v___x_3020_ = lean_string_utf8_byte_size(v_fst_3011_);
v_decide_3021_ = lean_nat_dec_eq(v_snd_3012_, v___x_3020_);
if (v_decide_3021_ == 0)
{
uint32_t v___x_3022_; uint32_t v_c_3023_; uint8_t v___x_3024_; 
v___x_3022_ = 120;
v_c_3023_ = lean_string_utf8_get_fast(v_fst_3011_, v_snd_3012_);
v___x_3024_ = lean_uint32_dec_eq(v_c_3023_, v___x_3022_);
if (v___x_3024_ == 0)
{
lean_object* v___x_3025_; 
v___x_3025_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__1___closed__1));
lean_inc(v_snd_3012_);
v_pos_3014_ = v_a_3010_;
v_snd_3015_ = v_snd_3012_;
v_err_3016_ = v___x_3025_;
goto v___jp_3013_;
}
else
{
lean_object* v___x_3027_; uint8_t v_isShared_3028_; uint8_t v_isSharedCheck_3035_; 
lean_inc(v_fst_3011_);
v_isSharedCheck_3035_ = !lean_is_exclusive(v_a_3010_);
if (v_isSharedCheck_3035_ == 0)
{
lean_object* v_unused_3036_; lean_object* v_unused_3037_; 
v_unused_3036_ = lean_ctor_get(v_a_3010_, 1);
lean_dec(v_unused_3036_);
v_unused_3037_ = lean_ctor_get(v_a_3010_, 0);
lean_dec(v_unused_3037_);
v___x_3027_ = v_a_3010_;
v_isShared_3028_ = v_isSharedCheck_3035_;
goto v_resetjp_3026_;
}
else
{
lean_dec(v_a_3010_);
v___x_3027_ = lean_box(0);
v_isShared_3028_ = v_isSharedCheck_3035_;
goto v_resetjp_3026_;
}
v_resetjp_3026_:
{
lean_object* v___x_3029_; lean_object* v_it_x27_3031_; 
v___x_3029_ = lean_string_utf8_next_fast(v_fst_3011_, v_snd_3012_);
lean_dec(v_snd_3012_);
if (v_isShared_3028_ == 0)
{
lean_ctor_set(v___x_3027_, 1, v___x_3029_);
v_it_x27_3031_ = v___x_3027_;
goto v_reusejp_3030_;
}
else
{
lean_object* v_reuseFailAlloc_3034_; 
v_reuseFailAlloc_3034_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3034_, 0, v_fst_3011_);
lean_ctor_set(v_reuseFailAlloc_3034_, 1, v___x_3029_);
v_it_x27_3031_ = v_reuseFailAlloc_3034_;
goto v_reusejp_3030_;
}
v_reusejp_3030_:
{
lean_object* v___x_3032_; 
v___x_3032_ = lean_string_push(v_acc_3009_, v___x_3022_);
v_acc_3009_ = v___x_3032_;
v_a_3010_ = v_it_x27_3031_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3038_; 
v___x_3038_ = lean_box(0);
lean_inc(v_snd_3012_);
v_pos_3014_ = v_a_3010_;
v_snd_3015_ = v_snd_3012_;
v_err_3016_ = v___x_3038_;
goto v___jp_3013_;
}
v___jp_3013_:
{
uint8_t v_decide_3017_; 
v_decide_3017_ = lean_nat_dec_eq(v_snd_3012_, v_snd_3015_);
lean_dec(v_snd_3015_);
lean_dec(v_snd_3012_);
if (v_decide_3017_ == 0)
{
lean_object* v___x_3018_; 
lean_dec_ref(v_acc_3009_);
lean_inc(v_err_3016_);
v___x_3018_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3018_, 0, v_pos_3014_);
lean_ctor_set(v___x_3018_, 1, v_err_3016_);
return v___x_3018_;
}
else
{
lean_object* v___x_3019_; 
v___x_3019_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3019_, 0, v_pos_3014_);
lean_ctor_set(v___x_3019_, 1, v_acc_3009_);
return v___x_3019_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__33(lean_object* v_acc_3042_, lean_object* v_a_3043_){
_start:
{
lean_object* v_fst_3044_; lean_object* v_snd_3045_; lean_object* v_pos_3047_; lean_object* v_snd_3048_; lean_object* v_err_3049_; lean_object* v___x_3053_; uint8_t v_decide_3054_; 
v_fst_3044_ = lean_ctor_get(v_a_3043_, 0);
v_snd_3045_ = lean_ctor_get(v_a_3043_, 1);
lean_inc(v_snd_3045_);
v___x_3053_ = lean_string_utf8_byte_size(v_fst_3044_);
v_decide_3054_ = lean_nat_dec_eq(v_snd_3045_, v___x_3053_);
if (v_decide_3054_ == 0)
{
uint32_t v___x_3055_; uint32_t v_c_3056_; uint8_t v___x_3057_; 
v___x_3055_ = 89;
v_c_3056_ = lean_string_utf8_get_fast(v_fst_3044_, v_snd_3045_);
v___x_3057_ = lean_uint32_dec_eq(v_c_3056_, v___x_3055_);
if (v___x_3057_ == 0)
{
lean_object* v___x_3058_; 
v___x_3058_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__33___closed__1));
lean_inc(v_snd_3045_);
v_pos_3047_ = v_a_3043_;
v_snd_3048_ = v_snd_3045_;
v_err_3049_ = v___x_3058_;
goto v___jp_3046_;
}
else
{
lean_object* v___x_3060_; uint8_t v_isShared_3061_; uint8_t v_isSharedCheck_3068_; 
lean_inc(v_fst_3044_);
v_isSharedCheck_3068_ = !lean_is_exclusive(v_a_3043_);
if (v_isSharedCheck_3068_ == 0)
{
lean_object* v_unused_3069_; lean_object* v_unused_3070_; 
v_unused_3069_ = lean_ctor_get(v_a_3043_, 1);
lean_dec(v_unused_3069_);
v_unused_3070_ = lean_ctor_get(v_a_3043_, 0);
lean_dec(v_unused_3070_);
v___x_3060_ = v_a_3043_;
v_isShared_3061_ = v_isSharedCheck_3068_;
goto v_resetjp_3059_;
}
else
{
lean_dec(v_a_3043_);
v___x_3060_ = lean_box(0);
v_isShared_3061_ = v_isSharedCheck_3068_;
goto v_resetjp_3059_;
}
v_resetjp_3059_:
{
lean_object* v___x_3062_; lean_object* v_it_x27_3064_; 
v___x_3062_ = lean_string_utf8_next_fast(v_fst_3044_, v_snd_3045_);
lean_dec(v_snd_3045_);
if (v_isShared_3061_ == 0)
{
lean_ctor_set(v___x_3060_, 1, v___x_3062_);
v_it_x27_3064_ = v___x_3060_;
goto v_reusejp_3063_;
}
else
{
lean_object* v_reuseFailAlloc_3067_; 
v_reuseFailAlloc_3067_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3067_, 0, v_fst_3044_);
lean_ctor_set(v_reuseFailAlloc_3067_, 1, v___x_3062_);
v_it_x27_3064_ = v_reuseFailAlloc_3067_;
goto v_reusejp_3063_;
}
v_reusejp_3063_:
{
lean_object* v___x_3065_; 
v___x_3065_ = lean_string_push(v_acc_3042_, v___x_3055_);
v_acc_3042_ = v___x_3065_;
v_a_3043_ = v_it_x27_3064_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3071_; 
v___x_3071_ = lean_box(0);
lean_inc(v_snd_3045_);
v_pos_3047_ = v_a_3043_;
v_snd_3048_ = v_snd_3045_;
v_err_3049_ = v___x_3071_;
goto v___jp_3046_;
}
v___jp_3046_:
{
uint8_t v_decide_3050_; 
v_decide_3050_ = lean_nat_dec_eq(v_snd_3045_, v_snd_3048_);
lean_dec(v_snd_3048_);
lean_dec(v_snd_3045_);
if (v_decide_3050_ == 0)
{
lean_object* v___x_3051_; 
lean_dec_ref(v_acc_3042_);
lean_inc(v_err_3049_);
v___x_3051_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3051_, 0, v_pos_3047_);
lean_ctor_set(v___x_3051_, 1, v_err_3049_);
return v___x_3051_;
}
else
{
lean_object* v___x_3052_; 
v___x_3052_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3052_, 0, v_pos_3047_);
lean_ctor_set(v___x_3052_, 1, v_acc_3042_);
return v___x_3052_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__8(lean_object* v_acc_3075_, lean_object* v_a_3076_){
_start:
{
lean_object* v_fst_3077_; lean_object* v_snd_3078_; lean_object* v_pos_3080_; lean_object* v_snd_3081_; lean_object* v_err_3082_; lean_object* v___x_3086_; uint8_t v_decide_3087_; 
v_fst_3077_ = lean_ctor_get(v_a_3076_, 0);
v_snd_3078_ = lean_ctor_get(v_a_3076_, 1);
lean_inc(v_snd_3078_);
v___x_3086_ = lean_string_utf8_byte_size(v_fst_3077_);
v_decide_3087_ = lean_nat_dec_eq(v_snd_3078_, v___x_3086_);
if (v_decide_3087_ == 0)
{
uint32_t v___x_3088_; uint32_t v_c_3089_; uint8_t v___x_3090_; 
v___x_3088_ = 110;
v_c_3089_ = lean_string_utf8_get_fast(v_fst_3077_, v_snd_3078_);
v___x_3090_ = lean_uint32_dec_eq(v_c_3089_, v___x_3088_);
if (v___x_3090_ == 0)
{
lean_object* v___x_3091_; 
v___x_3091_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__8___closed__1));
lean_inc(v_snd_3078_);
v_pos_3080_ = v_a_3076_;
v_snd_3081_ = v_snd_3078_;
v_err_3082_ = v___x_3091_;
goto v___jp_3079_;
}
else
{
lean_object* v___x_3093_; uint8_t v_isShared_3094_; uint8_t v_isSharedCheck_3101_; 
lean_inc(v_fst_3077_);
v_isSharedCheck_3101_ = !lean_is_exclusive(v_a_3076_);
if (v_isSharedCheck_3101_ == 0)
{
lean_object* v_unused_3102_; lean_object* v_unused_3103_; 
v_unused_3102_ = lean_ctor_get(v_a_3076_, 1);
lean_dec(v_unused_3102_);
v_unused_3103_ = lean_ctor_get(v_a_3076_, 0);
lean_dec(v_unused_3103_);
v___x_3093_ = v_a_3076_;
v_isShared_3094_ = v_isSharedCheck_3101_;
goto v_resetjp_3092_;
}
else
{
lean_dec(v_a_3076_);
v___x_3093_ = lean_box(0);
v_isShared_3094_ = v_isSharedCheck_3101_;
goto v_resetjp_3092_;
}
v_resetjp_3092_:
{
lean_object* v___x_3095_; lean_object* v_it_x27_3097_; 
v___x_3095_ = lean_string_utf8_next_fast(v_fst_3077_, v_snd_3078_);
lean_dec(v_snd_3078_);
if (v_isShared_3094_ == 0)
{
lean_ctor_set(v___x_3093_, 1, v___x_3095_);
v_it_x27_3097_ = v___x_3093_;
goto v_reusejp_3096_;
}
else
{
lean_object* v_reuseFailAlloc_3100_; 
v_reuseFailAlloc_3100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3100_, 0, v_fst_3077_);
lean_ctor_set(v_reuseFailAlloc_3100_, 1, v___x_3095_);
v_it_x27_3097_ = v_reuseFailAlloc_3100_;
goto v_reusejp_3096_;
}
v_reusejp_3096_:
{
lean_object* v___x_3098_; 
v___x_3098_ = lean_string_push(v_acc_3075_, v___x_3088_);
v_acc_3075_ = v___x_3098_;
v_a_3076_ = v_it_x27_3097_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3104_; 
v___x_3104_ = lean_box(0);
lean_inc(v_snd_3078_);
v_pos_3080_ = v_a_3076_;
v_snd_3081_ = v_snd_3078_;
v_err_3082_ = v___x_3104_;
goto v___jp_3079_;
}
v___jp_3079_:
{
uint8_t v_decide_3083_; 
v_decide_3083_ = lean_nat_dec_eq(v_snd_3078_, v_snd_3081_);
lean_dec(v_snd_3081_);
lean_dec(v_snd_3078_);
if (v_decide_3083_ == 0)
{
lean_object* v___x_3084_; 
lean_dec_ref(v_acc_3075_);
lean_inc(v_err_3082_);
v___x_3084_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3084_, 0, v_pos_3080_);
lean_ctor_set(v___x_3084_, 1, v_err_3082_);
return v___x_3084_;
}
else
{
lean_object* v___x_3085_; 
v___x_3085_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3085_, 0, v_pos_3080_);
lean_ctor_set(v___x_3085_, 1, v_acc_3075_);
return v___x_3085_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__35(lean_object* v_acc_3108_, lean_object* v_a_3109_){
_start:
{
lean_object* v_fst_3110_; lean_object* v_snd_3111_; lean_object* v_pos_3113_; lean_object* v_snd_3114_; lean_object* v_err_3115_; lean_object* v___x_3119_; uint8_t v_decide_3120_; 
v_fst_3110_ = lean_ctor_get(v_a_3109_, 0);
v_snd_3111_ = lean_ctor_get(v_a_3109_, 1);
lean_inc(v_snd_3111_);
v___x_3119_ = lean_string_utf8_byte_size(v_fst_3110_);
v_decide_3120_ = lean_nat_dec_eq(v_snd_3111_, v___x_3119_);
if (v_decide_3120_ == 0)
{
uint32_t v___x_3121_; uint32_t v_c_3122_; uint8_t v___x_3123_; 
v___x_3121_ = 71;
v_c_3122_ = lean_string_utf8_get_fast(v_fst_3110_, v_snd_3111_);
v___x_3123_ = lean_uint32_dec_eq(v_c_3122_, v___x_3121_);
if (v___x_3123_ == 0)
{
lean_object* v___x_3124_; 
v___x_3124_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__35___closed__1));
lean_inc(v_snd_3111_);
v_pos_3113_ = v_a_3109_;
v_snd_3114_ = v_snd_3111_;
v_err_3115_ = v___x_3124_;
goto v___jp_3112_;
}
else
{
lean_object* v___x_3126_; uint8_t v_isShared_3127_; uint8_t v_isSharedCheck_3134_; 
lean_inc(v_fst_3110_);
v_isSharedCheck_3134_ = !lean_is_exclusive(v_a_3109_);
if (v_isSharedCheck_3134_ == 0)
{
lean_object* v_unused_3135_; lean_object* v_unused_3136_; 
v_unused_3135_ = lean_ctor_get(v_a_3109_, 1);
lean_dec(v_unused_3135_);
v_unused_3136_ = lean_ctor_get(v_a_3109_, 0);
lean_dec(v_unused_3136_);
v___x_3126_ = v_a_3109_;
v_isShared_3127_ = v_isSharedCheck_3134_;
goto v_resetjp_3125_;
}
else
{
lean_dec(v_a_3109_);
v___x_3126_ = lean_box(0);
v_isShared_3127_ = v_isSharedCheck_3134_;
goto v_resetjp_3125_;
}
v_resetjp_3125_:
{
lean_object* v___x_3128_; lean_object* v_it_x27_3130_; 
v___x_3128_ = lean_string_utf8_next_fast(v_fst_3110_, v_snd_3111_);
lean_dec(v_snd_3111_);
if (v_isShared_3127_ == 0)
{
lean_ctor_set(v___x_3126_, 1, v___x_3128_);
v_it_x27_3130_ = v___x_3126_;
goto v_reusejp_3129_;
}
else
{
lean_object* v_reuseFailAlloc_3133_; 
v_reuseFailAlloc_3133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3133_, 0, v_fst_3110_);
lean_ctor_set(v_reuseFailAlloc_3133_, 1, v___x_3128_);
v_it_x27_3130_ = v_reuseFailAlloc_3133_;
goto v_reusejp_3129_;
}
v_reusejp_3129_:
{
lean_object* v___x_3131_; 
v___x_3131_ = lean_string_push(v_acc_3108_, v___x_3121_);
v_acc_3108_ = v___x_3131_;
v_a_3109_ = v_it_x27_3130_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3137_; 
v___x_3137_ = lean_box(0);
lean_inc(v_snd_3111_);
v_pos_3113_ = v_a_3109_;
v_snd_3114_ = v_snd_3111_;
v_err_3115_ = v___x_3137_;
goto v___jp_3112_;
}
v___jp_3112_:
{
uint8_t v_decide_3116_; 
v_decide_3116_ = lean_nat_dec_eq(v_snd_3111_, v_snd_3114_);
lean_dec(v_snd_3114_);
lean_dec(v_snd_3111_);
if (v_decide_3116_ == 0)
{
lean_object* v___x_3117_; 
lean_dec_ref(v_acc_3108_);
lean_inc(v_err_3115_);
v___x_3117_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3117_, 0, v_pos_3113_);
lean_ctor_set(v___x_3117_, 1, v_err_3115_);
return v___x_3117_;
}
else
{
lean_object* v___x_3118_; 
v___x_3118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3118_, 0, v_pos_3113_);
lean_ctor_set(v___x_3118_, 1, v_acc_3108_);
return v___x_3118_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__6(lean_object* v_acc_3141_, lean_object* v_a_3142_){
_start:
{
lean_object* v_fst_3143_; lean_object* v_snd_3144_; lean_object* v_pos_3146_; lean_object* v_snd_3147_; lean_object* v_err_3148_; lean_object* v___x_3152_; uint8_t v_decide_3153_; 
v_fst_3143_ = lean_ctor_get(v_a_3142_, 0);
v_snd_3144_ = lean_ctor_get(v_a_3142_, 1);
lean_inc(v_snd_3144_);
v___x_3152_ = lean_string_utf8_byte_size(v_fst_3143_);
v_decide_3153_ = lean_nat_dec_eq(v_snd_3144_, v___x_3152_);
if (v_decide_3153_ == 0)
{
uint32_t v___x_3154_; uint32_t v_c_3155_; uint8_t v___x_3156_; 
v___x_3154_ = 86;
v_c_3155_ = lean_string_utf8_get_fast(v_fst_3143_, v_snd_3144_);
v___x_3156_ = lean_uint32_dec_eq(v_c_3155_, v___x_3154_);
if (v___x_3156_ == 0)
{
lean_object* v___x_3157_; 
v___x_3157_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__6___closed__1));
lean_inc(v_snd_3144_);
v_pos_3146_ = v_a_3142_;
v_snd_3147_ = v_snd_3144_;
v_err_3148_ = v___x_3157_;
goto v___jp_3145_;
}
else
{
lean_object* v___x_3159_; uint8_t v_isShared_3160_; uint8_t v_isSharedCheck_3167_; 
lean_inc(v_fst_3143_);
v_isSharedCheck_3167_ = !lean_is_exclusive(v_a_3142_);
if (v_isSharedCheck_3167_ == 0)
{
lean_object* v_unused_3168_; lean_object* v_unused_3169_; 
v_unused_3168_ = lean_ctor_get(v_a_3142_, 1);
lean_dec(v_unused_3168_);
v_unused_3169_ = lean_ctor_get(v_a_3142_, 0);
lean_dec(v_unused_3169_);
v___x_3159_ = v_a_3142_;
v_isShared_3160_ = v_isSharedCheck_3167_;
goto v_resetjp_3158_;
}
else
{
lean_dec(v_a_3142_);
v___x_3159_ = lean_box(0);
v_isShared_3160_ = v_isSharedCheck_3167_;
goto v_resetjp_3158_;
}
v_resetjp_3158_:
{
lean_object* v___x_3161_; lean_object* v_it_x27_3163_; 
v___x_3161_ = lean_string_utf8_next_fast(v_fst_3143_, v_snd_3144_);
lean_dec(v_snd_3144_);
if (v_isShared_3160_ == 0)
{
lean_ctor_set(v___x_3159_, 1, v___x_3161_);
v_it_x27_3163_ = v___x_3159_;
goto v_reusejp_3162_;
}
else
{
lean_object* v_reuseFailAlloc_3166_; 
v_reuseFailAlloc_3166_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3166_, 0, v_fst_3143_);
lean_ctor_set(v_reuseFailAlloc_3166_, 1, v___x_3161_);
v_it_x27_3163_ = v_reuseFailAlloc_3166_;
goto v_reusejp_3162_;
}
v_reusejp_3162_:
{
lean_object* v___x_3164_; 
v___x_3164_ = lean_string_push(v_acc_3141_, v___x_3154_);
v_acc_3141_ = v___x_3164_;
v_a_3142_ = v_it_x27_3163_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3170_; 
v___x_3170_ = lean_box(0);
lean_inc(v_snd_3144_);
v_pos_3146_ = v_a_3142_;
v_snd_3147_ = v_snd_3144_;
v_err_3148_ = v___x_3170_;
goto v___jp_3145_;
}
v___jp_3145_:
{
uint8_t v_decide_3149_; 
v_decide_3149_ = lean_nat_dec_eq(v_snd_3144_, v_snd_3147_);
lean_dec(v_snd_3147_);
lean_dec(v_snd_3144_);
if (v_decide_3149_ == 0)
{
lean_object* v___x_3150_; 
lean_dec_ref(v_acc_3141_);
lean_inc(v_err_3148_);
v___x_3150_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3150_, 0, v_pos_3146_);
lean_ctor_set(v___x_3150_, 1, v_err_3148_);
return v___x_3150_;
}
else
{
lean_object* v___x_3151_; 
v___x_3151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3151_, 0, v_pos_3146_);
lean_ctor_set(v___x_3151_, 1, v_acc_3141_);
return v___x_3151_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__10(lean_object* v_acc_3174_, lean_object* v_a_3175_){
_start:
{
lean_object* v_fst_3176_; lean_object* v_snd_3177_; lean_object* v_pos_3179_; lean_object* v_snd_3180_; lean_object* v_err_3181_; lean_object* v___x_3185_; uint8_t v_decide_3186_; 
v_fst_3176_ = lean_ctor_get(v_a_3175_, 0);
v_snd_3177_ = lean_ctor_get(v_a_3175_, 1);
lean_inc(v_snd_3177_);
v___x_3185_ = lean_string_utf8_byte_size(v_fst_3176_);
v_decide_3186_ = lean_nat_dec_eq(v_snd_3177_, v___x_3185_);
if (v_decide_3186_ == 0)
{
uint32_t v___x_3187_; uint32_t v_c_3188_; uint8_t v___x_3189_; 
v___x_3187_ = 83;
v_c_3188_ = lean_string_utf8_get_fast(v_fst_3176_, v_snd_3177_);
v___x_3189_ = lean_uint32_dec_eq(v_c_3188_, v___x_3187_);
if (v___x_3189_ == 0)
{
lean_object* v___x_3190_; 
v___x_3190_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__10___closed__1));
lean_inc(v_snd_3177_);
v_pos_3179_ = v_a_3175_;
v_snd_3180_ = v_snd_3177_;
v_err_3181_ = v___x_3190_;
goto v___jp_3178_;
}
else
{
lean_object* v___x_3192_; uint8_t v_isShared_3193_; uint8_t v_isSharedCheck_3200_; 
lean_inc(v_fst_3176_);
v_isSharedCheck_3200_ = !lean_is_exclusive(v_a_3175_);
if (v_isSharedCheck_3200_ == 0)
{
lean_object* v_unused_3201_; lean_object* v_unused_3202_; 
v_unused_3201_ = lean_ctor_get(v_a_3175_, 1);
lean_dec(v_unused_3201_);
v_unused_3202_ = lean_ctor_get(v_a_3175_, 0);
lean_dec(v_unused_3202_);
v___x_3192_ = v_a_3175_;
v_isShared_3193_ = v_isSharedCheck_3200_;
goto v_resetjp_3191_;
}
else
{
lean_dec(v_a_3175_);
v___x_3192_ = lean_box(0);
v_isShared_3193_ = v_isSharedCheck_3200_;
goto v_resetjp_3191_;
}
v_resetjp_3191_:
{
lean_object* v___x_3194_; lean_object* v_it_x27_3196_; 
v___x_3194_ = lean_string_utf8_next_fast(v_fst_3176_, v_snd_3177_);
lean_dec(v_snd_3177_);
if (v_isShared_3193_ == 0)
{
lean_ctor_set(v___x_3192_, 1, v___x_3194_);
v_it_x27_3196_ = v___x_3192_;
goto v_reusejp_3195_;
}
else
{
lean_object* v_reuseFailAlloc_3199_; 
v_reuseFailAlloc_3199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3199_, 0, v_fst_3176_);
lean_ctor_set(v_reuseFailAlloc_3199_, 1, v___x_3194_);
v_it_x27_3196_ = v_reuseFailAlloc_3199_;
goto v_reusejp_3195_;
}
v_reusejp_3195_:
{
lean_object* v___x_3197_; 
v___x_3197_ = lean_string_push(v_acc_3174_, v___x_3187_);
v_acc_3174_ = v___x_3197_;
v_a_3175_ = v_it_x27_3196_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3203_; 
v___x_3203_ = lean_box(0);
lean_inc(v_snd_3177_);
v_pos_3179_ = v_a_3175_;
v_snd_3180_ = v_snd_3177_;
v_err_3181_ = v___x_3203_;
goto v___jp_3178_;
}
v___jp_3178_:
{
uint8_t v_decide_3182_; 
v_decide_3182_ = lean_nat_dec_eq(v_snd_3177_, v_snd_3180_);
lean_dec(v_snd_3180_);
lean_dec(v_snd_3177_);
if (v_decide_3182_ == 0)
{
lean_object* v___x_3183_; 
lean_dec_ref(v_acc_3174_);
lean_inc(v_err_3181_);
v___x_3183_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3183_, 0, v_pos_3179_);
lean_ctor_set(v___x_3183_, 1, v_err_3181_);
return v___x_3183_;
}
else
{
lean_object* v___x_3184_; 
v___x_3184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3184_, 0, v_pos_3179_);
lean_ctor_set(v___x_3184_, 1, v_acc_3174_);
return v___x_3184_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__16(lean_object* v_acc_3207_, lean_object* v_a_3208_){
_start:
{
lean_object* v_fst_3209_; lean_object* v_snd_3210_; lean_object* v_pos_3212_; lean_object* v_snd_3213_; lean_object* v_err_3214_; lean_object* v___x_3218_; uint8_t v_decide_3219_; 
v_fst_3209_ = lean_ctor_get(v_a_3208_, 0);
v_snd_3210_ = lean_ctor_get(v_a_3208_, 1);
lean_inc(v_snd_3210_);
v___x_3218_ = lean_string_utf8_byte_size(v_fst_3209_);
v_decide_3219_ = lean_nat_dec_eq(v_snd_3210_, v___x_3218_);
if (v_decide_3219_ == 0)
{
uint32_t v___x_3220_; uint32_t v_c_3221_; uint8_t v___x_3222_; 
v___x_3220_ = 104;
v_c_3221_ = lean_string_utf8_get_fast(v_fst_3209_, v_snd_3210_);
v___x_3222_ = lean_uint32_dec_eq(v_c_3221_, v___x_3220_);
if (v___x_3222_ == 0)
{
lean_object* v___x_3223_; 
v___x_3223_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__16___closed__1));
lean_inc(v_snd_3210_);
v_pos_3212_ = v_a_3208_;
v_snd_3213_ = v_snd_3210_;
v_err_3214_ = v___x_3223_;
goto v___jp_3211_;
}
else
{
lean_object* v___x_3225_; uint8_t v_isShared_3226_; uint8_t v_isSharedCheck_3233_; 
lean_inc(v_fst_3209_);
v_isSharedCheck_3233_ = !lean_is_exclusive(v_a_3208_);
if (v_isSharedCheck_3233_ == 0)
{
lean_object* v_unused_3234_; lean_object* v_unused_3235_; 
v_unused_3234_ = lean_ctor_get(v_a_3208_, 1);
lean_dec(v_unused_3234_);
v_unused_3235_ = lean_ctor_get(v_a_3208_, 0);
lean_dec(v_unused_3235_);
v___x_3225_ = v_a_3208_;
v_isShared_3226_ = v_isSharedCheck_3233_;
goto v_resetjp_3224_;
}
else
{
lean_dec(v_a_3208_);
v___x_3225_ = lean_box(0);
v_isShared_3226_ = v_isSharedCheck_3233_;
goto v_resetjp_3224_;
}
v_resetjp_3224_:
{
lean_object* v___x_3227_; lean_object* v_it_x27_3229_; 
v___x_3227_ = lean_string_utf8_next_fast(v_fst_3209_, v_snd_3210_);
lean_dec(v_snd_3210_);
if (v_isShared_3226_ == 0)
{
lean_ctor_set(v___x_3225_, 1, v___x_3227_);
v_it_x27_3229_ = v___x_3225_;
goto v_reusejp_3228_;
}
else
{
lean_object* v_reuseFailAlloc_3232_; 
v_reuseFailAlloc_3232_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3232_, 0, v_fst_3209_);
lean_ctor_set(v_reuseFailAlloc_3232_, 1, v___x_3227_);
v_it_x27_3229_ = v_reuseFailAlloc_3232_;
goto v_reusejp_3228_;
}
v_reusejp_3228_:
{
lean_object* v___x_3230_; 
v___x_3230_ = lean_string_push(v_acc_3207_, v___x_3220_);
v_acc_3207_ = v___x_3230_;
v_a_3208_ = v_it_x27_3229_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3236_; 
v___x_3236_ = lean_box(0);
lean_inc(v_snd_3210_);
v_pos_3212_ = v_a_3208_;
v_snd_3213_ = v_snd_3210_;
v_err_3214_ = v___x_3236_;
goto v___jp_3211_;
}
v___jp_3211_:
{
uint8_t v_decide_3215_; 
v_decide_3215_ = lean_nat_dec_eq(v_snd_3210_, v_snd_3213_);
lean_dec(v_snd_3213_);
lean_dec(v_snd_3210_);
if (v_decide_3215_ == 0)
{
lean_object* v___x_3216_; 
lean_dec_ref(v_acc_3207_);
lean_inc(v_err_3214_);
v___x_3216_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3216_, 0, v_pos_3212_);
lean_ctor_set(v___x_3216_, 1, v_err_3214_);
return v___x_3216_;
}
else
{
lean_object* v___x_3217_; 
v___x_3217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3217_, 0, v_pos_3212_);
lean_ctor_set(v___x_3217_, 1, v_acc_3207_);
return v___x_3217_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__27(lean_object* v_acc_3240_, lean_object* v_a_3241_){
_start:
{
lean_object* v_fst_3242_; lean_object* v_snd_3243_; lean_object* v_pos_3245_; lean_object* v_snd_3246_; lean_object* v_err_3247_; lean_object* v___x_3251_; uint8_t v_decide_3252_; 
v_fst_3242_ = lean_ctor_get(v_a_3241_, 0);
v_snd_3243_ = lean_ctor_get(v_a_3241_, 1);
lean_inc(v_snd_3243_);
v___x_3251_ = lean_string_utf8_byte_size(v_fst_3242_);
v_decide_3252_ = lean_nat_dec_eq(v_snd_3243_, v___x_3251_);
if (v_decide_3252_ == 0)
{
uint32_t v___x_3253_; uint32_t v_c_3254_; uint8_t v___x_3255_; 
v___x_3253_ = 81;
v_c_3254_ = lean_string_utf8_get_fast(v_fst_3242_, v_snd_3243_);
v___x_3255_ = lean_uint32_dec_eq(v_c_3254_, v___x_3253_);
if (v___x_3255_ == 0)
{
lean_object* v___x_3256_; 
v___x_3256_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__27___closed__1));
lean_inc(v_snd_3243_);
v_pos_3245_ = v_a_3241_;
v_snd_3246_ = v_snd_3243_;
v_err_3247_ = v___x_3256_;
goto v___jp_3244_;
}
else
{
lean_object* v___x_3258_; uint8_t v_isShared_3259_; uint8_t v_isSharedCheck_3266_; 
lean_inc(v_fst_3242_);
v_isSharedCheck_3266_ = !lean_is_exclusive(v_a_3241_);
if (v_isSharedCheck_3266_ == 0)
{
lean_object* v_unused_3267_; lean_object* v_unused_3268_; 
v_unused_3267_ = lean_ctor_get(v_a_3241_, 1);
lean_dec(v_unused_3267_);
v_unused_3268_ = lean_ctor_get(v_a_3241_, 0);
lean_dec(v_unused_3268_);
v___x_3258_ = v_a_3241_;
v_isShared_3259_ = v_isSharedCheck_3266_;
goto v_resetjp_3257_;
}
else
{
lean_dec(v_a_3241_);
v___x_3258_ = lean_box(0);
v_isShared_3259_ = v_isSharedCheck_3266_;
goto v_resetjp_3257_;
}
v_resetjp_3257_:
{
lean_object* v___x_3260_; lean_object* v_it_x27_3262_; 
v___x_3260_ = lean_string_utf8_next_fast(v_fst_3242_, v_snd_3243_);
lean_dec(v_snd_3243_);
if (v_isShared_3259_ == 0)
{
lean_ctor_set(v___x_3258_, 1, v___x_3260_);
v_it_x27_3262_ = v___x_3258_;
goto v_reusejp_3261_;
}
else
{
lean_object* v_reuseFailAlloc_3265_; 
v_reuseFailAlloc_3265_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3265_, 0, v_fst_3242_);
lean_ctor_set(v_reuseFailAlloc_3265_, 1, v___x_3260_);
v_it_x27_3262_ = v_reuseFailAlloc_3265_;
goto v_reusejp_3261_;
}
v_reusejp_3261_:
{
lean_object* v___x_3263_; 
v___x_3263_ = lean_string_push(v_acc_3240_, v___x_3253_);
v_acc_3240_ = v___x_3263_;
v_a_3241_ = v_it_x27_3262_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3269_; 
v___x_3269_ = lean_box(0);
lean_inc(v_snd_3243_);
v_pos_3245_ = v_a_3241_;
v_snd_3246_ = v_snd_3243_;
v_err_3247_ = v___x_3269_;
goto v___jp_3244_;
}
v___jp_3244_:
{
uint8_t v_decide_3248_; 
v_decide_3248_ = lean_nat_dec_eq(v_snd_3243_, v_snd_3246_);
lean_dec(v_snd_3246_);
lean_dec(v_snd_3243_);
if (v_decide_3248_ == 0)
{
lean_object* v___x_3249_; 
lean_dec_ref(v_acc_3240_);
lean_inc(v_err_3247_);
v___x_3249_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3249_, 0, v_pos_3245_);
lean_ctor_set(v___x_3249_, 1, v_err_3247_);
return v___x_3249_;
}
else
{
lean_object* v___x_3250_; 
v___x_3250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3250_, 0, v_pos_3245_);
lean_ctor_set(v___x_3250_, 1, v_acc_3240_);
return v___x_3250_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__31(lean_object* v_acc_3273_, lean_object* v_a_3274_){
_start:
{
lean_object* v_fst_3275_; lean_object* v_snd_3276_; lean_object* v_pos_3278_; lean_object* v_snd_3279_; lean_object* v_err_3280_; lean_object* v___x_3284_; uint8_t v_decide_3285_; 
v_fst_3275_ = lean_ctor_get(v_a_3274_, 0);
v_snd_3276_ = lean_ctor_get(v_a_3274_, 1);
lean_inc(v_snd_3276_);
v___x_3284_ = lean_string_utf8_byte_size(v_fst_3275_);
v_decide_3285_ = lean_nat_dec_eq(v_snd_3276_, v___x_3284_);
if (v_decide_3285_ == 0)
{
uint32_t v___x_3286_; uint32_t v_c_3287_; uint8_t v___x_3288_; 
v___x_3286_ = 68;
v_c_3287_ = lean_string_utf8_get_fast(v_fst_3275_, v_snd_3276_);
v___x_3288_ = lean_uint32_dec_eq(v_c_3287_, v___x_3286_);
if (v___x_3288_ == 0)
{
lean_object* v___x_3289_; 
v___x_3289_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__31___closed__1));
lean_inc(v_snd_3276_);
v_pos_3278_ = v_a_3274_;
v_snd_3279_ = v_snd_3276_;
v_err_3280_ = v___x_3289_;
goto v___jp_3277_;
}
else
{
lean_object* v___x_3291_; uint8_t v_isShared_3292_; uint8_t v_isSharedCheck_3299_; 
lean_inc(v_fst_3275_);
v_isSharedCheck_3299_ = !lean_is_exclusive(v_a_3274_);
if (v_isSharedCheck_3299_ == 0)
{
lean_object* v_unused_3300_; lean_object* v_unused_3301_; 
v_unused_3300_ = lean_ctor_get(v_a_3274_, 1);
lean_dec(v_unused_3300_);
v_unused_3301_ = lean_ctor_get(v_a_3274_, 0);
lean_dec(v_unused_3301_);
v___x_3291_ = v_a_3274_;
v_isShared_3292_ = v_isSharedCheck_3299_;
goto v_resetjp_3290_;
}
else
{
lean_dec(v_a_3274_);
v___x_3291_ = lean_box(0);
v_isShared_3292_ = v_isSharedCheck_3299_;
goto v_resetjp_3290_;
}
v_resetjp_3290_:
{
lean_object* v___x_3293_; lean_object* v_it_x27_3295_; 
v___x_3293_ = lean_string_utf8_next_fast(v_fst_3275_, v_snd_3276_);
lean_dec(v_snd_3276_);
if (v_isShared_3292_ == 0)
{
lean_ctor_set(v___x_3291_, 1, v___x_3293_);
v_it_x27_3295_ = v___x_3291_;
goto v_reusejp_3294_;
}
else
{
lean_object* v_reuseFailAlloc_3298_; 
v_reuseFailAlloc_3298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3298_, 0, v_fst_3275_);
lean_ctor_set(v_reuseFailAlloc_3298_, 1, v___x_3293_);
v_it_x27_3295_ = v_reuseFailAlloc_3298_;
goto v_reusejp_3294_;
}
v_reusejp_3294_:
{
lean_object* v___x_3296_; 
v___x_3296_ = lean_string_push(v_acc_3273_, v___x_3286_);
v_acc_3273_ = v___x_3296_;
v_a_3274_ = v_it_x27_3295_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3302_; 
v___x_3302_ = lean_box(0);
lean_inc(v_snd_3276_);
v_pos_3278_ = v_a_3274_;
v_snd_3279_ = v_snd_3276_;
v_err_3280_ = v___x_3302_;
goto v___jp_3277_;
}
v___jp_3277_:
{
uint8_t v_decide_3281_; 
v_decide_3281_ = lean_nat_dec_eq(v_snd_3276_, v_snd_3279_);
lean_dec(v_snd_3279_);
lean_dec(v_snd_3276_);
if (v_decide_3281_ == 0)
{
lean_object* v___x_3282_; 
lean_dec_ref(v_acc_3273_);
lean_inc(v_err_3280_);
v___x_3282_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3282_, 0, v_pos_3278_);
lean_ctor_set(v___x_3282_, 1, v_err_3280_);
return v___x_3282_;
}
else
{
lean_object* v___x_3283_; 
v___x_3283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3283_, 0, v_pos_3278_);
lean_ctor_set(v___x_3283_, 1, v_acc_3273_);
return v___x_3283_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__2(lean_object* v_acc_3306_, lean_object* v_a_3307_){
_start:
{
lean_object* v_fst_3308_; lean_object* v_snd_3309_; lean_object* v_pos_3311_; lean_object* v_snd_3312_; lean_object* v_err_3313_; lean_object* v___x_3317_; uint8_t v_decide_3318_; 
v_fst_3308_ = lean_ctor_get(v_a_3307_, 0);
v_snd_3309_ = lean_ctor_get(v_a_3307_, 1);
lean_inc(v_snd_3309_);
v___x_3317_ = lean_string_utf8_byte_size(v_fst_3308_);
v_decide_3318_ = lean_nat_dec_eq(v_snd_3309_, v___x_3317_);
if (v_decide_3318_ == 0)
{
uint32_t v___x_3319_; uint32_t v_c_3320_; uint8_t v___x_3321_; 
v___x_3319_ = 88;
v_c_3320_ = lean_string_utf8_get_fast(v_fst_3308_, v_snd_3309_);
v___x_3321_ = lean_uint32_dec_eq(v_c_3320_, v___x_3319_);
if (v___x_3321_ == 0)
{
lean_object* v___x_3322_; 
v___x_3322_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__2___closed__1));
lean_inc(v_snd_3309_);
v_pos_3311_ = v_a_3307_;
v_snd_3312_ = v_snd_3309_;
v_err_3313_ = v___x_3322_;
goto v___jp_3310_;
}
else
{
lean_object* v___x_3324_; uint8_t v_isShared_3325_; uint8_t v_isSharedCheck_3332_; 
lean_inc(v_fst_3308_);
v_isSharedCheck_3332_ = !lean_is_exclusive(v_a_3307_);
if (v_isSharedCheck_3332_ == 0)
{
lean_object* v_unused_3333_; lean_object* v_unused_3334_; 
v_unused_3333_ = lean_ctor_get(v_a_3307_, 1);
lean_dec(v_unused_3333_);
v_unused_3334_ = lean_ctor_get(v_a_3307_, 0);
lean_dec(v_unused_3334_);
v___x_3324_ = v_a_3307_;
v_isShared_3325_ = v_isSharedCheck_3332_;
goto v_resetjp_3323_;
}
else
{
lean_dec(v_a_3307_);
v___x_3324_ = lean_box(0);
v_isShared_3325_ = v_isSharedCheck_3332_;
goto v_resetjp_3323_;
}
v_resetjp_3323_:
{
lean_object* v___x_3326_; lean_object* v_it_x27_3328_; 
v___x_3326_ = lean_string_utf8_next_fast(v_fst_3308_, v_snd_3309_);
lean_dec(v_snd_3309_);
if (v_isShared_3325_ == 0)
{
lean_ctor_set(v___x_3324_, 1, v___x_3326_);
v_it_x27_3328_ = v___x_3324_;
goto v_reusejp_3327_;
}
else
{
lean_object* v_reuseFailAlloc_3331_; 
v_reuseFailAlloc_3331_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3331_, 0, v_fst_3308_);
lean_ctor_set(v_reuseFailAlloc_3331_, 1, v___x_3326_);
v_it_x27_3328_ = v_reuseFailAlloc_3331_;
goto v_reusejp_3327_;
}
v_reusejp_3327_:
{
lean_object* v___x_3329_; 
v___x_3329_ = lean_string_push(v_acc_3306_, v___x_3319_);
v_acc_3306_ = v___x_3329_;
v_a_3307_ = v_it_x27_3328_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3335_; 
v___x_3335_ = lean_box(0);
lean_inc(v_snd_3309_);
v_pos_3311_ = v_a_3307_;
v_snd_3312_ = v_snd_3309_;
v_err_3313_ = v___x_3335_;
goto v___jp_3310_;
}
v___jp_3310_:
{
uint8_t v_decide_3314_; 
v_decide_3314_ = lean_nat_dec_eq(v_snd_3309_, v_snd_3312_);
lean_dec(v_snd_3312_);
lean_dec(v_snd_3309_);
if (v_decide_3314_ == 0)
{
lean_object* v___x_3315_; 
lean_dec_ref(v_acc_3306_);
lean_inc(v_err_3313_);
v___x_3315_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3315_, 0, v_pos_3311_);
lean_ctor_set(v___x_3315_, 1, v_err_3313_);
return v___x_3315_;
}
else
{
lean_object* v___x_3316_; 
v___x_3316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3316_, 0, v_pos_3311_);
lean_ctor_set(v___x_3316_, 1, v_acc_3306_);
return v___x_3316_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__5(lean_object* v_acc_3339_, lean_object* v_a_3340_){
_start:
{
lean_object* v_fst_3341_; lean_object* v_snd_3342_; lean_object* v_pos_3344_; lean_object* v_snd_3345_; lean_object* v_err_3346_; lean_object* v___x_3350_; uint8_t v_decide_3351_; 
v_fst_3341_ = lean_ctor_get(v_a_3340_, 0);
v_snd_3342_ = lean_ctor_get(v_a_3340_, 1);
lean_inc(v_snd_3342_);
v___x_3350_ = lean_string_utf8_byte_size(v_fst_3341_);
v_decide_3351_ = lean_nat_dec_eq(v_snd_3342_, v___x_3350_);
if (v_decide_3351_ == 0)
{
uint32_t v___x_3352_; uint32_t v_c_3353_; uint8_t v___x_3354_; 
v___x_3352_ = 122;
v_c_3353_ = lean_string_utf8_get_fast(v_fst_3341_, v_snd_3342_);
v___x_3354_ = lean_uint32_dec_eq(v_c_3353_, v___x_3352_);
if (v___x_3354_ == 0)
{
lean_object* v___x_3355_; 
v___x_3355_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__5___closed__1));
lean_inc(v_snd_3342_);
v_pos_3344_ = v_a_3340_;
v_snd_3345_ = v_snd_3342_;
v_err_3346_ = v___x_3355_;
goto v___jp_3343_;
}
else
{
lean_object* v___x_3357_; uint8_t v_isShared_3358_; uint8_t v_isSharedCheck_3365_; 
lean_inc(v_fst_3341_);
v_isSharedCheck_3365_ = !lean_is_exclusive(v_a_3340_);
if (v_isSharedCheck_3365_ == 0)
{
lean_object* v_unused_3366_; lean_object* v_unused_3367_; 
v_unused_3366_ = lean_ctor_get(v_a_3340_, 1);
lean_dec(v_unused_3366_);
v_unused_3367_ = lean_ctor_get(v_a_3340_, 0);
lean_dec(v_unused_3367_);
v___x_3357_ = v_a_3340_;
v_isShared_3358_ = v_isSharedCheck_3365_;
goto v_resetjp_3356_;
}
else
{
lean_dec(v_a_3340_);
v___x_3357_ = lean_box(0);
v_isShared_3358_ = v_isSharedCheck_3365_;
goto v_resetjp_3356_;
}
v_resetjp_3356_:
{
lean_object* v___x_3359_; lean_object* v_it_x27_3361_; 
v___x_3359_ = lean_string_utf8_next_fast(v_fst_3341_, v_snd_3342_);
lean_dec(v_snd_3342_);
if (v_isShared_3358_ == 0)
{
lean_ctor_set(v___x_3357_, 1, v___x_3359_);
v_it_x27_3361_ = v___x_3357_;
goto v_reusejp_3360_;
}
else
{
lean_object* v_reuseFailAlloc_3364_; 
v_reuseFailAlloc_3364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3364_, 0, v_fst_3341_);
lean_ctor_set(v_reuseFailAlloc_3364_, 1, v___x_3359_);
v_it_x27_3361_ = v_reuseFailAlloc_3364_;
goto v_reusejp_3360_;
}
v_reusejp_3360_:
{
lean_object* v___x_3362_; 
v___x_3362_ = lean_string_push(v_acc_3339_, v___x_3352_);
v_acc_3339_ = v___x_3362_;
v_a_3340_ = v_it_x27_3361_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3368_; 
v___x_3368_ = lean_box(0);
lean_inc(v_snd_3342_);
v_pos_3344_ = v_a_3340_;
v_snd_3345_ = v_snd_3342_;
v_err_3346_ = v___x_3368_;
goto v___jp_3343_;
}
v___jp_3343_:
{
uint8_t v_decide_3347_; 
v_decide_3347_ = lean_nat_dec_eq(v_snd_3342_, v_snd_3345_);
lean_dec(v_snd_3345_);
lean_dec(v_snd_3342_);
if (v_decide_3347_ == 0)
{
lean_object* v___x_3348_; 
lean_dec_ref(v_acc_3339_);
lean_inc(v_err_3346_);
v___x_3348_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3348_, 0, v_pos_3344_);
lean_ctor_set(v___x_3348_, 1, v_err_3346_);
return v___x_3348_;
}
else
{
lean_object* v___x_3349_; 
v___x_3349_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3349_, 0, v_pos_3344_);
lean_ctor_set(v___x_3349_, 1, v_acc_3339_);
return v___x_3349_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__11(lean_object* v_acc_3372_, lean_object* v_a_3373_){
_start:
{
lean_object* v_fst_3374_; lean_object* v_snd_3375_; lean_object* v_pos_3377_; lean_object* v_snd_3378_; lean_object* v_err_3379_; lean_object* v___x_3383_; uint8_t v_decide_3384_; 
v_fst_3374_ = lean_ctor_get(v_a_3373_, 0);
v_snd_3375_ = lean_ctor_get(v_a_3373_, 1);
lean_inc(v_snd_3375_);
v___x_3383_ = lean_string_utf8_byte_size(v_fst_3374_);
v_decide_3384_ = lean_nat_dec_eq(v_snd_3375_, v___x_3383_);
if (v_decide_3384_ == 0)
{
uint32_t v___x_3385_; uint32_t v_c_3386_; uint8_t v___x_3387_; 
v___x_3385_ = 115;
v_c_3386_ = lean_string_utf8_get_fast(v_fst_3374_, v_snd_3375_);
v___x_3387_ = lean_uint32_dec_eq(v_c_3386_, v___x_3385_);
if (v___x_3387_ == 0)
{
lean_object* v___x_3388_; 
v___x_3388_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__11___closed__1));
lean_inc(v_snd_3375_);
v_pos_3377_ = v_a_3373_;
v_snd_3378_ = v_snd_3375_;
v_err_3379_ = v___x_3388_;
goto v___jp_3376_;
}
else
{
lean_object* v___x_3390_; uint8_t v_isShared_3391_; uint8_t v_isSharedCheck_3398_; 
lean_inc(v_fst_3374_);
v_isSharedCheck_3398_ = !lean_is_exclusive(v_a_3373_);
if (v_isSharedCheck_3398_ == 0)
{
lean_object* v_unused_3399_; lean_object* v_unused_3400_; 
v_unused_3399_ = lean_ctor_get(v_a_3373_, 1);
lean_dec(v_unused_3399_);
v_unused_3400_ = lean_ctor_get(v_a_3373_, 0);
lean_dec(v_unused_3400_);
v___x_3390_ = v_a_3373_;
v_isShared_3391_ = v_isSharedCheck_3398_;
goto v_resetjp_3389_;
}
else
{
lean_dec(v_a_3373_);
v___x_3390_ = lean_box(0);
v_isShared_3391_ = v_isSharedCheck_3398_;
goto v_resetjp_3389_;
}
v_resetjp_3389_:
{
lean_object* v___x_3392_; lean_object* v_it_x27_3394_; 
v___x_3392_ = lean_string_utf8_next_fast(v_fst_3374_, v_snd_3375_);
lean_dec(v_snd_3375_);
if (v_isShared_3391_ == 0)
{
lean_ctor_set(v___x_3390_, 1, v___x_3392_);
v_it_x27_3394_ = v___x_3390_;
goto v_reusejp_3393_;
}
else
{
lean_object* v_reuseFailAlloc_3397_; 
v_reuseFailAlloc_3397_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3397_, 0, v_fst_3374_);
lean_ctor_set(v_reuseFailAlloc_3397_, 1, v___x_3392_);
v_it_x27_3394_ = v_reuseFailAlloc_3397_;
goto v_reusejp_3393_;
}
v_reusejp_3393_:
{
lean_object* v___x_3395_; 
v___x_3395_ = lean_string_push(v_acc_3372_, v___x_3385_);
v_acc_3372_ = v___x_3395_;
v_a_3373_ = v_it_x27_3394_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3401_; 
v___x_3401_ = lean_box(0);
lean_inc(v_snd_3375_);
v_pos_3377_ = v_a_3373_;
v_snd_3378_ = v_snd_3375_;
v_err_3379_ = v___x_3401_;
goto v___jp_3376_;
}
v___jp_3376_:
{
uint8_t v_decide_3380_; 
v_decide_3380_ = lean_nat_dec_eq(v_snd_3375_, v_snd_3378_);
lean_dec(v_snd_3378_);
lean_dec(v_snd_3375_);
if (v_decide_3380_ == 0)
{
lean_object* v___x_3381_; 
lean_dec_ref(v_acc_3372_);
lean_inc(v_err_3379_);
v___x_3381_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3381_, 0, v_pos_3377_);
lean_ctor_set(v___x_3381_, 1, v_err_3379_);
return v___x_3381_;
}
else
{
lean_object* v___x_3382_; 
v___x_3382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3382_, 0, v_pos_3377_);
lean_ctor_set(v___x_3382_, 1, v_acc_3372_);
return v___x_3382_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__15(lean_object* v_acc_3405_, lean_object* v_a_3406_){
_start:
{
lean_object* v_fst_3407_; lean_object* v_snd_3408_; lean_object* v_pos_3410_; lean_object* v_snd_3411_; lean_object* v_err_3412_; lean_object* v___x_3416_; uint8_t v_decide_3417_; 
v_fst_3407_ = lean_ctor_get(v_a_3406_, 0);
v_snd_3408_ = lean_ctor_get(v_a_3406_, 1);
lean_inc(v_snd_3408_);
v___x_3416_ = lean_string_utf8_byte_size(v_fst_3407_);
v_decide_3417_ = lean_nat_dec_eq(v_snd_3408_, v___x_3416_);
if (v_decide_3417_ == 0)
{
uint32_t v___x_3418_; uint32_t v_c_3419_; uint8_t v___x_3420_; 
v___x_3418_ = 75;
v_c_3419_ = lean_string_utf8_get_fast(v_fst_3407_, v_snd_3408_);
v___x_3420_ = lean_uint32_dec_eq(v_c_3419_, v___x_3418_);
if (v___x_3420_ == 0)
{
lean_object* v___x_3421_; 
v___x_3421_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__15___closed__1));
lean_inc(v_snd_3408_);
v_pos_3410_ = v_a_3406_;
v_snd_3411_ = v_snd_3408_;
v_err_3412_ = v___x_3421_;
goto v___jp_3409_;
}
else
{
lean_object* v___x_3423_; uint8_t v_isShared_3424_; uint8_t v_isSharedCheck_3431_; 
lean_inc(v_fst_3407_);
v_isSharedCheck_3431_ = !lean_is_exclusive(v_a_3406_);
if (v_isSharedCheck_3431_ == 0)
{
lean_object* v_unused_3432_; lean_object* v_unused_3433_; 
v_unused_3432_ = lean_ctor_get(v_a_3406_, 1);
lean_dec(v_unused_3432_);
v_unused_3433_ = lean_ctor_get(v_a_3406_, 0);
lean_dec(v_unused_3433_);
v___x_3423_ = v_a_3406_;
v_isShared_3424_ = v_isSharedCheck_3431_;
goto v_resetjp_3422_;
}
else
{
lean_dec(v_a_3406_);
v___x_3423_ = lean_box(0);
v_isShared_3424_ = v_isSharedCheck_3431_;
goto v_resetjp_3422_;
}
v_resetjp_3422_:
{
lean_object* v___x_3425_; lean_object* v_it_x27_3427_; 
v___x_3425_ = lean_string_utf8_next_fast(v_fst_3407_, v_snd_3408_);
lean_dec(v_snd_3408_);
if (v_isShared_3424_ == 0)
{
lean_ctor_set(v___x_3423_, 1, v___x_3425_);
v_it_x27_3427_ = v___x_3423_;
goto v_reusejp_3426_;
}
else
{
lean_object* v_reuseFailAlloc_3430_; 
v_reuseFailAlloc_3430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3430_, 0, v_fst_3407_);
lean_ctor_set(v_reuseFailAlloc_3430_, 1, v___x_3425_);
v_it_x27_3427_ = v_reuseFailAlloc_3430_;
goto v_reusejp_3426_;
}
v_reusejp_3426_:
{
lean_object* v___x_3428_; 
v___x_3428_ = lean_string_push(v_acc_3405_, v___x_3418_);
v_acc_3405_ = v___x_3428_;
v_a_3406_ = v_it_x27_3427_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3434_; 
v___x_3434_ = lean_box(0);
lean_inc(v_snd_3408_);
v_pos_3410_ = v_a_3406_;
v_snd_3411_ = v_snd_3408_;
v_err_3412_ = v___x_3434_;
goto v___jp_3409_;
}
v___jp_3409_:
{
uint8_t v_decide_3413_; 
v_decide_3413_ = lean_nat_dec_eq(v_snd_3408_, v_snd_3411_);
lean_dec(v_snd_3411_);
lean_dec(v_snd_3408_);
if (v_decide_3413_ == 0)
{
lean_object* v___x_3414_; 
lean_dec_ref(v_acc_3405_);
lean_inc(v_err_3412_);
v___x_3414_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3414_, 0, v_pos_3410_);
lean_ctor_set(v___x_3414_, 1, v_err_3412_);
return v___x_3414_;
}
else
{
lean_object* v___x_3415_; 
v___x_3415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3415_, 0, v_pos_3410_);
lean_ctor_set(v___x_3415_, 1, v_acc_3405_);
return v___x_3415_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__22(lean_object* v_acc_3438_, lean_object* v_a_3439_){
_start:
{
lean_object* v_fst_3440_; lean_object* v_snd_3441_; lean_object* v_pos_3443_; lean_object* v_snd_3444_; lean_object* v_err_3445_; lean_object* v___x_3449_; uint8_t v_decide_3450_; 
v_fst_3440_ = lean_ctor_get(v_a_3439_, 0);
v_snd_3441_ = lean_ctor_get(v_a_3439_, 1);
lean_inc(v_snd_3441_);
v___x_3449_ = lean_string_utf8_byte_size(v_fst_3440_);
v_decide_3450_ = lean_nat_dec_eq(v_snd_3441_, v___x_3449_);
if (v_decide_3450_ == 0)
{
uint32_t v___x_3451_; uint32_t v_c_3452_; uint8_t v___x_3453_; 
v___x_3451_ = 101;
v_c_3452_ = lean_string_utf8_get_fast(v_fst_3440_, v_snd_3441_);
v___x_3453_ = lean_uint32_dec_eq(v_c_3452_, v___x_3451_);
if (v___x_3453_ == 0)
{
lean_object* v___x_3454_; 
v___x_3454_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__22___closed__1));
lean_inc(v_snd_3441_);
v_pos_3443_ = v_a_3439_;
v_snd_3444_ = v_snd_3441_;
v_err_3445_ = v___x_3454_;
goto v___jp_3442_;
}
else
{
lean_object* v___x_3456_; uint8_t v_isShared_3457_; uint8_t v_isSharedCheck_3464_; 
lean_inc(v_fst_3440_);
v_isSharedCheck_3464_ = !lean_is_exclusive(v_a_3439_);
if (v_isSharedCheck_3464_ == 0)
{
lean_object* v_unused_3465_; lean_object* v_unused_3466_; 
v_unused_3465_ = lean_ctor_get(v_a_3439_, 1);
lean_dec(v_unused_3465_);
v_unused_3466_ = lean_ctor_get(v_a_3439_, 0);
lean_dec(v_unused_3466_);
v___x_3456_ = v_a_3439_;
v_isShared_3457_ = v_isSharedCheck_3464_;
goto v_resetjp_3455_;
}
else
{
lean_dec(v_a_3439_);
v___x_3456_ = lean_box(0);
v_isShared_3457_ = v_isSharedCheck_3464_;
goto v_resetjp_3455_;
}
v_resetjp_3455_:
{
lean_object* v___x_3458_; lean_object* v_it_x27_3460_; 
v___x_3458_ = lean_string_utf8_next_fast(v_fst_3440_, v_snd_3441_);
lean_dec(v_snd_3441_);
if (v_isShared_3457_ == 0)
{
lean_ctor_set(v___x_3456_, 1, v___x_3458_);
v_it_x27_3460_ = v___x_3456_;
goto v_reusejp_3459_;
}
else
{
lean_object* v_reuseFailAlloc_3463_; 
v_reuseFailAlloc_3463_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3463_, 0, v_fst_3440_);
lean_ctor_set(v_reuseFailAlloc_3463_, 1, v___x_3458_);
v_it_x27_3460_ = v_reuseFailAlloc_3463_;
goto v_reusejp_3459_;
}
v_reusejp_3459_:
{
lean_object* v___x_3461_; 
v___x_3461_ = lean_string_push(v_acc_3438_, v___x_3451_);
v_acc_3438_ = v___x_3461_;
v_a_3439_ = v_it_x27_3460_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3467_; 
v___x_3467_ = lean_box(0);
lean_inc(v_snd_3441_);
v_pos_3443_ = v_a_3439_;
v_snd_3444_ = v_snd_3441_;
v_err_3445_ = v___x_3467_;
goto v___jp_3442_;
}
v___jp_3442_:
{
uint8_t v_decide_3446_; 
v_decide_3446_ = lean_nat_dec_eq(v_snd_3441_, v_snd_3444_);
lean_dec(v_snd_3444_);
lean_dec(v_snd_3441_);
if (v_decide_3446_ == 0)
{
lean_object* v___x_3447_; 
lean_dec_ref(v_acc_3438_);
lean_inc(v_err_3445_);
v___x_3447_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3447_, 0, v_pos_3443_);
lean_ctor_set(v___x_3447_, 1, v_err_3445_);
return v___x_3447_;
}
else
{
lean_object* v___x_3448_; 
v___x_3448_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3448_, 0, v_pos_3443_);
lean_ctor_set(v___x_3448_, 1, v_acc_3438_);
return v___x_3448_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__30(lean_object* v_acc_3471_, lean_object* v_a_3472_){
_start:
{
lean_object* v_fst_3473_; lean_object* v_snd_3474_; lean_object* v_pos_3476_; lean_object* v_snd_3477_; lean_object* v_err_3478_; lean_object* v___x_3482_; uint8_t v_decide_3483_; 
v_fst_3473_ = lean_ctor_get(v_a_3472_, 0);
v_snd_3474_ = lean_ctor_get(v_a_3472_, 1);
lean_inc(v_snd_3474_);
v___x_3482_ = lean_string_utf8_byte_size(v_fst_3473_);
v_decide_3483_ = lean_nat_dec_eq(v_snd_3474_, v___x_3482_);
if (v_decide_3483_ == 0)
{
uint32_t v___x_3484_; uint32_t v_c_3485_; uint8_t v___x_3486_; 
v___x_3484_ = 77;
v_c_3485_ = lean_string_utf8_get_fast(v_fst_3473_, v_snd_3474_);
v___x_3486_ = lean_uint32_dec_eq(v_c_3485_, v___x_3484_);
if (v___x_3486_ == 0)
{
lean_object* v___x_3487_; 
v___x_3487_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__30___closed__1));
lean_inc(v_snd_3474_);
v_pos_3476_ = v_a_3472_;
v_snd_3477_ = v_snd_3474_;
v_err_3478_ = v___x_3487_;
goto v___jp_3475_;
}
else
{
lean_object* v___x_3489_; uint8_t v_isShared_3490_; uint8_t v_isSharedCheck_3497_; 
lean_inc(v_fst_3473_);
v_isSharedCheck_3497_ = !lean_is_exclusive(v_a_3472_);
if (v_isSharedCheck_3497_ == 0)
{
lean_object* v_unused_3498_; lean_object* v_unused_3499_; 
v_unused_3498_ = lean_ctor_get(v_a_3472_, 1);
lean_dec(v_unused_3498_);
v_unused_3499_ = lean_ctor_get(v_a_3472_, 0);
lean_dec(v_unused_3499_);
v___x_3489_ = v_a_3472_;
v_isShared_3490_ = v_isSharedCheck_3497_;
goto v_resetjp_3488_;
}
else
{
lean_dec(v_a_3472_);
v___x_3489_ = lean_box(0);
v_isShared_3490_ = v_isSharedCheck_3497_;
goto v_resetjp_3488_;
}
v_resetjp_3488_:
{
lean_object* v___x_3491_; lean_object* v_it_x27_3493_; 
v___x_3491_ = lean_string_utf8_next_fast(v_fst_3473_, v_snd_3474_);
lean_dec(v_snd_3474_);
if (v_isShared_3490_ == 0)
{
lean_ctor_set(v___x_3489_, 1, v___x_3491_);
v_it_x27_3493_ = v___x_3489_;
goto v_reusejp_3492_;
}
else
{
lean_object* v_reuseFailAlloc_3496_; 
v_reuseFailAlloc_3496_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3496_, 0, v_fst_3473_);
lean_ctor_set(v_reuseFailAlloc_3496_, 1, v___x_3491_);
v_it_x27_3493_ = v_reuseFailAlloc_3496_;
goto v_reusejp_3492_;
}
v_reusejp_3492_:
{
lean_object* v___x_3494_; 
v___x_3494_ = lean_string_push(v_acc_3471_, v___x_3484_);
v_acc_3471_ = v___x_3494_;
v_a_3472_ = v_it_x27_3493_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3500_; 
v___x_3500_ = lean_box(0);
lean_inc(v_snd_3474_);
v_pos_3476_ = v_a_3472_;
v_snd_3477_ = v_snd_3474_;
v_err_3478_ = v___x_3500_;
goto v___jp_3475_;
}
v___jp_3475_:
{
uint8_t v_decide_3479_; 
v_decide_3479_ = lean_nat_dec_eq(v_snd_3474_, v_snd_3477_);
lean_dec(v_snd_3477_);
lean_dec(v_snd_3474_);
if (v_decide_3479_ == 0)
{
lean_object* v___x_3480_; 
lean_dec_ref(v_acc_3471_);
lean_inc(v_err_3478_);
v___x_3480_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3480_, 0, v_pos_3476_);
lean_ctor_set(v___x_3480_, 1, v_err_3478_);
return v___x_3480_;
}
else
{
lean_object* v___x_3481_; 
v___x_3481_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3481_, 0, v_pos_3476_);
lean_ctor_set(v___x_3481_, 1, v_acc_3471_);
return v___x_3481_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__25(lean_object* v_acc_3504_, lean_object* v_a_3505_){
_start:
{
lean_object* v_fst_3506_; lean_object* v_snd_3507_; lean_object* v_pos_3509_; lean_object* v_snd_3510_; lean_object* v_err_3511_; lean_object* v___x_3515_; uint8_t v_decide_3516_; 
v_fst_3506_ = lean_ctor_get(v_a_3505_, 0);
v_snd_3507_ = lean_ctor_get(v_a_3505_, 1);
lean_inc(v_snd_3507_);
v___x_3515_ = lean_string_utf8_byte_size(v_fst_3506_);
v_decide_3516_ = lean_nat_dec_eq(v_snd_3507_, v___x_3515_);
if (v_decide_3516_ == 0)
{
uint32_t v___x_3517_; uint32_t v_c_3518_; uint8_t v___x_3519_; 
v___x_3517_ = 119;
v_c_3518_ = lean_string_utf8_get_fast(v_fst_3506_, v_snd_3507_);
v___x_3519_ = lean_uint32_dec_eq(v_c_3518_, v___x_3517_);
if (v___x_3519_ == 0)
{
lean_object* v___x_3520_; 
v___x_3520_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__25___closed__1));
lean_inc(v_snd_3507_);
v_pos_3509_ = v_a_3505_;
v_snd_3510_ = v_snd_3507_;
v_err_3511_ = v___x_3520_;
goto v___jp_3508_;
}
else
{
lean_object* v___x_3522_; uint8_t v_isShared_3523_; uint8_t v_isSharedCheck_3530_; 
lean_inc(v_fst_3506_);
v_isSharedCheck_3530_ = !lean_is_exclusive(v_a_3505_);
if (v_isSharedCheck_3530_ == 0)
{
lean_object* v_unused_3531_; lean_object* v_unused_3532_; 
v_unused_3531_ = lean_ctor_get(v_a_3505_, 1);
lean_dec(v_unused_3531_);
v_unused_3532_ = lean_ctor_get(v_a_3505_, 0);
lean_dec(v_unused_3532_);
v___x_3522_ = v_a_3505_;
v_isShared_3523_ = v_isSharedCheck_3530_;
goto v_resetjp_3521_;
}
else
{
lean_dec(v_a_3505_);
v___x_3522_ = lean_box(0);
v_isShared_3523_ = v_isSharedCheck_3530_;
goto v_resetjp_3521_;
}
v_resetjp_3521_:
{
lean_object* v___x_3524_; lean_object* v_it_x27_3526_; 
v___x_3524_ = lean_string_utf8_next_fast(v_fst_3506_, v_snd_3507_);
lean_dec(v_snd_3507_);
if (v_isShared_3523_ == 0)
{
lean_ctor_set(v___x_3522_, 1, v___x_3524_);
v_it_x27_3526_ = v___x_3522_;
goto v_reusejp_3525_;
}
else
{
lean_object* v_reuseFailAlloc_3529_; 
v_reuseFailAlloc_3529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3529_, 0, v_fst_3506_);
lean_ctor_set(v_reuseFailAlloc_3529_, 1, v___x_3524_);
v_it_x27_3526_ = v_reuseFailAlloc_3529_;
goto v_reusejp_3525_;
}
v_reusejp_3525_:
{
lean_object* v___x_3527_; 
v___x_3527_ = lean_string_push(v_acc_3504_, v___x_3517_);
v_acc_3504_ = v___x_3527_;
v_a_3505_ = v_it_x27_3526_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3533_; 
v___x_3533_ = lean_box(0);
lean_inc(v_snd_3507_);
v_pos_3509_ = v_a_3505_;
v_snd_3510_ = v_snd_3507_;
v_err_3511_ = v___x_3533_;
goto v___jp_3508_;
}
v___jp_3508_:
{
uint8_t v_decide_3512_; 
v_decide_3512_ = lean_nat_dec_eq(v_snd_3507_, v_snd_3510_);
lean_dec(v_snd_3510_);
lean_dec(v_snd_3507_);
if (v_decide_3512_ == 0)
{
lean_object* v___x_3513_; 
lean_dec_ref(v_acc_3504_);
lean_inc(v_err_3511_);
v___x_3513_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3513_, 0, v_pos_3509_);
lean_ctor_set(v___x_3513_, 1, v_err_3511_);
return v___x_3513_;
}
else
{
lean_object* v___x_3514_; 
v___x_3514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3514_, 0, v_pos_3509_);
lean_ctor_set(v___x_3514_, 1, v_acc_3504_);
return v___x_3514_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__28(lean_object* v_acc_3537_, lean_object* v_a_3538_){
_start:
{
lean_object* v_fst_3539_; lean_object* v_snd_3540_; lean_object* v_pos_3542_; lean_object* v_snd_3543_; lean_object* v_err_3544_; lean_object* v___x_3548_; uint8_t v_decide_3549_; 
v_fst_3539_ = lean_ctor_get(v_a_3538_, 0);
v_snd_3540_ = lean_ctor_get(v_a_3538_, 1);
lean_inc(v_snd_3540_);
v___x_3548_ = lean_string_utf8_byte_size(v_fst_3539_);
v_decide_3549_ = lean_nat_dec_eq(v_snd_3540_, v___x_3548_);
if (v_decide_3549_ == 0)
{
uint32_t v___x_3550_; uint32_t v_c_3551_; uint8_t v___x_3552_; 
v___x_3550_ = 100;
v_c_3551_ = lean_string_utf8_get_fast(v_fst_3539_, v_snd_3540_);
v___x_3552_ = lean_uint32_dec_eq(v_c_3551_, v___x_3550_);
if (v___x_3552_ == 0)
{
lean_object* v___x_3553_; 
v___x_3553_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__28___closed__1));
lean_inc(v_snd_3540_);
v_pos_3542_ = v_a_3538_;
v_snd_3543_ = v_snd_3540_;
v_err_3544_ = v___x_3553_;
goto v___jp_3541_;
}
else
{
lean_object* v___x_3555_; uint8_t v_isShared_3556_; uint8_t v_isSharedCheck_3563_; 
lean_inc(v_fst_3539_);
v_isSharedCheck_3563_ = !lean_is_exclusive(v_a_3538_);
if (v_isSharedCheck_3563_ == 0)
{
lean_object* v_unused_3564_; lean_object* v_unused_3565_; 
v_unused_3564_ = lean_ctor_get(v_a_3538_, 1);
lean_dec(v_unused_3564_);
v_unused_3565_ = lean_ctor_get(v_a_3538_, 0);
lean_dec(v_unused_3565_);
v___x_3555_ = v_a_3538_;
v_isShared_3556_ = v_isSharedCheck_3563_;
goto v_resetjp_3554_;
}
else
{
lean_dec(v_a_3538_);
v___x_3555_ = lean_box(0);
v_isShared_3556_ = v_isSharedCheck_3563_;
goto v_resetjp_3554_;
}
v_resetjp_3554_:
{
lean_object* v___x_3557_; lean_object* v_it_x27_3559_; 
v___x_3557_ = lean_string_utf8_next_fast(v_fst_3539_, v_snd_3540_);
lean_dec(v_snd_3540_);
if (v_isShared_3556_ == 0)
{
lean_ctor_set(v___x_3555_, 1, v___x_3557_);
v_it_x27_3559_ = v___x_3555_;
goto v_reusejp_3558_;
}
else
{
lean_object* v_reuseFailAlloc_3562_; 
v_reuseFailAlloc_3562_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3562_, 0, v_fst_3539_);
lean_ctor_set(v_reuseFailAlloc_3562_, 1, v___x_3557_);
v_it_x27_3559_ = v_reuseFailAlloc_3562_;
goto v_reusejp_3558_;
}
v_reusejp_3558_:
{
lean_object* v___x_3560_; 
v___x_3560_ = lean_string_push(v_acc_3537_, v___x_3550_);
v_acc_3537_ = v___x_3560_;
v_a_3538_ = v_it_x27_3559_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3566_; 
v___x_3566_ = lean_box(0);
lean_inc(v_snd_3540_);
v_pos_3542_ = v_a_3538_;
v_snd_3543_ = v_snd_3540_;
v_err_3544_ = v___x_3566_;
goto v___jp_3541_;
}
v___jp_3541_:
{
uint8_t v_decide_3545_; 
v_decide_3545_ = lean_nat_dec_eq(v_snd_3540_, v_snd_3543_);
lean_dec(v_snd_3543_);
lean_dec(v_snd_3540_);
if (v_decide_3545_ == 0)
{
lean_object* v___x_3546_; 
lean_dec_ref(v_acc_3537_);
lean_inc(v_err_3544_);
v___x_3546_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3546_, 0, v_pos_3542_);
lean_ctor_set(v___x_3546_, 1, v_err_3544_);
return v___x_3546_;
}
else
{
lean_object* v___x_3547_; 
v___x_3547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3547_, 0, v_pos_3542_);
lean_ctor_set(v___x_3547_, 1, v_acc_3537_);
return v___x_3547_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__21(lean_object* v_acc_3570_, lean_object* v_a_3571_){
_start:
{
lean_object* v_fst_3572_; lean_object* v_snd_3573_; lean_object* v_pos_3575_; lean_object* v_snd_3576_; lean_object* v_err_3577_; lean_object* v___x_3581_; uint8_t v_decide_3582_; 
v_fst_3572_ = lean_ctor_get(v_a_3571_, 0);
v_snd_3573_ = lean_ctor_get(v_a_3571_, 1);
lean_inc(v_snd_3573_);
v___x_3581_ = lean_string_utf8_byte_size(v_fst_3572_);
v_decide_3582_ = lean_nat_dec_eq(v_snd_3573_, v___x_3581_);
if (v_decide_3582_ == 0)
{
uint32_t v___x_3583_; uint32_t v_c_3584_; uint8_t v___x_3585_; 
v___x_3583_ = 99;
v_c_3584_ = lean_string_utf8_get_fast(v_fst_3572_, v_snd_3573_);
v___x_3585_ = lean_uint32_dec_eq(v_c_3584_, v___x_3583_);
if (v___x_3585_ == 0)
{
lean_object* v___x_3586_; 
v___x_3586_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__21___closed__1));
lean_inc(v_snd_3573_);
v_pos_3575_ = v_a_3571_;
v_snd_3576_ = v_snd_3573_;
v_err_3577_ = v___x_3586_;
goto v___jp_3574_;
}
else
{
lean_object* v___x_3588_; uint8_t v_isShared_3589_; uint8_t v_isSharedCheck_3596_; 
lean_inc(v_fst_3572_);
v_isSharedCheck_3596_ = !lean_is_exclusive(v_a_3571_);
if (v_isSharedCheck_3596_ == 0)
{
lean_object* v_unused_3597_; lean_object* v_unused_3598_; 
v_unused_3597_ = lean_ctor_get(v_a_3571_, 1);
lean_dec(v_unused_3597_);
v_unused_3598_ = lean_ctor_get(v_a_3571_, 0);
lean_dec(v_unused_3598_);
v___x_3588_ = v_a_3571_;
v_isShared_3589_ = v_isSharedCheck_3596_;
goto v_resetjp_3587_;
}
else
{
lean_dec(v_a_3571_);
v___x_3588_ = lean_box(0);
v_isShared_3589_ = v_isSharedCheck_3596_;
goto v_resetjp_3587_;
}
v_resetjp_3587_:
{
lean_object* v___x_3590_; lean_object* v_it_x27_3592_; 
v___x_3590_ = lean_string_utf8_next_fast(v_fst_3572_, v_snd_3573_);
lean_dec(v_snd_3573_);
if (v_isShared_3589_ == 0)
{
lean_ctor_set(v___x_3588_, 1, v___x_3590_);
v_it_x27_3592_ = v___x_3588_;
goto v_reusejp_3591_;
}
else
{
lean_object* v_reuseFailAlloc_3595_; 
v_reuseFailAlloc_3595_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3595_, 0, v_fst_3572_);
lean_ctor_set(v_reuseFailAlloc_3595_, 1, v___x_3590_);
v_it_x27_3592_ = v_reuseFailAlloc_3595_;
goto v_reusejp_3591_;
}
v_reusejp_3591_:
{
lean_object* v___x_3593_; 
v___x_3593_ = lean_string_push(v_acc_3570_, v___x_3583_);
v_acc_3570_ = v___x_3593_;
v_a_3571_ = v_it_x27_3592_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3599_; 
v___x_3599_ = lean_box(0);
lean_inc(v_snd_3573_);
v_pos_3575_ = v_a_3571_;
v_snd_3576_ = v_snd_3573_;
v_err_3577_ = v___x_3599_;
goto v___jp_3574_;
}
v___jp_3574_:
{
uint8_t v_decide_3578_; 
v_decide_3578_ = lean_nat_dec_eq(v_snd_3573_, v_snd_3576_);
lean_dec(v_snd_3576_);
lean_dec(v_snd_3573_);
if (v_decide_3578_ == 0)
{
lean_object* v___x_3579_; 
lean_dec_ref(v_acc_3570_);
lean_inc(v_err_3577_);
v___x_3579_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3579_, 0, v_pos_3575_);
lean_ctor_set(v___x_3579_, 1, v_err_3577_);
return v___x_3579_;
}
else
{
lean_object* v___x_3580_; 
v___x_3580_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3580_, 0, v_pos_3575_);
lean_ctor_set(v___x_3580_, 1, v_acc_3570_);
return v___x_3580_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__23(lean_object* v_acc_3603_, lean_object* v_a_3604_){
_start:
{
lean_object* v_fst_3605_; lean_object* v_snd_3606_; lean_object* v_pos_3608_; lean_object* v_snd_3609_; lean_object* v_err_3610_; lean_object* v___x_3614_; uint8_t v_decide_3615_; 
v_fst_3605_ = lean_ctor_get(v_a_3604_, 0);
v_snd_3606_ = lean_ctor_get(v_a_3604_, 1);
lean_inc(v_snd_3606_);
v___x_3614_ = lean_string_utf8_byte_size(v_fst_3605_);
v_decide_3615_ = lean_nat_dec_eq(v_snd_3606_, v___x_3614_);
if (v_decide_3615_ == 0)
{
uint32_t v___x_3616_; uint32_t v_c_3617_; uint8_t v___x_3618_; 
v___x_3616_ = 69;
v_c_3617_ = lean_string_utf8_get_fast(v_fst_3605_, v_snd_3606_);
v___x_3618_ = lean_uint32_dec_eq(v_c_3617_, v___x_3616_);
if (v___x_3618_ == 0)
{
lean_object* v___x_3619_; 
v___x_3619_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__23___closed__1));
lean_inc(v_snd_3606_);
v_pos_3608_ = v_a_3604_;
v_snd_3609_ = v_snd_3606_;
v_err_3610_ = v___x_3619_;
goto v___jp_3607_;
}
else
{
lean_object* v___x_3621_; uint8_t v_isShared_3622_; uint8_t v_isSharedCheck_3629_; 
lean_inc(v_fst_3605_);
v_isSharedCheck_3629_ = !lean_is_exclusive(v_a_3604_);
if (v_isSharedCheck_3629_ == 0)
{
lean_object* v_unused_3630_; lean_object* v_unused_3631_; 
v_unused_3630_ = lean_ctor_get(v_a_3604_, 1);
lean_dec(v_unused_3630_);
v_unused_3631_ = lean_ctor_get(v_a_3604_, 0);
lean_dec(v_unused_3631_);
v___x_3621_ = v_a_3604_;
v_isShared_3622_ = v_isSharedCheck_3629_;
goto v_resetjp_3620_;
}
else
{
lean_dec(v_a_3604_);
v___x_3621_ = lean_box(0);
v_isShared_3622_ = v_isSharedCheck_3629_;
goto v_resetjp_3620_;
}
v_resetjp_3620_:
{
lean_object* v___x_3623_; lean_object* v_it_x27_3625_; 
v___x_3623_ = lean_string_utf8_next_fast(v_fst_3605_, v_snd_3606_);
lean_dec(v_snd_3606_);
if (v_isShared_3622_ == 0)
{
lean_ctor_set(v___x_3621_, 1, v___x_3623_);
v_it_x27_3625_ = v___x_3621_;
goto v_reusejp_3624_;
}
else
{
lean_object* v_reuseFailAlloc_3628_; 
v_reuseFailAlloc_3628_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3628_, 0, v_fst_3605_);
lean_ctor_set(v_reuseFailAlloc_3628_, 1, v___x_3623_);
v_it_x27_3625_ = v_reuseFailAlloc_3628_;
goto v_reusejp_3624_;
}
v_reusejp_3624_:
{
lean_object* v___x_3626_; 
v___x_3626_ = lean_string_push(v_acc_3603_, v___x_3616_);
v_acc_3603_ = v___x_3626_;
v_a_3604_ = v_it_x27_3625_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3632_; 
v___x_3632_ = lean_box(0);
lean_inc(v_snd_3606_);
v_pos_3608_ = v_a_3604_;
v_snd_3609_ = v_snd_3606_;
v_err_3610_ = v___x_3632_;
goto v___jp_3607_;
}
v___jp_3607_:
{
uint8_t v_decide_3611_; 
v_decide_3611_ = lean_nat_dec_eq(v_snd_3606_, v_snd_3609_);
lean_dec(v_snd_3609_);
lean_dec(v_snd_3606_);
if (v_decide_3611_ == 0)
{
lean_object* v___x_3612_; 
lean_dec_ref(v_acc_3603_);
lean_inc(v_err_3610_);
v___x_3612_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3612_, 0, v_pos_3608_);
lean_ctor_set(v___x_3612_, 1, v_err_3610_);
return v___x_3612_;
}
else
{
lean_object* v___x_3613_; 
v___x_3613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3613_, 0, v_pos_3608_);
lean_ctor_set(v___x_3613_, 1, v_acc_3603_);
return v___x_3613_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__19(lean_object* v_acc_3636_, lean_object* v_a_3637_){
_start:
{
lean_object* v_fst_3638_; lean_object* v_snd_3639_; lean_object* v_pos_3641_; lean_object* v_snd_3642_; lean_object* v_err_3643_; lean_object* v___x_3647_; uint8_t v_decide_3648_; 
v_fst_3638_ = lean_ctor_get(v_a_3637_, 0);
v_snd_3639_ = lean_ctor_get(v_a_3637_, 1);
lean_inc(v_snd_3639_);
v___x_3647_ = lean_string_utf8_byte_size(v_fst_3638_);
v_decide_3648_ = lean_nat_dec_eq(v_snd_3639_, v___x_3647_);
if (v_decide_3648_ == 0)
{
uint32_t v___x_3649_; uint32_t v_c_3650_; uint8_t v___x_3651_; 
v___x_3649_ = 97;
v_c_3650_ = lean_string_utf8_get_fast(v_fst_3638_, v_snd_3639_);
v___x_3651_ = lean_uint32_dec_eq(v_c_3650_, v___x_3649_);
if (v___x_3651_ == 0)
{
lean_object* v___x_3652_; 
v___x_3652_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__19___closed__1));
lean_inc(v_snd_3639_);
v_pos_3641_ = v_a_3637_;
v_snd_3642_ = v_snd_3639_;
v_err_3643_ = v___x_3652_;
goto v___jp_3640_;
}
else
{
lean_object* v___x_3654_; uint8_t v_isShared_3655_; uint8_t v_isSharedCheck_3662_; 
lean_inc(v_fst_3638_);
v_isSharedCheck_3662_ = !lean_is_exclusive(v_a_3637_);
if (v_isSharedCheck_3662_ == 0)
{
lean_object* v_unused_3663_; lean_object* v_unused_3664_; 
v_unused_3663_ = lean_ctor_get(v_a_3637_, 1);
lean_dec(v_unused_3663_);
v_unused_3664_ = lean_ctor_get(v_a_3637_, 0);
lean_dec(v_unused_3664_);
v___x_3654_ = v_a_3637_;
v_isShared_3655_ = v_isSharedCheck_3662_;
goto v_resetjp_3653_;
}
else
{
lean_dec(v_a_3637_);
v___x_3654_ = lean_box(0);
v_isShared_3655_ = v_isSharedCheck_3662_;
goto v_resetjp_3653_;
}
v_resetjp_3653_:
{
lean_object* v___x_3656_; lean_object* v_it_x27_3658_; 
v___x_3656_ = lean_string_utf8_next_fast(v_fst_3638_, v_snd_3639_);
lean_dec(v_snd_3639_);
if (v_isShared_3655_ == 0)
{
lean_ctor_set(v___x_3654_, 1, v___x_3656_);
v_it_x27_3658_ = v___x_3654_;
goto v_reusejp_3657_;
}
else
{
lean_object* v_reuseFailAlloc_3661_; 
v_reuseFailAlloc_3661_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3661_, 0, v_fst_3638_);
lean_ctor_set(v_reuseFailAlloc_3661_, 1, v___x_3656_);
v_it_x27_3658_ = v_reuseFailAlloc_3661_;
goto v_reusejp_3657_;
}
v_reusejp_3657_:
{
lean_object* v___x_3659_; 
v___x_3659_ = lean_string_push(v_acc_3636_, v___x_3649_);
v_acc_3636_ = v___x_3659_;
v_a_3637_ = v_it_x27_3658_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3665_; 
v___x_3665_ = lean_box(0);
lean_inc(v_snd_3639_);
v_pos_3641_ = v_a_3637_;
v_snd_3642_ = v_snd_3639_;
v_err_3643_ = v___x_3665_;
goto v___jp_3640_;
}
v___jp_3640_:
{
uint8_t v_decide_3644_; 
v_decide_3644_ = lean_nat_dec_eq(v_snd_3639_, v_snd_3642_);
lean_dec(v_snd_3642_);
lean_dec(v_snd_3639_);
if (v_decide_3644_ == 0)
{
lean_object* v___x_3645_; 
lean_dec_ref(v_acc_3636_);
lean_inc(v_err_3643_);
v___x_3645_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3645_, 0, v_pos_3641_);
lean_ctor_set(v___x_3645_, 1, v_err_3643_);
return v___x_3645_;
}
else
{
lean_object* v___x_3646_; 
v___x_3646_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3646_, 0, v_pos_3641_);
lean_ctor_set(v___x_3646_, 1, v_acc_3636_);
return v___x_3646_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__3(lean_object* v_acc_3669_, lean_object* v_a_3670_){
_start:
{
lean_object* v_fst_3671_; lean_object* v_snd_3672_; lean_object* v_pos_3674_; lean_object* v_snd_3675_; lean_object* v_err_3676_; lean_object* v___x_3680_; uint8_t v_decide_3681_; 
v_fst_3671_ = lean_ctor_get(v_a_3670_, 0);
v_snd_3672_ = lean_ctor_get(v_a_3670_, 1);
lean_inc(v_snd_3672_);
v___x_3680_ = lean_string_utf8_byte_size(v_fst_3671_);
v_decide_3681_ = lean_nat_dec_eq(v_snd_3672_, v___x_3680_);
if (v_decide_3681_ == 0)
{
uint32_t v___x_3682_; uint32_t v_c_3683_; uint8_t v___x_3684_; 
v___x_3682_ = 79;
v_c_3683_ = lean_string_utf8_get_fast(v_fst_3671_, v_snd_3672_);
v___x_3684_ = lean_uint32_dec_eq(v_c_3683_, v___x_3682_);
if (v___x_3684_ == 0)
{
lean_object* v___x_3685_; 
v___x_3685_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__3___closed__1));
lean_inc(v_snd_3672_);
v_pos_3674_ = v_a_3670_;
v_snd_3675_ = v_snd_3672_;
v_err_3676_ = v___x_3685_;
goto v___jp_3673_;
}
else
{
lean_object* v___x_3687_; uint8_t v_isShared_3688_; uint8_t v_isSharedCheck_3695_; 
lean_inc(v_fst_3671_);
v_isSharedCheck_3695_ = !lean_is_exclusive(v_a_3670_);
if (v_isSharedCheck_3695_ == 0)
{
lean_object* v_unused_3696_; lean_object* v_unused_3697_; 
v_unused_3696_ = lean_ctor_get(v_a_3670_, 1);
lean_dec(v_unused_3696_);
v_unused_3697_ = lean_ctor_get(v_a_3670_, 0);
lean_dec(v_unused_3697_);
v___x_3687_ = v_a_3670_;
v_isShared_3688_ = v_isSharedCheck_3695_;
goto v_resetjp_3686_;
}
else
{
lean_dec(v_a_3670_);
v___x_3687_ = lean_box(0);
v_isShared_3688_ = v_isSharedCheck_3695_;
goto v_resetjp_3686_;
}
v_resetjp_3686_:
{
lean_object* v___x_3689_; lean_object* v_it_x27_3691_; 
v___x_3689_ = lean_string_utf8_next_fast(v_fst_3671_, v_snd_3672_);
lean_dec(v_snd_3672_);
if (v_isShared_3688_ == 0)
{
lean_ctor_set(v___x_3687_, 1, v___x_3689_);
v_it_x27_3691_ = v___x_3687_;
goto v_reusejp_3690_;
}
else
{
lean_object* v_reuseFailAlloc_3694_; 
v_reuseFailAlloc_3694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3694_, 0, v_fst_3671_);
lean_ctor_set(v_reuseFailAlloc_3694_, 1, v___x_3689_);
v_it_x27_3691_ = v_reuseFailAlloc_3694_;
goto v_reusejp_3690_;
}
v_reusejp_3690_:
{
lean_object* v___x_3692_; 
v___x_3692_ = lean_string_push(v_acc_3669_, v___x_3682_);
v_acc_3669_ = v___x_3692_;
v_a_3670_ = v_it_x27_3691_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3698_; 
v___x_3698_ = lean_box(0);
lean_inc(v_snd_3672_);
v_pos_3674_ = v_a_3670_;
v_snd_3675_ = v_snd_3672_;
v_err_3676_ = v___x_3698_;
goto v___jp_3673_;
}
v___jp_3673_:
{
uint8_t v_decide_3677_; 
v_decide_3677_ = lean_nat_dec_eq(v_snd_3672_, v_snd_3675_);
lean_dec(v_snd_3675_);
lean_dec(v_snd_3672_);
if (v_decide_3677_ == 0)
{
lean_object* v___x_3678_; 
lean_dec_ref(v_acc_3669_);
lean_inc(v_err_3676_);
v___x_3678_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3678_, 0, v_pos_3674_);
lean_ctor_set(v___x_3678_, 1, v_err_3676_);
return v___x_3678_;
}
else
{
lean_object* v___x_3679_; 
v___x_3679_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3679_, 0, v_pos_3674_);
lean_ctor_set(v___x_3679_, 1, v_acc_3669_);
return v___x_3679_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__9(lean_object* v_acc_3702_, lean_object* v_a_3703_){
_start:
{
lean_object* v_fst_3704_; lean_object* v_snd_3705_; lean_object* v_pos_3707_; lean_object* v_snd_3708_; lean_object* v_err_3709_; lean_object* v___x_3713_; uint8_t v_decide_3714_; 
v_fst_3704_ = lean_ctor_get(v_a_3703_, 0);
v_snd_3705_ = lean_ctor_get(v_a_3703_, 1);
lean_inc(v_snd_3705_);
v___x_3713_ = lean_string_utf8_byte_size(v_fst_3704_);
v_decide_3714_ = lean_nat_dec_eq(v_snd_3705_, v___x_3713_);
if (v_decide_3714_ == 0)
{
uint32_t v___x_3715_; uint32_t v_c_3716_; uint8_t v___x_3717_; 
v___x_3715_ = 65;
v_c_3716_ = lean_string_utf8_get_fast(v_fst_3704_, v_snd_3705_);
v___x_3717_ = lean_uint32_dec_eq(v_c_3716_, v___x_3715_);
if (v___x_3717_ == 0)
{
lean_object* v___x_3718_; 
v___x_3718_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__9___closed__1));
lean_inc(v_snd_3705_);
v_pos_3707_ = v_a_3703_;
v_snd_3708_ = v_snd_3705_;
v_err_3709_ = v___x_3718_;
goto v___jp_3706_;
}
else
{
lean_object* v___x_3720_; uint8_t v_isShared_3721_; uint8_t v_isSharedCheck_3728_; 
lean_inc(v_fst_3704_);
v_isSharedCheck_3728_ = !lean_is_exclusive(v_a_3703_);
if (v_isSharedCheck_3728_ == 0)
{
lean_object* v_unused_3729_; lean_object* v_unused_3730_; 
v_unused_3729_ = lean_ctor_get(v_a_3703_, 1);
lean_dec(v_unused_3729_);
v_unused_3730_ = lean_ctor_get(v_a_3703_, 0);
lean_dec(v_unused_3730_);
v___x_3720_ = v_a_3703_;
v_isShared_3721_ = v_isSharedCheck_3728_;
goto v_resetjp_3719_;
}
else
{
lean_dec(v_a_3703_);
v___x_3720_ = lean_box(0);
v_isShared_3721_ = v_isSharedCheck_3728_;
goto v_resetjp_3719_;
}
v_resetjp_3719_:
{
lean_object* v___x_3722_; lean_object* v_it_x27_3724_; 
v___x_3722_ = lean_string_utf8_next_fast(v_fst_3704_, v_snd_3705_);
lean_dec(v_snd_3705_);
if (v_isShared_3721_ == 0)
{
lean_ctor_set(v___x_3720_, 1, v___x_3722_);
v_it_x27_3724_ = v___x_3720_;
goto v_reusejp_3723_;
}
else
{
lean_object* v_reuseFailAlloc_3727_; 
v_reuseFailAlloc_3727_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3727_, 0, v_fst_3704_);
lean_ctor_set(v_reuseFailAlloc_3727_, 1, v___x_3722_);
v_it_x27_3724_ = v_reuseFailAlloc_3727_;
goto v_reusejp_3723_;
}
v_reusejp_3723_:
{
lean_object* v___x_3725_; 
v___x_3725_ = lean_string_push(v_acc_3702_, v___x_3715_);
v_acc_3702_ = v___x_3725_;
v_a_3703_ = v_it_x27_3724_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3731_; 
v___x_3731_ = lean_box(0);
lean_inc(v_snd_3705_);
v_pos_3707_ = v_a_3703_;
v_snd_3708_ = v_snd_3705_;
v_err_3709_ = v___x_3731_;
goto v___jp_3706_;
}
v___jp_3706_:
{
uint8_t v_decide_3710_; 
v_decide_3710_ = lean_nat_dec_eq(v_snd_3705_, v_snd_3708_);
lean_dec(v_snd_3708_);
lean_dec(v_snd_3705_);
if (v_decide_3710_ == 0)
{
lean_object* v___x_3711_; 
lean_dec_ref(v_acc_3702_);
lean_inc(v_err_3709_);
v___x_3711_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3711_, 0, v_pos_3707_);
lean_ctor_set(v___x_3711_, 1, v_err_3709_);
return v___x_3711_;
}
else
{
lean_object* v___x_3712_; 
v___x_3712_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3712_, 0, v_pos_3707_);
lean_ctor_set(v___x_3712_, 1, v_acc_3702_);
return v___x_3712_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__29(lean_object* v_acc_3735_, lean_object* v_a_3736_){
_start:
{
lean_object* v_fst_3737_; lean_object* v_snd_3738_; lean_object* v_pos_3740_; lean_object* v_snd_3741_; lean_object* v_err_3742_; lean_object* v___x_3746_; uint8_t v_decide_3747_; 
v_fst_3737_ = lean_ctor_get(v_a_3736_, 0);
v_snd_3738_ = lean_ctor_get(v_a_3736_, 1);
lean_inc(v_snd_3738_);
v___x_3746_ = lean_string_utf8_byte_size(v_fst_3737_);
v_decide_3747_ = lean_nat_dec_eq(v_snd_3738_, v___x_3746_);
if (v_decide_3747_ == 0)
{
uint32_t v___x_3748_; uint32_t v_c_3749_; uint8_t v___x_3750_; 
v___x_3748_ = 76;
v_c_3749_ = lean_string_utf8_get_fast(v_fst_3737_, v_snd_3738_);
v___x_3750_ = lean_uint32_dec_eq(v_c_3749_, v___x_3748_);
if (v___x_3750_ == 0)
{
lean_object* v___x_3751_; 
v___x_3751_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__29___closed__1));
lean_inc(v_snd_3738_);
v_pos_3740_ = v_a_3736_;
v_snd_3741_ = v_snd_3738_;
v_err_3742_ = v___x_3751_;
goto v___jp_3739_;
}
else
{
lean_object* v___x_3753_; uint8_t v_isShared_3754_; uint8_t v_isSharedCheck_3761_; 
lean_inc(v_fst_3737_);
v_isSharedCheck_3761_ = !lean_is_exclusive(v_a_3736_);
if (v_isSharedCheck_3761_ == 0)
{
lean_object* v_unused_3762_; lean_object* v_unused_3763_; 
v_unused_3762_ = lean_ctor_get(v_a_3736_, 1);
lean_dec(v_unused_3762_);
v_unused_3763_ = lean_ctor_get(v_a_3736_, 0);
lean_dec(v_unused_3763_);
v___x_3753_ = v_a_3736_;
v_isShared_3754_ = v_isSharedCheck_3761_;
goto v_resetjp_3752_;
}
else
{
lean_dec(v_a_3736_);
v___x_3753_ = lean_box(0);
v_isShared_3754_ = v_isSharedCheck_3761_;
goto v_resetjp_3752_;
}
v_resetjp_3752_:
{
lean_object* v___x_3755_; lean_object* v_it_x27_3757_; 
v___x_3755_ = lean_string_utf8_next_fast(v_fst_3737_, v_snd_3738_);
lean_dec(v_snd_3738_);
if (v_isShared_3754_ == 0)
{
lean_ctor_set(v___x_3753_, 1, v___x_3755_);
v_it_x27_3757_ = v___x_3753_;
goto v_reusejp_3756_;
}
else
{
lean_object* v_reuseFailAlloc_3760_; 
v_reuseFailAlloc_3760_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3760_, 0, v_fst_3737_);
lean_ctor_set(v_reuseFailAlloc_3760_, 1, v___x_3755_);
v_it_x27_3757_ = v_reuseFailAlloc_3760_;
goto v_reusejp_3756_;
}
v_reusejp_3756_:
{
lean_object* v___x_3758_; 
v___x_3758_ = lean_string_push(v_acc_3735_, v___x_3748_);
v_acc_3735_ = v___x_3758_;
v_a_3736_ = v_it_x27_3757_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3764_; 
v___x_3764_ = lean_box(0);
lean_inc(v_snd_3738_);
v_pos_3740_ = v_a_3736_;
v_snd_3741_ = v_snd_3738_;
v_err_3742_ = v___x_3764_;
goto v___jp_3739_;
}
v___jp_3739_:
{
uint8_t v_decide_3743_; 
v_decide_3743_ = lean_nat_dec_eq(v_snd_3738_, v_snd_3741_);
lean_dec(v_snd_3741_);
lean_dec(v_snd_3738_);
if (v_decide_3743_ == 0)
{
lean_object* v___x_3744_; 
lean_dec_ref(v_acc_3735_);
lean_inc(v_err_3742_);
v___x_3744_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3744_, 0, v_pos_3740_);
lean_ctor_set(v___x_3744_, 1, v_err_3742_);
return v___x_3744_;
}
else
{
lean_object* v___x_3745_; 
v___x_3745_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3745_, 0, v_pos_3740_);
lean_ctor_set(v___x_3745_, 1, v_acc_3735_);
return v___x_3745_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__26(lean_object* v_acc_3768_, lean_object* v_a_3769_){
_start:
{
lean_object* v_fst_3770_; lean_object* v_snd_3771_; lean_object* v_pos_3773_; lean_object* v_snd_3774_; lean_object* v_err_3775_; lean_object* v___x_3779_; uint8_t v_decide_3780_; 
v_fst_3770_ = lean_ctor_get(v_a_3769_, 0);
v_snd_3771_ = lean_ctor_get(v_a_3769_, 1);
lean_inc(v_snd_3771_);
v___x_3779_ = lean_string_utf8_byte_size(v_fst_3770_);
v_decide_3780_ = lean_nat_dec_eq(v_snd_3771_, v___x_3779_);
if (v_decide_3780_ == 0)
{
uint32_t v___x_3781_; uint32_t v_c_3782_; uint8_t v___x_3783_; 
v___x_3781_ = 113;
v_c_3782_ = lean_string_utf8_get_fast(v_fst_3770_, v_snd_3771_);
v___x_3783_ = lean_uint32_dec_eq(v_c_3782_, v___x_3781_);
if (v___x_3783_ == 0)
{
lean_object* v___x_3784_; 
v___x_3784_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__26___closed__1));
lean_inc(v_snd_3771_);
v_pos_3773_ = v_a_3769_;
v_snd_3774_ = v_snd_3771_;
v_err_3775_ = v___x_3784_;
goto v___jp_3772_;
}
else
{
lean_object* v___x_3786_; uint8_t v_isShared_3787_; uint8_t v_isSharedCheck_3794_; 
lean_inc(v_fst_3770_);
v_isSharedCheck_3794_ = !lean_is_exclusive(v_a_3769_);
if (v_isSharedCheck_3794_ == 0)
{
lean_object* v_unused_3795_; lean_object* v_unused_3796_; 
v_unused_3795_ = lean_ctor_get(v_a_3769_, 1);
lean_dec(v_unused_3795_);
v_unused_3796_ = lean_ctor_get(v_a_3769_, 0);
lean_dec(v_unused_3796_);
v___x_3786_ = v_a_3769_;
v_isShared_3787_ = v_isSharedCheck_3794_;
goto v_resetjp_3785_;
}
else
{
lean_dec(v_a_3769_);
v___x_3786_ = lean_box(0);
v_isShared_3787_ = v_isSharedCheck_3794_;
goto v_resetjp_3785_;
}
v_resetjp_3785_:
{
lean_object* v___x_3788_; lean_object* v_it_x27_3790_; 
v___x_3788_ = lean_string_utf8_next_fast(v_fst_3770_, v_snd_3771_);
lean_dec(v_snd_3771_);
if (v_isShared_3787_ == 0)
{
lean_ctor_set(v___x_3786_, 1, v___x_3788_);
v_it_x27_3790_ = v___x_3786_;
goto v_reusejp_3789_;
}
else
{
lean_object* v_reuseFailAlloc_3793_; 
v_reuseFailAlloc_3793_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3793_, 0, v_fst_3770_);
lean_ctor_set(v_reuseFailAlloc_3793_, 1, v___x_3788_);
v_it_x27_3790_ = v_reuseFailAlloc_3793_;
goto v_reusejp_3789_;
}
v_reusejp_3789_:
{
lean_object* v___x_3791_; 
v___x_3791_ = lean_string_push(v_acc_3768_, v___x_3781_);
v_acc_3768_ = v___x_3791_;
v_a_3769_ = v_it_x27_3790_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3797_; 
v___x_3797_ = lean_box(0);
lean_inc(v_snd_3771_);
v_pos_3773_ = v_a_3769_;
v_snd_3774_ = v_snd_3771_;
v_err_3775_ = v___x_3797_;
goto v___jp_3772_;
}
v___jp_3772_:
{
uint8_t v_decide_3776_; 
v_decide_3776_ = lean_nat_dec_eq(v_snd_3771_, v_snd_3774_);
lean_dec(v_snd_3774_);
lean_dec(v_snd_3771_);
if (v_decide_3776_ == 0)
{
lean_object* v___x_3777_; 
lean_dec_ref(v_acc_3768_);
lean_inc(v_err_3775_);
v___x_3777_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3777_, 0, v_pos_3773_);
lean_ctor_set(v___x_3777_, 1, v_err_3775_);
return v___x_3777_;
}
else
{
lean_object* v___x_3778_; 
v___x_3778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3778_, 0, v_pos_3773_);
lean_ctor_set(v___x_3778_, 1, v_acc_3768_);
return v___x_3778_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__13(lean_object* v_acc_3801_, lean_object* v_a_3802_){
_start:
{
lean_object* v_fst_3803_; lean_object* v_snd_3804_; lean_object* v_pos_3806_; lean_object* v_snd_3807_; lean_object* v_err_3808_; lean_object* v___x_3812_; uint8_t v_decide_3813_; 
v_fst_3803_ = lean_ctor_get(v_a_3802_, 0);
v_snd_3804_ = lean_ctor_get(v_a_3802_, 1);
lean_inc(v_snd_3804_);
v___x_3812_ = lean_string_utf8_byte_size(v_fst_3803_);
v_decide_3813_ = lean_nat_dec_eq(v_snd_3804_, v___x_3812_);
if (v_decide_3813_ == 0)
{
uint32_t v___x_3814_; uint32_t v_c_3815_; uint8_t v___x_3816_; 
v___x_3814_ = 72;
v_c_3815_ = lean_string_utf8_get_fast(v_fst_3803_, v_snd_3804_);
v___x_3816_ = lean_uint32_dec_eq(v_c_3815_, v___x_3814_);
if (v___x_3816_ == 0)
{
lean_object* v___x_3817_; 
v___x_3817_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__13___closed__1));
lean_inc(v_snd_3804_);
v_pos_3806_ = v_a_3802_;
v_snd_3807_ = v_snd_3804_;
v_err_3808_ = v___x_3817_;
goto v___jp_3805_;
}
else
{
lean_object* v___x_3819_; uint8_t v_isShared_3820_; uint8_t v_isSharedCheck_3827_; 
lean_inc(v_fst_3803_);
v_isSharedCheck_3827_ = !lean_is_exclusive(v_a_3802_);
if (v_isSharedCheck_3827_ == 0)
{
lean_object* v_unused_3828_; lean_object* v_unused_3829_; 
v_unused_3828_ = lean_ctor_get(v_a_3802_, 1);
lean_dec(v_unused_3828_);
v_unused_3829_ = lean_ctor_get(v_a_3802_, 0);
lean_dec(v_unused_3829_);
v___x_3819_ = v_a_3802_;
v_isShared_3820_ = v_isSharedCheck_3827_;
goto v_resetjp_3818_;
}
else
{
lean_dec(v_a_3802_);
v___x_3819_ = lean_box(0);
v_isShared_3820_ = v_isSharedCheck_3827_;
goto v_resetjp_3818_;
}
v_resetjp_3818_:
{
lean_object* v___x_3821_; lean_object* v_it_x27_3823_; 
v___x_3821_ = lean_string_utf8_next_fast(v_fst_3803_, v_snd_3804_);
lean_dec(v_snd_3804_);
if (v_isShared_3820_ == 0)
{
lean_ctor_set(v___x_3819_, 1, v___x_3821_);
v_it_x27_3823_ = v___x_3819_;
goto v_reusejp_3822_;
}
else
{
lean_object* v_reuseFailAlloc_3826_; 
v_reuseFailAlloc_3826_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3826_, 0, v_fst_3803_);
lean_ctor_set(v_reuseFailAlloc_3826_, 1, v___x_3821_);
v_it_x27_3823_ = v_reuseFailAlloc_3826_;
goto v_reusejp_3822_;
}
v_reusejp_3822_:
{
lean_object* v___x_3824_; 
v___x_3824_ = lean_string_push(v_acc_3801_, v___x_3814_);
v_acc_3801_ = v___x_3824_;
v_a_3802_ = v_it_x27_3823_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3830_; 
v___x_3830_ = lean_box(0);
lean_inc(v_snd_3804_);
v_pos_3806_ = v_a_3802_;
v_snd_3807_ = v_snd_3804_;
v_err_3808_ = v___x_3830_;
goto v___jp_3805_;
}
v___jp_3805_:
{
uint8_t v_decide_3809_; 
v_decide_3809_ = lean_nat_dec_eq(v_snd_3804_, v_snd_3807_);
lean_dec(v_snd_3807_);
lean_dec(v_snd_3804_);
if (v_decide_3809_ == 0)
{
lean_object* v___x_3810_; 
lean_dec_ref(v_acc_3801_);
lean_inc(v_err_3808_);
v___x_3810_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3810_, 0, v_pos_3806_);
lean_ctor_set(v___x_3810_, 1, v_err_3808_);
return v___x_3810_;
}
else
{
lean_object* v___x_3811_; 
v___x_3811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3811_, 0, v_pos_3806_);
lean_ctor_set(v___x_3811_, 1, v_acc_3801_);
return v___x_3811_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__4(lean_object* v_acc_3834_, lean_object* v_a_3835_){
_start:
{
lean_object* v_fst_3836_; lean_object* v_snd_3837_; lean_object* v_pos_3839_; lean_object* v_snd_3840_; lean_object* v_err_3841_; lean_object* v___x_3845_; uint8_t v_decide_3846_; 
v_fst_3836_ = lean_ctor_get(v_a_3835_, 0);
v_snd_3837_ = lean_ctor_get(v_a_3835_, 1);
lean_inc(v_snd_3837_);
v___x_3845_ = lean_string_utf8_byte_size(v_fst_3836_);
v_decide_3846_ = lean_nat_dec_eq(v_snd_3837_, v___x_3845_);
if (v_decide_3846_ == 0)
{
uint32_t v___x_3847_; uint32_t v_c_3848_; uint8_t v___x_3849_; 
v___x_3847_ = 118;
v_c_3848_ = lean_string_utf8_get_fast(v_fst_3836_, v_snd_3837_);
v___x_3849_ = lean_uint32_dec_eq(v_c_3848_, v___x_3847_);
if (v___x_3849_ == 0)
{
lean_object* v___x_3850_; 
v___x_3850_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__4___closed__1));
lean_inc(v_snd_3837_);
v_pos_3839_ = v_a_3835_;
v_snd_3840_ = v_snd_3837_;
v_err_3841_ = v___x_3850_;
goto v___jp_3838_;
}
else
{
lean_object* v___x_3852_; uint8_t v_isShared_3853_; uint8_t v_isSharedCheck_3860_; 
lean_inc(v_fst_3836_);
v_isSharedCheck_3860_ = !lean_is_exclusive(v_a_3835_);
if (v_isSharedCheck_3860_ == 0)
{
lean_object* v_unused_3861_; lean_object* v_unused_3862_; 
v_unused_3861_ = lean_ctor_get(v_a_3835_, 1);
lean_dec(v_unused_3861_);
v_unused_3862_ = lean_ctor_get(v_a_3835_, 0);
lean_dec(v_unused_3862_);
v___x_3852_ = v_a_3835_;
v_isShared_3853_ = v_isSharedCheck_3860_;
goto v_resetjp_3851_;
}
else
{
lean_dec(v_a_3835_);
v___x_3852_ = lean_box(0);
v_isShared_3853_ = v_isSharedCheck_3860_;
goto v_resetjp_3851_;
}
v_resetjp_3851_:
{
lean_object* v___x_3854_; lean_object* v_it_x27_3856_; 
v___x_3854_ = lean_string_utf8_next_fast(v_fst_3836_, v_snd_3837_);
lean_dec(v_snd_3837_);
if (v_isShared_3853_ == 0)
{
lean_ctor_set(v___x_3852_, 1, v___x_3854_);
v_it_x27_3856_ = v___x_3852_;
goto v_reusejp_3855_;
}
else
{
lean_object* v_reuseFailAlloc_3859_; 
v_reuseFailAlloc_3859_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3859_, 0, v_fst_3836_);
lean_ctor_set(v_reuseFailAlloc_3859_, 1, v___x_3854_);
v_it_x27_3856_ = v_reuseFailAlloc_3859_;
goto v_reusejp_3855_;
}
v_reusejp_3855_:
{
lean_object* v___x_3857_; 
v___x_3857_ = lean_string_push(v_acc_3834_, v___x_3847_);
v_acc_3834_ = v___x_3857_;
v_a_3835_ = v_it_x27_3856_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3863_; 
v___x_3863_ = lean_box(0);
lean_inc(v_snd_3837_);
v_pos_3839_ = v_a_3835_;
v_snd_3840_ = v_snd_3837_;
v_err_3841_ = v___x_3863_;
goto v___jp_3838_;
}
v___jp_3838_:
{
uint8_t v_decide_3842_; 
v_decide_3842_ = lean_nat_dec_eq(v_snd_3837_, v_snd_3840_);
lean_dec(v_snd_3840_);
lean_dec(v_snd_3837_);
if (v_decide_3842_ == 0)
{
lean_object* v___x_3843_; 
lean_dec_ref(v_acc_3834_);
lean_inc(v_err_3841_);
v___x_3843_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3843_, 0, v_pos_3839_);
lean_ctor_set(v___x_3843_, 1, v_err_3841_);
return v___x_3843_;
}
else
{
lean_object* v___x_3844_; 
v___x_3844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3844_, 0, v_pos_3839_);
lean_ctor_set(v___x_3844_, 1, v_acc_3834_);
return v___x_3844_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__24(lean_object* v_acc_3867_, lean_object* v_a_3868_){
_start:
{
lean_object* v_fst_3869_; lean_object* v_snd_3870_; lean_object* v_pos_3872_; lean_object* v_snd_3873_; lean_object* v_err_3874_; lean_object* v___x_3878_; uint8_t v_decide_3879_; 
v_fst_3869_ = lean_ctor_get(v_a_3868_, 0);
v_snd_3870_ = lean_ctor_get(v_a_3868_, 1);
lean_inc(v_snd_3870_);
v___x_3878_ = lean_string_utf8_byte_size(v_fst_3869_);
v_decide_3879_ = lean_nat_dec_eq(v_snd_3870_, v___x_3878_);
if (v_decide_3879_ == 0)
{
uint32_t v___x_3880_; uint32_t v_c_3881_; uint8_t v___x_3882_; 
v___x_3880_ = 87;
v_c_3881_ = lean_string_utf8_get_fast(v_fst_3869_, v_snd_3870_);
v___x_3882_ = lean_uint32_dec_eq(v_c_3881_, v___x_3880_);
if (v___x_3882_ == 0)
{
lean_object* v___x_3883_; 
v___x_3883_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__24___closed__1));
lean_inc(v_snd_3870_);
v_pos_3872_ = v_a_3868_;
v_snd_3873_ = v_snd_3870_;
v_err_3874_ = v___x_3883_;
goto v___jp_3871_;
}
else
{
lean_object* v___x_3885_; uint8_t v_isShared_3886_; uint8_t v_isSharedCheck_3893_; 
lean_inc(v_fst_3869_);
v_isSharedCheck_3893_ = !lean_is_exclusive(v_a_3868_);
if (v_isSharedCheck_3893_ == 0)
{
lean_object* v_unused_3894_; lean_object* v_unused_3895_; 
v_unused_3894_ = lean_ctor_get(v_a_3868_, 1);
lean_dec(v_unused_3894_);
v_unused_3895_ = lean_ctor_get(v_a_3868_, 0);
lean_dec(v_unused_3895_);
v___x_3885_ = v_a_3868_;
v_isShared_3886_ = v_isSharedCheck_3893_;
goto v_resetjp_3884_;
}
else
{
lean_dec(v_a_3868_);
v___x_3885_ = lean_box(0);
v_isShared_3886_ = v_isSharedCheck_3893_;
goto v_resetjp_3884_;
}
v_resetjp_3884_:
{
lean_object* v___x_3887_; lean_object* v_it_x27_3889_; 
v___x_3887_ = lean_string_utf8_next_fast(v_fst_3869_, v_snd_3870_);
lean_dec(v_snd_3870_);
if (v_isShared_3886_ == 0)
{
lean_ctor_set(v___x_3885_, 1, v___x_3887_);
v_it_x27_3889_ = v___x_3885_;
goto v_reusejp_3888_;
}
else
{
lean_object* v_reuseFailAlloc_3892_; 
v_reuseFailAlloc_3892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3892_, 0, v_fst_3869_);
lean_ctor_set(v_reuseFailAlloc_3892_, 1, v___x_3887_);
v_it_x27_3889_ = v_reuseFailAlloc_3892_;
goto v_reusejp_3888_;
}
v_reusejp_3888_:
{
lean_object* v___x_3890_; 
v___x_3890_ = lean_string_push(v_acc_3867_, v___x_3880_);
v_acc_3867_ = v___x_3890_;
v_a_3868_ = v_it_x27_3889_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3896_; 
v___x_3896_ = lean_box(0);
lean_inc(v_snd_3870_);
v_pos_3872_ = v_a_3868_;
v_snd_3873_ = v_snd_3870_;
v_err_3874_ = v___x_3896_;
goto v___jp_3871_;
}
v___jp_3871_:
{
uint8_t v_decide_3875_; 
v_decide_3875_ = lean_nat_dec_eq(v_snd_3870_, v_snd_3873_);
lean_dec(v_snd_3873_);
lean_dec(v_snd_3870_);
if (v_decide_3875_ == 0)
{
lean_object* v___x_3876_; 
lean_dec_ref(v_acc_3867_);
lean_inc(v_err_3874_);
v___x_3876_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3876_, 0, v_pos_3872_);
lean_ctor_set(v___x_3876_, 1, v_err_3874_);
return v___x_3876_;
}
else
{
lean_object* v___x_3877_; 
v___x_3877_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3877_, 0, v_pos_3872_);
lean_ctor_set(v___x_3877_, 1, v_acc_3867_);
return v___x_3877_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__14(lean_object* v_acc_3900_, lean_object* v_a_3901_){
_start:
{
lean_object* v_fst_3902_; lean_object* v_snd_3903_; lean_object* v_pos_3905_; lean_object* v_snd_3906_; lean_object* v_err_3907_; lean_object* v___x_3911_; uint8_t v_decide_3912_; 
v_fst_3902_ = lean_ctor_get(v_a_3901_, 0);
v_snd_3903_ = lean_ctor_get(v_a_3901_, 1);
lean_inc(v_snd_3903_);
v___x_3911_ = lean_string_utf8_byte_size(v_fst_3902_);
v_decide_3912_ = lean_nat_dec_eq(v_snd_3903_, v___x_3911_);
if (v_decide_3912_ == 0)
{
uint32_t v___x_3913_; uint32_t v_c_3914_; uint8_t v___x_3915_; 
v___x_3913_ = 107;
v_c_3914_ = lean_string_utf8_get_fast(v_fst_3902_, v_snd_3903_);
v___x_3915_ = lean_uint32_dec_eq(v_c_3914_, v___x_3913_);
if (v___x_3915_ == 0)
{
lean_object* v___x_3916_; 
v___x_3916_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__14___closed__1));
lean_inc(v_snd_3903_);
v_pos_3905_ = v_a_3901_;
v_snd_3906_ = v_snd_3903_;
v_err_3907_ = v___x_3916_;
goto v___jp_3904_;
}
else
{
lean_object* v___x_3918_; uint8_t v_isShared_3919_; uint8_t v_isSharedCheck_3926_; 
lean_inc(v_fst_3902_);
v_isSharedCheck_3926_ = !lean_is_exclusive(v_a_3901_);
if (v_isSharedCheck_3926_ == 0)
{
lean_object* v_unused_3927_; lean_object* v_unused_3928_; 
v_unused_3927_ = lean_ctor_get(v_a_3901_, 1);
lean_dec(v_unused_3927_);
v_unused_3928_ = lean_ctor_get(v_a_3901_, 0);
lean_dec(v_unused_3928_);
v___x_3918_ = v_a_3901_;
v_isShared_3919_ = v_isSharedCheck_3926_;
goto v_resetjp_3917_;
}
else
{
lean_dec(v_a_3901_);
v___x_3918_ = lean_box(0);
v_isShared_3919_ = v_isSharedCheck_3926_;
goto v_resetjp_3917_;
}
v_resetjp_3917_:
{
lean_object* v___x_3920_; lean_object* v_it_x27_3922_; 
v___x_3920_ = lean_string_utf8_next_fast(v_fst_3902_, v_snd_3903_);
lean_dec(v_snd_3903_);
if (v_isShared_3919_ == 0)
{
lean_ctor_set(v___x_3918_, 1, v___x_3920_);
v_it_x27_3922_ = v___x_3918_;
goto v_reusejp_3921_;
}
else
{
lean_object* v_reuseFailAlloc_3925_; 
v_reuseFailAlloc_3925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3925_, 0, v_fst_3902_);
lean_ctor_set(v_reuseFailAlloc_3925_, 1, v___x_3920_);
v_it_x27_3922_ = v_reuseFailAlloc_3925_;
goto v_reusejp_3921_;
}
v_reusejp_3921_:
{
lean_object* v___x_3923_; 
v___x_3923_ = lean_string_push(v_acc_3900_, v___x_3913_);
v_acc_3900_ = v___x_3923_;
v_a_3901_ = v_it_x27_3922_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3929_; 
v___x_3929_ = lean_box(0);
lean_inc(v_snd_3903_);
v_pos_3905_ = v_a_3901_;
v_snd_3906_ = v_snd_3903_;
v_err_3907_ = v___x_3929_;
goto v___jp_3904_;
}
v___jp_3904_:
{
uint8_t v_decide_3908_; 
v_decide_3908_ = lean_nat_dec_eq(v_snd_3903_, v_snd_3906_);
lean_dec(v_snd_3906_);
lean_dec(v_snd_3903_);
if (v_decide_3908_ == 0)
{
lean_object* v___x_3909_; 
lean_dec_ref(v_acc_3900_);
lean_inc(v_err_3907_);
v___x_3909_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3909_, 0, v_pos_3905_);
lean_ctor_set(v___x_3909_, 1, v_err_3907_);
return v___x_3909_;
}
else
{
lean_object* v___x_3910_; 
v___x_3910_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3910_, 0, v_pos_3905_);
lean_ctor_set(v___x_3910_, 1, v_acc_3900_);
return v___x_3910_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__34(lean_object* v_acc_3933_, lean_object* v_a_3934_){
_start:
{
lean_object* v_fst_3935_; lean_object* v_snd_3936_; lean_object* v_pos_3938_; lean_object* v_snd_3939_; lean_object* v_err_3940_; lean_object* v___x_3944_; uint8_t v_decide_3945_; 
v_fst_3935_ = lean_ctor_get(v_a_3934_, 0);
v_snd_3936_ = lean_ctor_get(v_a_3934_, 1);
lean_inc(v_snd_3936_);
v___x_3944_ = lean_string_utf8_byte_size(v_fst_3935_);
v_decide_3945_ = lean_nat_dec_eq(v_snd_3936_, v___x_3944_);
if (v_decide_3945_ == 0)
{
uint32_t v___x_3946_; uint32_t v_c_3947_; uint8_t v___x_3948_; 
v___x_3946_ = 121;
v_c_3947_ = lean_string_utf8_get_fast(v_fst_3935_, v_snd_3936_);
v___x_3948_ = lean_uint32_dec_eq(v_c_3947_, v___x_3946_);
if (v___x_3948_ == 0)
{
lean_object* v___x_3949_; 
v___x_3949_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__34___closed__1));
lean_inc(v_snd_3936_);
v_pos_3938_ = v_a_3934_;
v_snd_3939_ = v_snd_3936_;
v_err_3940_ = v___x_3949_;
goto v___jp_3937_;
}
else
{
lean_object* v___x_3951_; uint8_t v_isShared_3952_; uint8_t v_isSharedCheck_3959_; 
lean_inc(v_fst_3935_);
v_isSharedCheck_3959_ = !lean_is_exclusive(v_a_3934_);
if (v_isSharedCheck_3959_ == 0)
{
lean_object* v_unused_3960_; lean_object* v_unused_3961_; 
v_unused_3960_ = lean_ctor_get(v_a_3934_, 1);
lean_dec(v_unused_3960_);
v_unused_3961_ = lean_ctor_get(v_a_3934_, 0);
lean_dec(v_unused_3961_);
v___x_3951_ = v_a_3934_;
v_isShared_3952_ = v_isSharedCheck_3959_;
goto v_resetjp_3950_;
}
else
{
lean_dec(v_a_3934_);
v___x_3951_ = lean_box(0);
v_isShared_3952_ = v_isSharedCheck_3959_;
goto v_resetjp_3950_;
}
v_resetjp_3950_:
{
lean_object* v___x_3953_; lean_object* v_it_x27_3955_; 
v___x_3953_ = lean_string_utf8_next_fast(v_fst_3935_, v_snd_3936_);
lean_dec(v_snd_3936_);
if (v_isShared_3952_ == 0)
{
lean_ctor_set(v___x_3951_, 1, v___x_3953_);
v_it_x27_3955_ = v___x_3951_;
goto v_reusejp_3954_;
}
else
{
lean_object* v_reuseFailAlloc_3958_; 
v_reuseFailAlloc_3958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3958_, 0, v_fst_3935_);
lean_ctor_set(v_reuseFailAlloc_3958_, 1, v___x_3953_);
v_it_x27_3955_ = v_reuseFailAlloc_3958_;
goto v_reusejp_3954_;
}
v_reusejp_3954_:
{
lean_object* v___x_3956_; 
v___x_3956_ = lean_string_push(v_acc_3933_, v___x_3946_);
v_acc_3933_ = v___x_3956_;
v_a_3934_ = v_it_x27_3955_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3962_; 
v___x_3962_ = lean_box(0);
lean_inc(v_snd_3936_);
v_pos_3938_ = v_a_3934_;
v_snd_3939_ = v_snd_3936_;
v_err_3940_ = v___x_3962_;
goto v___jp_3937_;
}
v___jp_3937_:
{
uint8_t v_decide_3941_; 
v_decide_3941_ = lean_nat_dec_eq(v_snd_3936_, v_snd_3939_);
lean_dec(v_snd_3939_);
lean_dec(v_snd_3936_);
if (v_decide_3941_ == 0)
{
lean_object* v___x_3942_; 
lean_dec_ref(v_acc_3933_);
lean_inc(v_err_3940_);
v___x_3942_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3942_, 0, v_pos_3938_);
lean_ctor_set(v___x_3942_, 1, v_err_3940_);
return v___x_3942_;
}
else
{
lean_object* v___x_3943_; 
v___x_3943_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3943_, 0, v_pos_3938_);
lean_ctor_set(v___x_3943_, 1, v_acc_3933_);
return v___x_3943_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__18(lean_object* v_acc_3966_, lean_object* v_a_3967_){
_start:
{
lean_object* v_fst_3968_; lean_object* v_snd_3969_; lean_object* v_pos_3971_; lean_object* v_snd_3972_; lean_object* v_err_3973_; lean_object* v___x_3977_; uint8_t v_decide_3978_; 
v_fst_3968_ = lean_ctor_get(v_a_3967_, 0);
v_snd_3969_ = lean_ctor_get(v_a_3967_, 1);
lean_inc(v_snd_3969_);
v___x_3977_ = lean_string_utf8_byte_size(v_fst_3968_);
v_decide_3978_ = lean_nat_dec_eq(v_snd_3969_, v___x_3977_);
if (v_decide_3978_ == 0)
{
uint32_t v___x_3979_; uint32_t v_c_3980_; uint8_t v___x_3981_; 
v___x_3979_ = 98;
v_c_3980_ = lean_string_utf8_get_fast(v_fst_3968_, v_snd_3969_);
v___x_3981_ = lean_uint32_dec_eq(v_c_3980_, v___x_3979_);
if (v___x_3981_ == 0)
{
lean_object* v___x_3982_; 
v___x_3982_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__18___closed__1));
lean_inc(v_snd_3969_);
v_pos_3971_ = v_a_3967_;
v_snd_3972_ = v_snd_3969_;
v_err_3973_ = v___x_3982_;
goto v___jp_3970_;
}
else
{
lean_object* v___x_3984_; uint8_t v_isShared_3985_; uint8_t v_isSharedCheck_3992_; 
lean_inc(v_fst_3968_);
v_isSharedCheck_3992_ = !lean_is_exclusive(v_a_3967_);
if (v_isSharedCheck_3992_ == 0)
{
lean_object* v_unused_3993_; lean_object* v_unused_3994_; 
v_unused_3993_ = lean_ctor_get(v_a_3967_, 1);
lean_dec(v_unused_3993_);
v_unused_3994_ = lean_ctor_get(v_a_3967_, 0);
lean_dec(v_unused_3994_);
v___x_3984_ = v_a_3967_;
v_isShared_3985_ = v_isSharedCheck_3992_;
goto v_resetjp_3983_;
}
else
{
lean_dec(v_a_3967_);
v___x_3984_ = lean_box(0);
v_isShared_3985_ = v_isSharedCheck_3992_;
goto v_resetjp_3983_;
}
v_resetjp_3983_:
{
lean_object* v___x_3986_; lean_object* v_it_x27_3988_; 
v___x_3986_ = lean_string_utf8_next_fast(v_fst_3968_, v_snd_3969_);
lean_dec(v_snd_3969_);
if (v_isShared_3985_ == 0)
{
lean_ctor_set(v___x_3984_, 1, v___x_3986_);
v_it_x27_3988_ = v___x_3984_;
goto v_reusejp_3987_;
}
else
{
lean_object* v_reuseFailAlloc_3991_; 
v_reuseFailAlloc_3991_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3991_, 0, v_fst_3968_);
lean_ctor_set(v_reuseFailAlloc_3991_, 1, v___x_3986_);
v_it_x27_3988_ = v_reuseFailAlloc_3991_;
goto v_reusejp_3987_;
}
v_reusejp_3987_:
{
lean_object* v___x_3989_; 
v___x_3989_ = lean_string_push(v_acc_3966_, v___x_3979_);
v_acc_3966_ = v___x_3989_;
v_a_3967_ = v_it_x27_3988_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3995_; 
v___x_3995_ = lean_box(0);
lean_inc(v_snd_3969_);
v_pos_3971_ = v_a_3967_;
v_snd_3972_ = v_snd_3969_;
v_err_3973_ = v___x_3995_;
goto v___jp_3970_;
}
v___jp_3970_:
{
uint8_t v_decide_3974_; 
v_decide_3974_ = lean_nat_dec_eq(v_snd_3969_, v_snd_3972_);
lean_dec(v_snd_3972_);
lean_dec(v_snd_3969_);
if (v_decide_3974_ == 0)
{
lean_object* v___x_3975_; 
lean_dec_ref(v_acc_3966_);
lean_inc(v_err_3973_);
v___x_3975_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3975_, 0, v_pos_3971_);
lean_ctor_set(v___x_3975_, 1, v_err_3973_);
return v___x_3975_;
}
else
{
lean_object* v___x_3976_; 
v___x_3976_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3976_, 0, v_pos_3971_);
lean_ctor_set(v___x_3976_, 1, v_acc_3966_);
return v___x_3976_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__12(lean_object* v_acc_3999_, lean_object* v_a_4000_){
_start:
{
lean_object* v_fst_4001_; lean_object* v_snd_4002_; lean_object* v_pos_4004_; lean_object* v_snd_4005_; lean_object* v_err_4006_; lean_object* v___x_4010_; uint8_t v_decide_4011_; 
v_fst_4001_ = lean_ctor_get(v_a_4000_, 0);
v_snd_4002_ = lean_ctor_get(v_a_4000_, 1);
lean_inc(v_snd_4002_);
v___x_4010_ = lean_string_utf8_byte_size(v_fst_4001_);
v_decide_4011_ = lean_nat_dec_eq(v_snd_4002_, v___x_4010_);
if (v_decide_4011_ == 0)
{
uint32_t v___x_4012_; uint32_t v_c_4013_; uint8_t v___x_4014_; 
v___x_4012_ = 109;
v_c_4013_ = lean_string_utf8_get_fast(v_fst_4001_, v_snd_4002_);
v___x_4014_ = lean_uint32_dec_eq(v_c_4013_, v___x_4012_);
if (v___x_4014_ == 0)
{
lean_object* v___x_4015_; 
v___x_4015_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__12___closed__1));
lean_inc(v_snd_4002_);
v_pos_4004_ = v_a_4000_;
v_snd_4005_ = v_snd_4002_;
v_err_4006_ = v___x_4015_;
goto v___jp_4003_;
}
else
{
lean_object* v___x_4017_; uint8_t v_isShared_4018_; uint8_t v_isSharedCheck_4025_; 
lean_inc(v_fst_4001_);
v_isSharedCheck_4025_ = !lean_is_exclusive(v_a_4000_);
if (v_isSharedCheck_4025_ == 0)
{
lean_object* v_unused_4026_; lean_object* v_unused_4027_; 
v_unused_4026_ = lean_ctor_get(v_a_4000_, 1);
lean_dec(v_unused_4026_);
v_unused_4027_ = lean_ctor_get(v_a_4000_, 0);
lean_dec(v_unused_4027_);
v___x_4017_ = v_a_4000_;
v_isShared_4018_ = v_isSharedCheck_4025_;
goto v_resetjp_4016_;
}
else
{
lean_dec(v_a_4000_);
v___x_4017_ = lean_box(0);
v_isShared_4018_ = v_isSharedCheck_4025_;
goto v_resetjp_4016_;
}
v_resetjp_4016_:
{
lean_object* v___x_4019_; lean_object* v_it_x27_4021_; 
v___x_4019_ = lean_string_utf8_next_fast(v_fst_4001_, v_snd_4002_);
lean_dec(v_snd_4002_);
if (v_isShared_4018_ == 0)
{
lean_ctor_set(v___x_4017_, 1, v___x_4019_);
v_it_x27_4021_ = v___x_4017_;
goto v_reusejp_4020_;
}
else
{
lean_object* v_reuseFailAlloc_4024_; 
v_reuseFailAlloc_4024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4024_, 0, v_fst_4001_);
lean_ctor_set(v_reuseFailAlloc_4024_, 1, v___x_4019_);
v_it_x27_4021_ = v_reuseFailAlloc_4024_;
goto v_reusejp_4020_;
}
v_reusejp_4020_:
{
lean_object* v___x_4022_; 
v___x_4022_ = lean_string_push(v_acc_3999_, v___x_4012_);
v_acc_3999_ = v___x_4022_;
v_a_4000_ = v_it_x27_4021_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_4028_; 
v___x_4028_ = lean_box(0);
lean_inc(v_snd_4002_);
v_pos_4004_ = v_a_4000_;
v_snd_4005_ = v_snd_4002_;
v_err_4006_ = v___x_4028_;
goto v___jp_4003_;
}
v___jp_4003_:
{
uint8_t v_decide_4007_; 
v_decide_4007_ = lean_nat_dec_eq(v_snd_4002_, v_snd_4005_);
lean_dec(v_snd_4005_);
lean_dec(v_snd_4002_);
if (v_decide_4007_ == 0)
{
lean_object* v___x_4008_; 
lean_dec_ref(v_acc_3999_);
lean_inc(v_err_4006_);
v___x_4008_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4008_, 0, v_pos_4004_);
lean_ctor_set(v___x_4008_, 1, v_err_4006_);
return v___x_4008_;
}
else
{
lean_object* v___x_4009_; 
v___x_4009_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4009_, 0, v_pos_4004_);
lean_ctor_set(v___x_4009_, 1, v_acc_3999_);
return v___x_4009_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__32(lean_object* v_acc_4032_, lean_object* v_a_4033_){
_start:
{
lean_object* v_fst_4034_; lean_object* v_snd_4035_; lean_object* v_pos_4037_; lean_object* v_snd_4038_; lean_object* v_err_4039_; lean_object* v___x_4043_; uint8_t v_decide_4044_; 
v_fst_4034_ = lean_ctor_get(v_a_4033_, 0);
v_snd_4035_ = lean_ctor_get(v_a_4033_, 1);
lean_inc(v_snd_4035_);
v___x_4043_ = lean_string_utf8_byte_size(v_fst_4034_);
v_decide_4044_ = lean_nat_dec_eq(v_snd_4035_, v___x_4043_);
if (v_decide_4044_ == 0)
{
uint32_t v___x_4045_; uint32_t v_c_4046_; uint8_t v___x_4047_; 
v___x_4045_ = 117;
v_c_4046_ = lean_string_utf8_get_fast(v_fst_4034_, v_snd_4035_);
v___x_4047_ = lean_uint32_dec_eq(v_c_4046_, v___x_4045_);
if (v___x_4047_ == 0)
{
lean_object* v___x_4048_; 
v___x_4048_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__32___closed__1));
lean_inc(v_snd_4035_);
v_pos_4037_ = v_a_4033_;
v_snd_4038_ = v_snd_4035_;
v_err_4039_ = v___x_4048_;
goto v___jp_4036_;
}
else
{
lean_object* v___x_4050_; uint8_t v_isShared_4051_; uint8_t v_isSharedCheck_4058_; 
lean_inc(v_fst_4034_);
v_isSharedCheck_4058_ = !lean_is_exclusive(v_a_4033_);
if (v_isSharedCheck_4058_ == 0)
{
lean_object* v_unused_4059_; lean_object* v_unused_4060_; 
v_unused_4059_ = lean_ctor_get(v_a_4033_, 1);
lean_dec(v_unused_4059_);
v_unused_4060_ = lean_ctor_get(v_a_4033_, 0);
lean_dec(v_unused_4060_);
v___x_4050_ = v_a_4033_;
v_isShared_4051_ = v_isSharedCheck_4058_;
goto v_resetjp_4049_;
}
else
{
lean_dec(v_a_4033_);
v___x_4050_ = lean_box(0);
v_isShared_4051_ = v_isSharedCheck_4058_;
goto v_resetjp_4049_;
}
v_resetjp_4049_:
{
lean_object* v___x_4052_; lean_object* v_it_x27_4054_; 
v___x_4052_ = lean_string_utf8_next_fast(v_fst_4034_, v_snd_4035_);
lean_dec(v_snd_4035_);
if (v_isShared_4051_ == 0)
{
lean_ctor_set(v___x_4050_, 1, v___x_4052_);
v_it_x27_4054_ = v___x_4050_;
goto v_reusejp_4053_;
}
else
{
lean_object* v_reuseFailAlloc_4057_; 
v_reuseFailAlloc_4057_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4057_, 0, v_fst_4034_);
lean_ctor_set(v_reuseFailAlloc_4057_, 1, v___x_4052_);
v_it_x27_4054_ = v_reuseFailAlloc_4057_;
goto v_reusejp_4053_;
}
v_reusejp_4053_:
{
lean_object* v___x_4055_; 
v___x_4055_ = lean_string_push(v_acc_4032_, v___x_4045_);
v_acc_4032_ = v___x_4055_;
v_a_4033_ = v_it_x27_4054_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_4061_; 
v___x_4061_ = lean_box(0);
lean_inc(v_snd_4035_);
v_pos_4037_ = v_a_4033_;
v_snd_4038_ = v_snd_4035_;
v_err_4039_ = v___x_4061_;
goto v___jp_4036_;
}
v___jp_4036_:
{
uint8_t v_decide_4040_; 
v_decide_4040_ = lean_nat_dec_eq(v_snd_4035_, v_snd_4038_);
lean_dec(v_snd_4038_);
lean_dec(v_snd_4035_);
if (v_decide_4040_ == 0)
{
lean_object* v___x_4041_; 
lean_dec_ref(v_acc_4032_);
lean_inc(v_err_4039_);
v___x_4041_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4041_, 0, v_pos_4037_);
lean_ctor_set(v___x_4041_, 1, v_err_4039_);
return v___x_4041_;
}
else
{
lean_object* v___x_4042_; 
v___x_4042_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4042_, 0, v_pos_4037_);
lean_ctor_set(v___x_4042_, 1, v_acc_4032_);
return v___x_4042_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__0(lean_object* v_acc_4065_, lean_object* v_a_4066_){
_start:
{
lean_object* v_fst_4067_; lean_object* v_snd_4068_; lean_object* v_pos_4070_; lean_object* v_snd_4071_; lean_object* v_err_4072_; lean_object* v___x_4076_; uint8_t v_decide_4077_; 
v_fst_4067_ = lean_ctor_get(v_a_4066_, 0);
v_snd_4068_ = lean_ctor_get(v_a_4066_, 1);
lean_inc(v_snd_4068_);
v___x_4076_ = lean_string_utf8_byte_size(v_fst_4067_);
v_decide_4077_ = lean_nat_dec_eq(v_snd_4068_, v___x_4076_);
if (v_decide_4077_ == 0)
{
uint32_t v___x_4078_; uint32_t v_c_4079_; uint8_t v___x_4080_; 
v___x_4078_ = 90;
v_c_4079_ = lean_string_utf8_get_fast(v_fst_4067_, v_snd_4068_);
v___x_4080_ = lean_uint32_dec_eq(v_c_4079_, v___x_4078_);
if (v___x_4080_ == 0)
{
lean_object* v___x_4081_; 
v___x_4081_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__0___closed__1));
lean_inc(v_snd_4068_);
v_pos_4070_ = v_a_4066_;
v_snd_4071_ = v_snd_4068_;
v_err_4072_ = v___x_4081_;
goto v___jp_4069_;
}
else
{
lean_object* v___x_4083_; uint8_t v_isShared_4084_; uint8_t v_isSharedCheck_4091_; 
lean_inc(v_fst_4067_);
v_isSharedCheck_4091_ = !lean_is_exclusive(v_a_4066_);
if (v_isSharedCheck_4091_ == 0)
{
lean_object* v_unused_4092_; lean_object* v_unused_4093_; 
v_unused_4092_ = lean_ctor_get(v_a_4066_, 1);
lean_dec(v_unused_4092_);
v_unused_4093_ = lean_ctor_get(v_a_4066_, 0);
lean_dec(v_unused_4093_);
v___x_4083_ = v_a_4066_;
v_isShared_4084_ = v_isSharedCheck_4091_;
goto v_resetjp_4082_;
}
else
{
lean_dec(v_a_4066_);
v___x_4083_ = lean_box(0);
v_isShared_4084_ = v_isSharedCheck_4091_;
goto v_resetjp_4082_;
}
v_resetjp_4082_:
{
lean_object* v___x_4085_; lean_object* v_it_x27_4087_; 
v___x_4085_ = lean_string_utf8_next_fast(v_fst_4067_, v_snd_4068_);
lean_dec(v_snd_4068_);
if (v_isShared_4084_ == 0)
{
lean_ctor_set(v___x_4083_, 1, v___x_4085_);
v_it_x27_4087_ = v___x_4083_;
goto v_reusejp_4086_;
}
else
{
lean_object* v_reuseFailAlloc_4090_; 
v_reuseFailAlloc_4090_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4090_, 0, v_fst_4067_);
lean_ctor_set(v_reuseFailAlloc_4090_, 1, v___x_4085_);
v_it_x27_4087_ = v_reuseFailAlloc_4090_;
goto v_reusejp_4086_;
}
v_reusejp_4086_:
{
lean_object* v___x_4088_; 
v___x_4088_ = lean_string_push(v_acc_4065_, v___x_4078_);
v_acc_4065_ = v___x_4088_;
v_a_4066_ = v_it_x27_4087_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_4094_; 
v___x_4094_ = lean_box(0);
lean_inc(v_snd_4068_);
v_pos_4070_ = v_a_4066_;
v_snd_4071_ = v_snd_4068_;
v_err_4072_ = v___x_4094_;
goto v___jp_4069_;
}
v___jp_4069_:
{
uint8_t v_decide_4073_; 
v_decide_4073_ = lean_nat_dec_eq(v_snd_4068_, v_snd_4071_);
lean_dec(v_snd_4071_);
lean_dec(v_snd_4068_);
if (v_decide_4073_ == 0)
{
lean_object* v___x_4074_; 
lean_dec_ref(v_acc_4065_);
lean_inc(v_err_4072_);
v___x_4074_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4074_, 0, v_pos_4070_);
lean_ctor_set(v___x_4074_, 1, v_err_4072_);
return v___x_4074_;
}
else
{
lean_object* v___x_4075_; 
v___x_4075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4075_, 0, v_pos_4070_);
lean_ctor_set(v___x_4075_, 1, v_acc_4065_);
return v___x_4075_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__7(lean_object* v_acc_4098_, lean_object* v_a_4099_){
_start:
{
lean_object* v_fst_4100_; lean_object* v_snd_4101_; lean_object* v_pos_4103_; lean_object* v_snd_4104_; lean_object* v_err_4105_; lean_object* v___x_4109_; uint8_t v_decide_4110_; 
v_fst_4100_ = lean_ctor_get(v_a_4099_, 0);
v_snd_4101_ = lean_ctor_get(v_a_4099_, 1);
lean_inc(v_snd_4101_);
v___x_4109_ = lean_string_utf8_byte_size(v_fst_4100_);
v_decide_4110_ = lean_nat_dec_eq(v_snd_4101_, v___x_4109_);
if (v_decide_4110_ == 0)
{
uint32_t v___x_4111_; uint32_t v_c_4112_; uint8_t v___x_4113_; 
v___x_4111_ = 78;
v_c_4112_ = lean_string_utf8_get_fast(v_fst_4100_, v_snd_4101_);
v___x_4113_ = lean_uint32_dec_eq(v_c_4112_, v___x_4111_);
if (v___x_4113_ == 0)
{
lean_object* v___x_4114_; 
v___x_4114_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__7___closed__1));
lean_inc(v_snd_4101_);
v_pos_4103_ = v_a_4099_;
v_snd_4104_ = v_snd_4101_;
v_err_4105_ = v___x_4114_;
goto v___jp_4102_;
}
else
{
lean_object* v___x_4116_; uint8_t v_isShared_4117_; uint8_t v_isSharedCheck_4124_; 
lean_inc(v_fst_4100_);
v_isSharedCheck_4124_ = !lean_is_exclusive(v_a_4099_);
if (v_isSharedCheck_4124_ == 0)
{
lean_object* v_unused_4125_; lean_object* v_unused_4126_; 
v_unused_4125_ = lean_ctor_get(v_a_4099_, 1);
lean_dec(v_unused_4125_);
v_unused_4126_ = lean_ctor_get(v_a_4099_, 0);
lean_dec(v_unused_4126_);
v___x_4116_ = v_a_4099_;
v_isShared_4117_ = v_isSharedCheck_4124_;
goto v_resetjp_4115_;
}
else
{
lean_dec(v_a_4099_);
v___x_4116_ = lean_box(0);
v_isShared_4117_ = v_isSharedCheck_4124_;
goto v_resetjp_4115_;
}
v_resetjp_4115_:
{
lean_object* v___x_4118_; lean_object* v_it_x27_4120_; 
v___x_4118_ = lean_string_utf8_next_fast(v_fst_4100_, v_snd_4101_);
lean_dec(v_snd_4101_);
if (v_isShared_4117_ == 0)
{
lean_ctor_set(v___x_4116_, 1, v___x_4118_);
v_it_x27_4120_ = v___x_4116_;
goto v_reusejp_4119_;
}
else
{
lean_object* v_reuseFailAlloc_4123_; 
v_reuseFailAlloc_4123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4123_, 0, v_fst_4100_);
lean_ctor_set(v_reuseFailAlloc_4123_, 1, v___x_4118_);
v_it_x27_4120_ = v_reuseFailAlloc_4123_;
goto v_reusejp_4119_;
}
v_reusejp_4119_:
{
lean_object* v___x_4121_; 
v___x_4121_ = lean_string_push(v_acc_4098_, v___x_4111_);
v_acc_4098_ = v___x_4121_;
v_a_4099_ = v_it_x27_4120_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_4127_; 
v___x_4127_ = lean_box(0);
lean_inc(v_snd_4101_);
v_pos_4103_ = v_a_4099_;
v_snd_4104_ = v_snd_4101_;
v_err_4105_ = v___x_4127_;
goto v___jp_4102_;
}
v___jp_4102_:
{
uint8_t v_decide_4106_; 
v_decide_4106_ = lean_nat_dec_eq(v_snd_4101_, v_snd_4104_);
lean_dec(v_snd_4104_);
lean_dec(v_snd_4101_);
if (v_decide_4106_ == 0)
{
lean_object* v___x_4107_; 
lean_dec_ref(v_acc_4098_);
lean_inc(v_err_4105_);
v___x_4107_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4107_, 0, v_pos_4103_);
lean_ctor_set(v___x_4107_, 1, v_err_4105_);
return v___x_4107_;
}
else
{
lean_object* v___x_4108_; 
v___x_4108_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4108_, 0, v_pos_4103_);
lean_ctor_set(v___x_4108_, 1, v_acc_4098_);
return v___x_4108_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__20(lean_object* v_acc_4131_, lean_object* v_a_4132_){
_start:
{
lean_object* v_fst_4133_; lean_object* v_snd_4134_; lean_object* v_pos_4136_; lean_object* v_snd_4137_; lean_object* v_err_4138_; lean_object* v___x_4142_; uint8_t v_decide_4143_; 
v_fst_4133_ = lean_ctor_get(v_a_4132_, 0);
v_snd_4134_ = lean_ctor_get(v_a_4132_, 1);
lean_inc(v_snd_4134_);
v___x_4142_ = lean_string_utf8_byte_size(v_fst_4133_);
v_decide_4143_ = lean_nat_dec_eq(v_snd_4134_, v___x_4142_);
if (v_decide_4143_ == 0)
{
uint32_t v___x_4144_; uint32_t v_c_4145_; uint8_t v___x_4146_; 
v___x_4144_ = 70;
v_c_4145_ = lean_string_utf8_get_fast(v_fst_4133_, v_snd_4134_);
v___x_4146_ = lean_uint32_dec_eq(v_c_4145_, v___x_4144_);
if (v___x_4146_ == 0)
{
lean_object* v___x_4147_; 
v___x_4147_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__20___closed__1));
lean_inc(v_snd_4134_);
v_pos_4136_ = v_a_4132_;
v_snd_4137_ = v_snd_4134_;
v_err_4138_ = v___x_4147_;
goto v___jp_4135_;
}
else
{
lean_object* v___x_4149_; uint8_t v_isShared_4150_; uint8_t v_isSharedCheck_4157_; 
lean_inc(v_fst_4133_);
v_isSharedCheck_4157_ = !lean_is_exclusive(v_a_4132_);
if (v_isSharedCheck_4157_ == 0)
{
lean_object* v_unused_4158_; lean_object* v_unused_4159_; 
v_unused_4158_ = lean_ctor_get(v_a_4132_, 1);
lean_dec(v_unused_4158_);
v_unused_4159_ = lean_ctor_get(v_a_4132_, 0);
lean_dec(v_unused_4159_);
v___x_4149_ = v_a_4132_;
v_isShared_4150_ = v_isSharedCheck_4157_;
goto v_resetjp_4148_;
}
else
{
lean_dec(v_a_4132_);
v___x_4149_ = lean_box(0);
v_isShared_4150_ = v_isSharedCheck_4157_;
goto v_resetjp_4148_;
}
v_resetjp_4148_:
{
lean_object* v___x_4151_; lean_object* v_it_x27_4153_; 
v___x_4151_ = lean_string_utf8_next_fast(v_fst_4133_, v_snd_4134_);
lean_dec(v_snd_4134_);
if (v_isShared_4150_ == 0)
{
lean_ctor_set(v___x_4149_, 1, v___x_4151_);
v_it_x27_4153_ = v___x_4149_;
goto v_reusejp_4152_;
}
else
{
lean_object* v_reuseFailAlloc_4156_; 
v_reuseFailAlloc_4156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4156_, 0, v_fst_4133_);
lean_ctor_set(v_reuseFailAlloc_4156_, 1, v___x_4151_);
v_it_x27_4153_ = v_reuseFailAlloc_4156_;
goto v_reusejp_4152_;
}
v_reusejp_4152_:
{
lean_object* v___x_4154_; 
v___x_4154_ = lean_string_push(v_acc_4131_, v___x_4144_);
v_acc_4131_ = v___x_4154_;
v_a_4132_ = v_it_x27_4153_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_4160_; 
v___x_4160_ = lean_box(0);
lean_inc(v_snd_4134_);
v_pos_4136_ = v_a_4132_;
v_snd_4137_ = v_snd_4134_;
v_err_4138_ = v___x_4160_;
goto v___jp_4135_;
}
v___jp_4135_:
{
uint8_t v_decide_4139_; 
v_decide_4139_ = lean_nat_dec_eq(v_snd_4134_, v_snd_4137_);
lean_dec(v_snd_4137_);
lean_dec(v_snd_4134_);
if (v_decide_4139_ == 0)
{
lean_object* v___x_4140_; 
lean_dec_ref(v_acc_4131_);
lean_inc(v_err_4138_);
v___x_4140_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4140_, 0, v_pos_4136_);
lean_ctor_set(v___x_4140_, 1, v_err_4138_);
return v___x_4140_;
}
else
{
lean_object* v___x_4141_; 
v___x_4141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4141_, 0, v_pos_4136_);
lean_ctor_set(v___x_4141_, 1, v_acc_4131_);
return v___x_4141_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__17(lean_object* v_acc_4164_, lean_object* v_a_4165_){
_start:
{
lean_object* v_fst_4166_; lean_object* v_snd_4167_; lean_object* v_pos_4169_; lean_object* v_snd_4170_; lean_object* v_err_4171_; lean_object* v___x_4175_; uint8_t v_decide_4176_; 
v_fst_4166_ = lean_ctor_get(v_a_4165_, 0);
v_snd_4167_ = lean_ctor_get(v_a_4165_, 1);
lean_inc(v_snd_4167_);
v___x_4175_ = lean_string_utf8_byte_size(v_fst_4166_);
v_decide_4176_ = lean_nat_dec_eq(v_snd_4167_, v___x_4175_);
if (v_decide_4176_ == 0)
{
uint32_t v___x_4177_; uint32_t v_c_4178_; uint8_t v___x_4179_; 
v___x_4177_ = 66;
v_c_4178_ = lean_string_utf8_get_fast(v_fst_4166_, v_snd_4167_);
v___x_4179_ = lean_uint32_dec_eq(v_c_4178_, v___x_4177_);
if (v___x_4179_ == 0)
{
lean_object* v___x_4180_; 
v___x_4180_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__17___closed__1));
lean_inc(v_snd_4167_);
v_pos_4169_ = v_a_4165_;
v_snd_4170_ = v_snd_4167_;
v_err_4171_ = v___x_4180_;
goto v___jp_4168_;
}
else
{
lean_object* v___x_4182_; uint8_t v_isShared_4183_; uint8_t v_isSharedCheck_4190_; 
lean_inc(v_fst_4166_);
v_isSharedCheck_4190_ = !lean_is_exclusive(v_a_4165_);
if (v_isSharedCheck_4190_ == 0)
{
lean_object* v_unused_4191_; lean_object* v_unused_4192_; 
v_unused_4191_ = lean_ctor_get(v_a_4165_, 1);
lean_dec(v_unused_4191_);
v_unused_4192_ = lean_ctor_get(v_a_4165_, 0);
lean_dec(v_unused_4192_);
v___x_4182_ = v_a_4165_;
v_isShared_4183_ = v_isSharedCheck_4190_;
goto v_resetjp_4181_;
}
else
{
lean_dec(v_a_4165_);
v___x_4182_ = lean_box(0);
v_isShared_4183_ = v_isSharedCheck_4190_;
goto v_resetjp_4181_;
}
v_resetjp_4181_:
{
lean_object* v___x_4184_; lean_object* v_it_x27_4186_; 
v___x_4184_ = lean_string_utf8_next_fast(v_fst_4166_, v_snd_4167_);
lean_dec(v_snd_4167_);
if (v_isShared_4183_ == 0)
{
lean_ctor_set(v___x_4182_, 1, v___x_4184_);
v_it_x27_4186_ = v___x_4182_;
goto v_reusejp_4185_;
}
else
{
lean_object* v_reuseFailAlloc_4189_; 
v_reuseFailAlloc_4189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4189_, 0, v_fst_4166_);
lean_ctor_set(v_reuseFailAlloc_4189_, 1, v___x_4184_);
v_it_x27_4186_ = v_reuseFailAlloc_4189_;
goto v_reusejp_4185_;
}
v_reusejp_4185_:
{
lean_object* v___x_4187_; 
v___x_4187_ = lean_string_push(v_acc_4164_, v___x_4177_);
v_acc_4164_ = v___x_4187_;
v_a_4165_ = v_it_x27_4186_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_4193_; 
v___x_4193_ = lean_box(0);
lean_inc(v_snd_4167_);
v_pos_4169_ = v_a_4165_;
v_snd_4170_ = v_snd_4167_;
v_err_4171_ = v___x_4193_;
goto v___jp_4168_;
}
v___jp_4168_:
{
uint8_t v_decide_4172_; 
v_decide_4172_ = lean_nat_dec_eq(v_snd_4167_, v_snd_4170_);
lean_dec(v_snd_4170_);
lean_dec(v_snd_4167_);
if (v_decide_4172_ == 0)
{
lean_object* v___x_4173_; 
lean_dec_ref(v_acc_4164_);
lean_inc(v_err_4171_);
v___x_4173_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4173_, 0, v_pos_4169_);
lean_ctor_set(v___x_4173_, 1, v_err_4171_);
return v___x_4173_;
}
else
{
lean_object* v___x_4174_; 
v___x_4174_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4174_, 0, v_pos_4169_);
lean_ctor_set(v___x_4174_, 1, v_acc_4164_);
return v___x_4174_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseModifier(lean_object* v_a_4267_){
_start:
{
lean_object* v_fst_4268_; lean_object* v_snd_4269_; lean_object* v___f_4270_; lean_object* v_snd_4272_; lean_object* v___y_4273_; lean_object* v_pos_4274_; lean_object* v_snd_4312_; lean_object* v_pos_4313_; lean_object* v_err_4314_; lean_object* v___f_4316_; lean_object* v_snd_4318_; lean_object* v___y_4319_; lean_object* v_pos_4320_; lean_object* v_snd_4350_; lean_object* v_pos_4351_; lean_object* v_err_4352_; lean_object* v___f_4354_; lean_object* v_snd_4356_; lean_object* v___y_4357_; lean_object* v_pos_4358_; lean_object* v_snd_4388_; lean_object* v_pos_4389_; lean_object* v_err_4390_; lean_object* v___f_4392_; lean_object* v_snd_4394_; lean_object* v___y_4395_; lean_object* v_pos_4396_; lean_object* v_snd_4426_; lean_object* v_pos_4427_; lean_object* v_err_4428_; lean_object* v___f_4430_; lean_object* v_snd_4432_; lean_object* v___y_4433_; lean_object* v_pos_4434_; lean_object* v_snd_4464_; lean_object* v_pos_4465_; lean_object* v_err_4466_; lean_object* v___f_4468_; lean_object* v_snd_4470_; lean_object* v___y_4471_; lean_object* v_pos_4472_; lean_object* v_snd_4502_; lean_object* v_pos_4503_; lean_object* v_err_4504_; lean_object* v_snd_4507_; lean_object* v___y_4508_; lean_object* v_pos_4509_; lean_object* v_snd_4539_; lean_object* v_pos_4540_; lean_object* v_err_4541_; lean_object* v___f_4543_; lean_object* v_snd_4545_; lean_object* v___y_4546_; lean_object* v_pos_4547_; lean_object* v_snd_4576_; lean_object* v_pos_4577_; lean_object* v_err_4578_; lean_object* v___f_4580_; lean_object* v_snd_4582_; lean_object* v___y_4583_; lean_object* v_pos_4584_; lean_object* v_snd_4613_; lean_object* v_pos_4614_; lean_object* v_err_4615_; lean_object* v___f_4617_; lean_object* v_snd_4619_; lean_object* v___y_4620_; lean_object* v_pos_4621_; lean_object* v_snd_4650_; lean_object* v_pos_4651_; lean_object* v_err_4652_; lean_object* v___f_4654_; lean_object* v_snd_4656_; lean_object* v___y_4657_; lean_object* v_pos_4658_; lean_object* v_snd_4688_; lean_object* v_pos_4689_; lean_object* v_err_4690_; lean_object* v___f_4692_; lean_object* v___y_4694_; lean_object* v_snd_4695_; lean_object* v___y_4696_; lean_object* v_pos_4697_; lean_object* v___y_4727_; lean_object* v_snd_4728_; lean_object* v_pos_4729_; lean_object* v_err_4730_; lean_object* v___f_4732_; lean_object* v_snd_4734_; lean_object* v___y_4735_; lean_object* v___y_4736_; lean_object* v_pos_4737_; lean_object* v_snd_4767_; lean_object* v___y_4768_; lean_object* v_pos_4769_; lean_object* v_err_4770_; lean_object* v___f_4772_; lean_object* v___y_4774_; lean_object* v_snd_4775_; lean_object* v___y_4776_; lean_object* v_pos_4777_; lean_object* v___y_4807_; lean_object* v_snd_4808_; lean_object* v_pos_4809_; lean_object* v_err_4810_; lean_object* v___f_4812_; lean_object* v___y_4814_; lean_object* v_snd_4815_; lean_object* v___y_4816_; lean_object* v_pos_4817_; lean_object* v___y_4847_; lean_object* v_snd_4848_; lean_object* v_pos_4849_; lean_object* v_err_4850_; lean_object* v___f_4852_; lean_object* v___y_4854_; lean_object* v_snd_4855_; lean_object* v___y_4856_; lean_object* v_pos_4857_; lean_object* v___y_4887_; lean_object* v_snd_4888_; lean_object* v_pos_4889_; lean_object* v_err_4890_; lean_object* v___f_4892_; lean_object* v___y_4894_; lean_object* v_snd_4895_; lean_object* v___y_4896_; lean_object* v_pos_4897_; lean_object* v___y_4927_; lean_object* v_snd_4928_; lean_object* v_pos_4929_; lean_object* v_err_4930_; lean_object* v___y_4933_; lean_object* v_snd_4934_; lean_object* v___y_4935_; lean_object* v_pos_4936_; lean_object* v___y_4966_; lean_object* v_snd_4967_; lean_object* v_pos_4968_; lean_object* v_err_4969_; lean_object* v___y_4972_; lean_object* v_snd_4973_; lean_object* v___y_4974_; lean_object* v_pos_4975_; lean_object* v___y_5005_; lean_object* v_snd_5006_; lean_object* v_pos_5007_; lean_object* v_err_5008_; lean_object* v_snd_5011_; lean_object* v___y_5012_; lean_object* v___y_5013_; lean_object* v_pos_5014_; lean_object* v___y_5044_; lean_object* v_snd_5045_; lean_object* v_pos_5046_; lean_object* v_err_5047_; lean_object* v___f_5049_; lean_object* v___y_5051_; lean_object* v_snd_5052_; lean_object* v___y_5053_; lean_object* v___y_5054_; lean_object* v_pos_5055_; lean_object* v___y_5085_; lean_object* v_snd_5086_; lean_object* v___y_5087_; lean_object* v_pos_5088_; lean_object* v_err_5089_; lean_object* v___f_5091_; lean_object* v_snd_5093_; lean_object* v___y_5094_; lean_object* v___y_5095_; lean_object* v___y_5096_; lean_object* v_pos_5097_; lean_object* v_snd_5127_; lean_object* v___y_5128_; lean_object* v___y_5129_; lean_object* v_pos_5130_; lean_object* v_err_5131_; lean_object* v___f_5133_; lean_object* v___y_5135_; lean_object* v_snd_5136_; lean_object* v___y_5137_; lean_object* v___y_5138_; lean_object* v_pos_5139_; lean_object* v___y_5169_; lean_object* v_snd_5170_; lean_object* v___y_5171_; lean_object* v_pos_5172_; lean_object* v_err_5173_; lean_object* v___f_5175_; lean_object* v___y_5177_; lean_object* v___y_5178_; lean_object* v___y_5179_; lean_object* v___y_5180_; lean_object* v_pos_5181_; lean_object* v___y_5211_; lean_object* v___y_5212_; lean_object* v___y_5213_; lean_object* v_pos_5214_; lean_object* v_err_5215_; lean_object* v___f_5217_; lean_object* v___y_5219_; lean_object* v_snd_5220_; lean_object* v___y_5221_; lean_object* v_pos_5222_; lean_object* v___y_5253_; lean_object* v_snd_5254_; lean_object* v_pos_5255_; lean_object* v_err_5256_; lean_object* v___f_5258_; lean_object* v___y_5260_; lean_object* v_snd_5261_; lean_object* v___y_5262_; lean_object* v_pos_5263_; lean_object* v___y_5293_; lean_object* v_snd_5294_; lean_object* v_pos_5295_; lean_object* v_err_5296_; lean_object* v___f_5298_; lean_object* v___y_5300_; lean_object* v_snd_5301_; lean_object* v___y_5302_; lean_object* v_pos_5303_; lean_object* v___y_5333_; lean_object* v_snd_5334_; lean_object* v_pos_5335_; lean_object* v_err_5336_; lean_object* v___f_5338_; lean_object* v___y_5340_; lean_object* v___y_5341_; lean_object* v___y_5342_; lean_object* v_pos_5343_; lean_object* v___y_5373_; lean_object* v___y_5374_; lean_object* v_pos_5375_; lean_object* v_err_5376_; lean_object* v___f_5378_; lean_object* v_snd_5380_; lean_object* v___y_5381_; lean_object* v_pos_5382_; lean_object* v_snd_5413_; lean_object* v_pos_5414_; lean_object* v_err_5415_; lean_object* v___f_5417_; lean_object* v_snd_5419_; lean_object* v___y_5420_; lean_object* v_pos_5421_; lean_object* v_snd_5451_; lean_object* v_pos_5452_; lean_object* v_err_5453_; lean_object* v___f_5455_; lean_object* v_snd_5457_; lean_object* v___y_5458_; lean_object* v_pos_5459_; lean_object* v_snd_5489_; lean_object* v_pos_5490_; lean_object* v_err_5491_; lean_object* v___f_5493_; lean_object* v_snd_5495_; lean_object* v___y_5496_; lean_object* v_pos_5497_; lean_object* v_snd_5528_; lean_object* v_pos_5529_; lean_object* v_err_5530_; lean_object* v___f_5532_; lean_object* v_snd_5534_; lean_object* v___y_5535_; lean_object* v_pos_5536_; lean_object* v_snd_5566_; lean_object* v_pos_5567_; lean_object* v_err_5568_; lean_object* v___f_5570_; lean_object* v_snd_5572_; lean_object* v___y_5573_; lean_object* v_pos_5574_; lean_object* v_snd_5604_; lean_object* v_pos_5605_; lean_object* v_err_5606_; lean_object* v___f_5608_; lean_object* v___y_5610_; lean_object* v_pos_5611_; lean_object* v_pos_5641_; lean_object* v_err_5642_; lean_object* v___x_5644_; uint8_t v_decide_5645_; 
v_fst_4268_ = lean_ctor_get(v_a_4267_, 0);
v_snd_4269_ = lean_ctor_get(v_a_4267_, 1);
lean_inc(v_snd_4269_);
v___f_4270_ = ((lean_object*)(l_Std_Time_parseModifier___closed__0));
v___f_4316_ = ((lean_object*)(l_Std_Time_parseModifier___closed__2));
v___f_4354_ = ((lean_object*)(l_Std_Time_parseModifier___closed__4));
v___f_4392_ = ((lean_object*)(l_Std_Time_parseModifier___closed__6));
v___f_4430_ = ((lean_object*)(l_Std_Time_parseModifier___closed__8));
v___f_4468_ = ((lean_object*)(l_Std_Time_parseModifier___closed__10));
v___f_4543_ = ((lean_object*)(l_Std_Time_parseModifier___closed__13));
v___f_4580_ = ((lean_object*)(l_Std_Time_parseModifier___closed__15));
v___f_4617_ = ((lean_object*)(l_Std_Time_parseModifier___closed__17));
v___f_4654_ = ((lean_object*)(l_Std_Time_parseModifier___closed__19));
v___f_4692_ = ((lean_object*)(l_Std_Time_parseModifier___closed__21));
v___f_4732_ = ((lean_object*)(l_Std_Time_parseModifier___closed__23));
v___f_4772_ = ((lean_object*)(l_Std_Time_parseModifier___closed__25));
v___f_4812_ = ((lean_object*)(l_Std_Time_parseModifier___closed__27));
v___f_4852_ = ((lean_object*)(l_Std_Time_parseModifier___closed__29));
v___f_4892_ = ((lean_object*)(l_Std_Time_parseModifier___closed__31));
v___f_5049_ = ((lean_object*)(l_Std_Time_parseModifier___closed__36));
v___f_5091_ = ((lean_object*)(l_Std_Time_parseModifier___closed__38));
v___f_5133_ = ((lean_object*)(l_Std_Time_parseModifier___closed__40));
v___f_5175_ = ((lean_object*)(l_Std_Time_parseModifier___closed__42));
v___f_5217_ = ((lean_object*)(l_Std_Time_parseModifier___closed__44));
v___f_5258_ = ((lean_object*)(l_Std_Time_parseModifier___closed__47));
v___f_5298_ = ((lean_object*)(l_Std_Time_parseModifier___closed__49));
v___f_5338_ = ((lean_object*)(l_Std_Time_parseModifier___closed__51));
v___f_5378_ = ((lean_object*)(l_Std_Time_parseModifier___closed__53));
v___f_5417_ = ((lean_object*)(l_Std_Time_parseModifier___closed__56));
v___f_5455_ = ((lean_object*)(l_Std_Time_parseModifier___closed__58));
v___f_5493_ = ((lean_object*)(l_Std_Time_parseModifier___closed__60));
v___f_5532_ = ((lean_object*)(l_Std_Time_parseModifier___closed__63));
v___f_5570_ = ((lean_object*)(l_Std_Time_parseModifier___closed__65));
v___f_5608_ = ((lean_object*)(l_Std_Time_parseModifier___closed__67));
v___x_5644_ = lean_string_utf8_byte_size(v_fst_4268_);
v_decide_5645_ = lean_nat_dec_eq(v_snd_4269_, v___x_5644_);
if (v_decide_5645_ == 0)
{
uint32_t v___x_5646_; uint32_t v_c_5647_; uint8_t v___x_5648_; 
v___x_5646_ = 71;
v_c_5647_ = lean_string_utf8_get_fast(v_fst_4268_, v_snd_4269_);
v___x_5648_ = lean_uint32_dec_eq(v_c_5647_, v___x_5646_);
if (v___x_5648_ == 0)
{
lean_object* v___x_5649_; 
v___x_5649_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__35___closed__1));
v_pos_5641_ = v_a_4267_;
v_err_5642_ = v___x_5649_;
goto v___jp_5640_;
}
else
{
lean_object* v___x_5651_; uint8_t v_isShared_5652_; uint8_t v_isSharedCheck_5666_; 
lean_inc(v_fst_4268_);
v_isSharedCheck_5666_ = !lean_is_exclusive(v_a_4267_);
if (v_isSharedCheck_5666_ == 0)
{
lean_object* v_unused_5667_; lean_object* v_unused_5668_; 
v_unused_5667_ = lean_ctor_get(v_a_4267_, 1);
lean_dec(v_unused_5667_);
v_unused_5668_ = lean_ctor_get(v_a_4267_, 0);
lean_dec(v_unused_5668_);
v___x_5651_ = v_a_4267_;
v_isShared_5652_ = v_isSharedCheck_5666_;
goto v_resetjp_5650_;
}
else
{
lean_dec(v_a_4267_);
v___x_5651_ = lean_box(0);
v_isShared_5652_ = v_isSharedCheck_5666_;
goto v_resetjp_5650_;
}
v_resetjp_5650_:
{
lean_object* v___x_5653_; lean_object* v_it_x27_5655_; 
v___x_5653_ = lean_string_utf8_next_fast(v_fst_4268_, v_snd_4269_);
if (v_isShared_5652_ == 0)
{
lean_ctor_set(v___x_5651_, 1, v___x_5653_);
v_it_x27_5655_ = v___x_5651_;
goto v_reusejp_5654_;
}
else
{
lean_object* v_reuseFailAlloc_5665_; 
v_reuseFailAlloc_5665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5665_, 0, v_fst_4268_);
lean_ctor_set(v_reuseFailAlloc_5665_, 1, v___x_5653_);
v_it_x27_5655_ = v_reuseFailAlloc_5665_;
goto v_reusejp_5654_;
}
v_reusejp_5654_:
{
lean_object* v___x_5656_; lean_object* v___x_5657_; 
v___x_5656_ = ((lean_object*)(l_Std_Time_parseModifier___closed__69));
v___x_5657_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__35(v___x_5656_, v_it_x27_5655_);
if (lean_obj_tag(v___x_5657_) == 0)
{
lean_object* v_pos_5658_; lean_object* v_res_5659_; lean_object* v___f_5660_; lean_object* v___x_5661_; 
v_pos_5658_ = lean_ctor_get(v___x_5657_, 0);
lean_inc(v_pos_5658_);
v_res_5659_ = lean_ctor_get(v___x_5657_, 1);
lean_inc(v_res_5659_);
lean_dec_ref_known(v___x_5657_, 2);
v___f_5660_ = ((lean_object*)(l_Std_Time_parseModifier___closed__70));
v___x_5661_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseText(v___f_5660_, v_res_5659_, v_pos_5658_);
if (lean_obj_tag(v___x_5661_) == 0)
{
lean_dec(v_snd_4269_);
return v___x_5661_;
}
else
{
lean_object* v_pos_5662_; 
v_pos_5662_ = lean_ctor_get(v___x_5661_, 0);
lean_inc(v_pos_5662_);
v___y_5610_ = v___x_5661_;
v_pos_5611_ = v_pos_5662_;
goto v___jp_5609_;
}
}
else
{
lean_object* v_pos_5663_; lean_object* v_err_5664_; 
v_pos_5663_ = lean_ctor_get(v___x_5657_, 0);
lean_inc(v_pos_5663_);
v_err_5664_ = lean_ctor_get(v___x_5657_, 1);
lean_inc(v_err_5664_);
lean_dec_ref_known(v___x_5657_, 2);
v_pos_5641_ = v_pos_5663_;
v_err_5642_ = v_err_5664_;
goto v___jp_5640_;
}
}
}
}
}
else
{
lean_object* v___x_5669_; 
v___x_5669_ = lean_box(0);
v_pos_5641_ = v_a_4267_;
v_err_5642_ = v___x_5669_;
goto v___jp_5640_;
}
v___jp_4271_:
{
lean_object* v_fst_4275_; lean_object* v_snd_4276_; uint8_t v_decide_4277_; 
v_fst_4275_ = lean_ctor_get(v_pos_4274_, 0);
v_snd_4276_ = lean_ctor_get(v_pos_4274_, 1);
v_decide_4277_ = lean_nat_dec_eq(v_snd_4272_, v_snd_4276_);
lean_dec(v_snd_4272_);
if (v_decide_4277_ == 0)
{
lean_dec_ref(v_pos_4274_);
return v___y_4273_;
}
else
{
lean_object* v___x_4278_; uint8_t v_decide_4279_; 
lean_dec_ref(v___y_4273_);
v___x_4278_ = lean_string_utf8_byte_size(v_fst_4275_);
v_decide_4279_ = lean_nat_dec_eq(v_snd_4276_, v___x_4278_);
if (v_decide_4279_ == 0)
{
uint32_t v___x_4280_; uint32_t v_c_4281_; uint8_t v___x_4282_; 
v___x_4280_ = 90;
v_c_4281_ = lean_string_utf8_get_fast(v_fst_4275_, v_snd_4276_);
v___x_4282_ = lean_uint32_dec_eq(v_c_4281_, v___x_4280_);
if (v___x_4282_ == 0)
{
lean_object* v___x_4283_; lean_object* v___x_4284_; 
v___x_4283_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__0___closed__1));
v___x_4284_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4284_, 0, v_pos_4274_);
lean_ctor_set(v___x_4284_, 1, v___x_4283_);
return v___x_4284_;
}
else
{
lean_object* v___x_4286_; uint8_t v_isShared_4287_; uint8_t v_isSharedCheck_4306_; 
lean_inc(v_snd_4276_);
lean_inc(v_fst_4275_);
v_isSharedCheck_4306_ = !lean_is_exclusive(v_pos_4274_);
if (v_isSharedCheck_4306_ == 0)
{
lean_object* v_unused_4307_; lean_object* v_unused_4308_; 
v_unused_4307_ = lean_ctor_get(v_pos_4274_, 1);
lean_dec(v_unused_4307_);
v_unused_4308_ = lean_ctor_get(v_pos_4274_, 0);
lean_dec(v_unused_4308_);
v___x_4286_ = v_pos_4274_;
v_isShared_4287_ = v_isSharedCheck_4306_;
goto v_resetjp_4285_;
}
else
{
lean_dec(v_pos_4274_);
v___x_4286_ = lean_box(0);
v_isShared_4287_ = v_isSharedCheck_4306_;
goto v_resetjp_4285_;
}
v_resetjp_4285_:
{
lean_object* v___x_4288_; lean_object* v_it_x27_4290_; 
v___x_4288_ = lean_string_utf8_next_fast(v_fst_4275_, v_snd_4276_);
lean_dec(v_snd_4276_);
if (v_isShared_4287_ == 0)
{
lean_ctor_set(v___x_4286_, 1, v___x_4288_);
v_it_x27_4290_ = v___x_4286_;
goto v_reusejp_4289_;
}
else
{
lean_object* v_reuseFailAlloc_4305_; 
v_reuseFailAlloc_4305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4305_, 0, v_fst_4275_);
lean_ctor_set(v_reuseFailAlloc_4305_, 1, v___x_4288_);
v_it_x27_4290_ = v_reuseFailAlloc_4305_;
goto v_reusejp_4289_;
}
v_reusejp_4289_:
{
lean_object* v___x_4291_; lean_object* v___x_4292_; 
v___x_4291_ = ((lean_object*)(l_Std_Time_parseModifier___closed__1));
v___x_4292_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__0(v___x_4291_, v_it_x27_4290_);
if (lean_obj_tag(v___x_4292_) == 0)
{
lean_object* v_pos_4293_; lean_object* v_res_4294_; lean_object* v___x_4295_; 
v_pos_4293_ = lean_ctor_get(v___x_4292_, 0);
lean_inc(v_pos_4293_);
v_res_4294_ = lean_ctor_get(v___x_4292_, 1);
lean_inc(v_res_4294_);
lean_dec_ref_known(v___x_4292_, 2);
v___x_4295_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseOffsetZ(v___f_4270_, v_res_4294_, v_pos_4293_);
return v___x_4295_;
}
else
{
lean_object* v_pos_4296_; lean_object* v_err_4297_; lean_object* v___x_4299_; uint8_t v_isShared_4300_; uint8_t v_isSharedCheck_4304_; 
v_pos_4296_ = lean_ctor_get(v___x_4292_, 0);
v_err_4297_ = lean_ctor_get(v___x_4292_, 1);
v_isSharedCheck_4304_ = !lean_is_exclusive(v___x_4292_);
if (v_isSharedCheck_4304_ == 0)
{
v___x_4299_ = v___x_4292_;
v_isShared_4300_ = v_isSharedCheck_4304_;
goto v_resetjp_4298_;
}
else
{
lean_inc(v_err_4297_);
lean_inc(v_pos_4296_);
lean_dec(v___x_4292_);
v___x_4299_ = lean_box(0);
v_isShared_4300_ = v_isSharedCheck_4304_;
goto v_resetjp_4298_;
}
v_resetjp_4298_:
{
lean_object* v___x_4302_; 
if (v_isShared_4300_ == 0)
{
v___x_4302_ = v___x_4299_;
goto v_reusejp_4301_;
}
else
{
lean_object* v_reuseFailAlloc_4303_; 
v_reuseFailAlloc_4303_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4303_, 0, v_pos_4296_);
lean_ctor_set(v_reuseFailAlloc_4303_, 1, v_err_4297_);
v___x_4302_ = v_reuseFailAlloc_4303_;
goto v_reusejp_4301_;
}
v_reusejp_4301_:
{
return v___x_4302_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_4309_; lean_object* v___x_4310_; 
v___x_4309_ = lean_box(0);
v___x_4310_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4310_, 0, v_pos_4274_);
lean_ctor_set(v___x_4310_, 1, v___x_4309_);
return v___x_4310_;
}
}
}
v___jp_4311_:
{
lean_object* v___x_4315_; 
lean_inc_ref(v_pos_4313_);
v___x_4315_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4315_, 0, v_pos_4313_);
lean_ctor_set(v___x_4315_, 1, v_err_4314_);
v_snd_4272_ = v_snd_4312_;
v___y_4273_ = v___x_4315_;
v_pos_4274_ = v_pos_4313_;
goto v___jp_4271_;
}
v___jp_4317_:
{
lean_object* v_fst_4321_; lean_object* v_snd_4322_; uint8_t v_decide_4323_; 
v_fst_4321_ = lean_ctor_get(v_pos_4320_, 0);
v_snd_4322_ = lean_ctor_get(v_pos_4320_, 1);
lean_inc(v_snd_4322_);
v_decide_4323_ = lean_nat_dec_eq(v_snd_4318_, v_snd_4322_);
lean_dec(v_snd_4318_);
if (v_decide_4323_ == 0)
{
lean_dec(v_snd_4322_);
lean_dec_ref(v_pos_4320_);
return v___y_4319_;
}
else
{
lean_object* v___x_4324_; uint8_t v_decide_4325_; 
lean_dec_ref(v___y_4319_);
v___x_4324_ = lean_string_utf8_byte_size(v_fst_4321_);
v_decide_4325_ = lean_nat_dec_eq(v_snd_4322_, v___x_4324_);
if (v_decide_4325_ == 0)
{
uint32_t v___x_4326_; uint32_t v_c_4327_; uint8_t v___x_4328_; 
v___x_4326_ = 120;
v_c_4327_ = lean_string_utf8_get_fast(v_fst_4321_, v_snd_4322_);
v___x_4328_ = lean_uint32_dec_eq(v_c_4327_, v___x_4326_);
if (v___x_4328_ == 0)
{
lean_object* v___x_4329_; 
v___x_4329_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__1___closed__1));
v_snd_4312_ = v_snd_4322_;
v_pos_4313_ = v_pos_4320_;
v_err_4314_ = v___x_4329_;
goto v___jp_4311_;
}
else
{
lean_object* v___x_4331_; uint8_t v_isShared_4332_; uint8_t v_isSharedCheck_4345_; 
lean_inc(v_fst_4321_);
v_isSharedCheck_4345_ = !lean_is_exclusive(v_pos_4320_);
if (v_isSharedCheck_4345_ == 0)
{
lean_object* v_unused_4346_; lean_object* v_unused_4347_; 
v_unused_4346_ = lean_ctor_get(v_pos_4320_, 1);
lean_dec(v_unused_4346_);
v_unused_4347_ = lean_ctor_get(v_pos_4320_, 0);
lean_dec(v_unused_4347_);
v___x_4331_ = v_pos_4320_;
v_isShared_4332_ = v_isSharedCheck_4345_;
goto v_resetjp_4330_;
}
else
{
lean_dec(v_pos_4320_);
v___x_4331_ = lean_box(0);
v_isShared_4332_ = v_isSharedCheck_4345_;
goto v_resetjp_4330_;
}
v_resetjp_4330_:
{
lean_object* v___x_4333_; lean_object* v_it_x27_4335_; 
v___x_4333_ = lean_string_utf8_next_fast(v_fst_4321_, v_snd_4322_);
if (v_isShared_4332_ == 0)
{
lean_ctor_set(v___x_4331_, 1, v___x_4333_);
v_it_x27_4335_ = v___x_4331_;
goto v_reusejp_4334_;
}
else
{
lean_object* v_reuseFailAlloc_4344_; 
v_reuseFailAlloc_4344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4344_, 0, v_fst_4321_);
lean_ctor_set(v_reuseFailAlloc_4344_, 1, v___x_4333_);
v_it_x27_4335_ = v_reuseFailAlloc_4344_;
goto v_reusejp_4334_;
}
v_reusejp_4334_:
{
lean_object* v___x_4336_; lean_object* v___x_4337_; 
v___x_4336_ = ((lean_object*)(l_Std_Time_parseModifier___closed__3));
v___x_4337_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__1(v___x_4336_, v_it_x27_4335_);
if (lean_obj_tag(v___x_4337_) == 0)
{
lean_object* v_pos_4338_; lean_object* v_res_4339_; lean_object* v___x_4340_; 
v_pos_4338_ = lean_ctor_get(v___x_4337_, 0);
lean_inc(v_pos_4338_);
v_res_4339_ = lean_ctor_get(v___x_4337_, 1);
lean_inc(v_res_4339_);
lean_dec_ref_known(v___x_4337_, 2);
v___x_4340_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseOffsetX(v___f_4316_, v_res_4339_, v_pos_4338_);
if (lean_obj_tag(v___x_4340_) == 0)
{
lean_dec(v_snd_4322_);
return v___x_4340_;
}
else
{
lean_object* v_pos_4341_; 
v_pos_4341_ = lean_ctor_get(v___x_4340_, 0);
lean_inc(v_pos_4341_);
v_snd_4272_ = v_snd_4322_;
v___y_4273_ = v___x_4340_;
v_pos_4274_ = v_pos_4341_;
goto v___jp_4271_;
}
}
else
{
lean_object* v_pos_4342_; lean_object* v_err_4343_; 
v_pos_4342_ = lean_ctor_get(v___x_4337_, 0);
lean_inc(v_pos_4342_);
v_err_4343_ = lean_ctor_get(v___x_4337_, 1);
lean_inc(v_err_4343_);
lean_dec_ref_known(v___x_4337_, 2);
v_snd_4312_ = v_snd_4322_;
v_pos_4313_ = v_pos_4342_;
v_err_4314_ = v_err_4343_;
goto v___jp_4311_;
}
}
}
}
}
else
{
lean_object* v___x_4348_; 
v___x_4348_ = lean_box(0);
v_snd_4312_ = v_snd_4322_;
v_pos_4313_ = v_pos_4320_;
v_err_4314_ = v___x_4348_;
goto v___jp_4311_;
}
}
}
v___jp_4349_:
{
lean_object* v___x_4353_; 
lean_inc_ref(v_pos_4351_);
v___x_4353_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4353_, 0, v_pos_4351_);
lean_ctor_set(v___x_4353_, 1, v_err_4352_);
v_snd_4318_ = v_snd_4350_;
v___y_4319_ = v___x_4353_;
v_pos_4320_ = v_pos_4351_;
goto v___jp_4317_;
}
v___jp_4355_:
{
lean_object* v_fst_4359_; lean_object* v_snd_4360_; uint8_t v_decide_4361_; 
v_fst_4359_ = lean_ctor_get(v_pos_4358_, 0);
v_snd_4360_ = lean_ctor_get(v_pos_4358_, 1);
lean_inc(v_snd_4360_);
v_decide_4361_ = lean_nat_dec_eq(v_snd_4356_, v_snd_4360_);
lean_dec(v_snd_4356_);
if (v_decide_4361_ == 0)
{
lean_dec(v_snd_4360_);
lean_dec_ref(v_pos_4358_);
return v___y_4357_;
}
else
{
lean_object* v___x_4362_; uint8_t v_decide_4363_; 
lean_dec_ref(v___y_4357_);
v___x_4362_ = lean_string_utf8_byte_size(v_fst_4359_);
v_decide_4363_ = lean_nat_dec_eq(v_snd_4360_, v___x_4362_);
if (v_decide_4363_ == 0)
{
uint32_t v___x_4364_; uint32_t v_c_4365_; uint8_t v___x_4366_; 
v___x_4364_ = 88;
v_c_4365_ = lean_string_utf8_get_fast(v_fst_4359_, v_snd_4360_);
v___x_4366_ = lean_uint32_dec_eq(v_c_4365_, v___x_4364_);
if (v___x_4366_ == 0)
{
lean_object* v___x_4367_; 
v___x_4367_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__2___closed__1));
v_snd_4350_ = v_snd_4360_;
v_pos_4351_ = v_pos_4358_;
v_err_4352_ = v___x_4367_;
goto v___jp_4349_;
}
else
{
lean_object* v___x_4369_; uint8_t v_isShared_4370_; uint8_t v_isSharedCheck_4383_; 
lean_inc(v_fst_4359_);
v_isSharedCheck_4383_ = !lean_is_exclusive(v_pos_4358_);
if (v_isSharedCheck_4383_ == 0)
{
lean_object* v_unused_4384_; lean_object* v_unused_4385_; 
v_unused_4384_ = lean_ctor_get(v_pos_4358_, 1);
lean_dec(v_unused_4384_);
v_unused_4385_ = lean_ctor_get(v_pos_4358_, 0);
lean_dec(v_unused_4385_);
v___x_4369_ = v_pos_4358_;
v_isShared_4370_ = v_isSharedCheck_4383_;
goto v_resetjp_4368_;
}
else
{
lean_dec(v_pos_4358_);
v___x_4369_ = lean_box(0);
v_isShared_4370_ = v_isSharedCheck_4383_;
goto v_resetjp_4368_;
}
v_resetjp_4368_:
{
lean_object* v___x_4371_; lean_object* v_it_x27_4373_; 
v___x_4371_ = lean_string_utf8_next_fast(v_fst_4359_, v_snd_4360_);
if (v_isShared_4370_ == 0)
{
lean_ctor_set(v___x_4369_, 1, v___x_4371_);
v_it_x27_4373_ = v___x_4369_;
goto v_reusejp_4372_;
}
else
{
lean_object* v_reuseFailAlloc_4382_; 
v_reuseFailAlloc_4382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4382_, 0, v_fst_4359_);
lean_ctor_set(v_reuseFailAlloc_4382_, 1, v___x_4371_);
v_it_x27_4373_ = v_reuseFailAlloc_4382_;
goto v_reusejp_4372_;
}
v_reusejp_4372_:
{
lean_object* v___x_4374_; lean_object* v___x_4375_; 
v___x_4374_ = ((lean_object*)(l_Std_Time_parseModifier___closed__5));
v___x_4375_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__2(v___x_4374_, v_it_x27_4373_);
if (lean_obj_tag(v___x_4375_) == 0)
{
lean_object* v_pos_4376_; lean_object* v_res_4377_; lean_object* v___x_4378_; 
v_pos_4376_ = lean_ctor_get(v___x_4375_, 0);
lean_inc(v_pos_4376_);
v_res_4377_ = lean_ctor_get(v___x_4375_, 1);
lean_inc(v_res_4377_);
lean_dec_ref_known(v___x_4375_, 2);
v___x_4378_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseOffsetX(v___f_4354_, v_res_4377_, v_pos_4376_);
if (lean_obj_tag(v___x_4378_) == 0)
{
lean_dec(v_snd_4360_);
return v___x_4378_;
}
else
{
lean_object* v_pos_4379_; 
v_pos_4379_ = lean_ctor_get(v___x_4378_, 0);
lean_inc(v_pos_4379_);
v_snd_4318_ = v_snd_4360_;
v___y_4319_ = v___x_4378_;
v_pos_4320_ = v_pos_4379_;
goto v___jp_4317_;
}
}
else
{
lean_object* v_pos_4380_; lean_object* v_err_4381_; 
v_pos_4380_ = lean_ctor_get(v___x_4375_, 0);
lean_inc(v_pos_4380_);
v_err_4381_ = lean_ctor_get(v___x_4375_, 1);
lean_inc(v_err_4381_);
lean_dec_ref_known(v___x_4375_, 2);
v_snd_4350_ = v_snd_4360_;
v_pos_4351_ = v_pos_4380_;
v_err_4352_ = v_err_4381_;
goto v___jp_4349_;
}
}
}
}
}
else
{
lean_object* v___x_4386_; 
v___x_4386_ = lean_box(0);
v_snd_4350_ = v_snd_4360_;
v_pos_4351_ = v_pos_4358_;
v_err_4352_ = v___x_4386_;
goto v___jp_4349_;
}
}
}
v___jp_4387_:
{
lean_object* v___x_4391_; 
lean_inc_ref(v_pos_4389_);
v___x_4391_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4391_, 0, v_pos_4389_);
lean_ctor_set(v___x_4391_, 1, v_err_4390_);
v_snd_4356_ = v_snd_4388_;
v___y_4357_ = v___x_4391_;
v_pos_4358_ = v_pos_4389_;
goto v___jp_4355_;
}
v___jp_4393_:
{
lean_object* v_fst_4397_; lean_object* v_snd_4398_; uint8_t v_decide_4399_; 
v_fst_4397_ = lean_ctor_get(v_pos_4396_, 0);
v_snd_4398_ = lean_ctor_get(v_pos_4396_, 1);
lean_inc(v_snd_4398_);
v_decide_4399_ = lean_nat_dec_eq(v_snd_4394_, v_snd_4398_);
lean_dec(v_snd_4394_);
if (v_decide_4399_ == 0)
{
lean_dec(v_snd_4398_);
lean_dec_ref(v_pos_4396_);
return v___y_4395_;
}
else
{
lean_object* v___x_4400_; uint8_t v_decide_4401_; 
lean_dec_ref(v___y_4395_);
v___x_4400_ = lean_string_utf8_byte_size(v_fst_4397_);
v_decide_4401_ = lean_nat_dec_eq(v_snd_4398_, v___x_4400_);
if (v_decide_4401_ == 0)
{
uint32_t v___x_4402_; uint32_t v_c_4403_; uint8_t v___x_4404_; 
v___x_4402_ = 79;
v_c_4403_ = lean_string_utf8_get_fast(v_fst_4397_, v_snd_4398_);
v___x_4404_ = lean_uint32_dec_eq(v_c_4403_, v___x_4402_);
if (v___x_4404_ == 0)
{
lean_object* v___x_4405_; 
v___x_4405_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__3___closed__1));
v_snd_4388_ = v_snd_4398_;
v_pos_4389_ = v_pos_4396_;
v_err_4390_ = v___x_4405_;
goto v___jp_4387_;
}
else
{
lean_object* v___x_4407_; uint8_t v_isShared_4408_; uint8_t v_isSharedCheck_4421_; 
lean_inc(v_fst_4397_);
v_isSharedCheck_4421_ = !lean_is_exclusive(v_pos_4396_);
if (v_isSharedCheck_4421_ == 0)
{
lean_object* v_unused_4422_; lean_object* v_unused_4423_; 
v_unused_4422_ = lean_ctor_get(v_pos_4396_, 1);
lean_dec(v_unused_4422_);
v_unused_4423_ = lean_ctor_get(v_pos_4396_, 0);
lean_dec(v_unused_4423_);
v___x_4407_ = v_pos_4396_;
v_isShared_4408_ = v_isSharedCheck_4421_;
goto v_resetjp_4406_;
}
else
{
lean_dec(v_pos_4396_);
v___x_4407_ = lean_box(0);
v_isShared_4408_ = v_isSharedCheck_4421_;
goto v_resetjp_4406_;
}
v_resetjp_4406_:
{
lean_object* v___x_4409_; lean_object* v_it_x27_4411_; 
v___x_4409_ = lean_string_utf8_next_fast(v_fst_4397_, v_snd_4398_);
if (v_isShared_4408_ == 0)
{
lean_ctor_set(v___x_4407_, 1, v___x_4409_);
v_it_x27_4411_ = v___x_4407_;
goto v_reusejp_4410_;
}
else
{
lean_object* v_reuseFailAlloc_4420_; 
v_reuseFailAlloc_4420_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4420_, 0, v_fst_4397_);
lean_ctor_set(v_reuseFailAlloc_4420_, 1, v___x_4409_);
v_it_x27_4411_ = v_reuseFailAlloc_4420_;
goto v_reusejp_4410_;
}
v_reusejp_4410_:
{
lean_object* v___x_4412_; lean_object* v___x_4413_; 
v___x_4412_ = ((lean_object*)(l_Std_Time_parseModifier___closed__7));
v___x_4413_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__3(v___x_4412_, v_it_x27_4411_);
if (lean_obj_tag(v___x_4413_) == 0)
{
lean_object* v_pos_4414_; lean_object* v_res_4415_; lean_object* v___x_4416_; 
v_pos_4414_ = lean_ctor_get(v___x_4413_, 0);
lean_inc(v_pos_4414_);
v_res_4415_ = lean_ctor_get(v___x_4413_, 1);
lean_inc(v_res_4415_);
lean_dec_ref_known(v___x_4413_, 2);
v___x_4416_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseOffsetO(v___f_4392_, v_res_4415_, v_pos_4414_);
if (lean_obj_tag(v___x_4416_) == 0)
{
lean_dec(v_snd_4398_);
return v___x_4416_;
}
else
{
lean_object* v_pos_4417_; 
v_pos_4417_ = lean_ctor_get(v___x_4416_, 0);
lean_inc(v_pos_4417_);
v_snd_4356_ = v_snd_4398_;
v___y_4357_ = v___x_4416_;
v_pos_4358_ = v_pos_4417_;
goto v___jp_4355_;
}
}
else
{
lean_object* v_pos_4418_; lean_object* v_err_4419_; 
v_pos_4418_ = lean_ctor_get(v___x_4413_, 0);
lean_inc(v_pos_4418_);
v_err_4419_ = lean_ctor_get(v___x_4413_, 1);
lean_inc(v_err_4419_);
lean_dec_ref_known(v___x_4413_, 2);
v_snd_4388_ = v_snd_4398_;
v_pos_4389_ = v_pos_4418_;
v_err_4390_ = v_err_4419_;
goto v___jp_4387_;
}
}
}
}
}
else
{
lean_object* v___x_4424_; 
v___x_4424_ = lean_box(0);
v_snd_4388_ = v_snd_4398_;
v_pos_4389_ = v_pos_4396_;
v_err_4390_ = v___x_4424_;
goto v___jp_4387_;
}
}
}
v___jp_4425_:
{
lean_object* v___x_4429_; 
lean_inc_ref(v_pos_4427_);
v___x_4429_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4429_, 0, v_pos_4427_);
lean_ctor_set(v___x_4429_, 1, v_err_4428_);
v_snd_4394_ = v_snd_4426_;
v___y_4395_ = v___x_4429_;
v_pos_4396_ = v_pos_4427_;
goto v___jp_4393_;
}
v___jp_4431_:
{
lean_object* v_fst_4435_; lean_object* v_snd_4436_; uint8_t v_decide_4437_; 
v_fst_4435_ = lean_ctor_get(v_pos_4434_, 0);
v_snd_4436_ = lean_ctor_get(v_pos_4434_, 1);
lean_inc(v_snd_4436_);
v_decide_4437_ = lean_nat_dec_eq(v_snd_4432_, v_snd_4436_);
lean_dec(v_snd_4432_);
if (v_decide_4437_ == 0)
{
lean_dec(v_snd_4436_);
lean_dec_ref(v_pos_4434_);
return v___y_4433_;
}
else
{
lean_object* v___x_4438_; uint8_t v_decide_4439_; 
lean_dec_ref(v___y_4433_);
v___x_4438_ = lean_string_utf8_byte_size(v_fst_4435_);
v_decide_4439_ = lean_nat_dec_eq(v_snd_4436_, v___x_4438_);
if (v_decide_4439_ == 0)
{
uint32_t v___x_4440_; uint32_t v_c_4441_; uint8_t v___x_4442_; 
v___x_4440_ = 118;
v_c_4441_ = lean_string_utf8_get_fast(v_fst_4435_, v_snd_4436_);
v___x_4442_ = lean_uint32_dec_eq(v_c_4441_, v___x_4440_);
if (v___x_4442_ == 0)
{
lean_object* v___x_4443_; 
v___x_4443_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__4___closed__1));
v_snd_4426_ = v_snd_4436_;
v_pos_4427_ = v_pos_4434_;
v_err_4428_ = v___x_4443_;
goto v___jp_4425_;
}
else
{
lean_object* v___x_4445_; uint8_t v_isShared_4446_; uint8_t v_isSharedCheck_4459_; 
lean_inc(v_fst_4435_);
v_isSharedCheck_4459_ = !lean_is_exclusive(v_pos_4434_);
if (v_isSharedCheck_4459_ == 0)
{
lean_object* v_unused_4460_; lean_object* v_unused_4461_; 
v_unused_4460_ = lean_ctor_get(v_pos_4434_, 1);
lean_dec(v_unused_4460_);
v_unused_4461_ = lean_ctor_get(v_pos_4434_, 0);
lean_dec(v_unused_4461_);
v___x_4445_ = v_pos_4434_;
v_isShared_4446_ = v_isSharedCheck_4459_;
goto v_resetjp_4444_;
}
else
{
lean_dec(v_pos_4434_);
v___x_4445_ = lean_box(0);
v_isShared_4446_ = v_isSharedCheck_4459_;
goto v_resetjp_4444_;
}
v_resetjp_4444_:
{
lean_object* v___x_4447_; lean_object* v_it_x27_4449_; 
v___x_4447_ = lean_string_utf8_next_fast(v_fst_4435_, v_snd_4436_);
if (v_isShared_4446_ == 0)
{
lean_ctor_set(v___x_4445_, 1, v___x_4447_);
v_it_x27_4449_ = v___x_4445_;
goto v_reusejp_4448_;
}
else
{
lean_object* v_reuseFailAlloc_4458_; 
v_reuseFailAlloc_4458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4458_, 0, v_fst_4435_);
lean_ctor_set(v_reuseFailAlloc_4458_, 1, v___x_4447_);
v_it_x27_4449_ = v_reuseFailAlloc_4458_;
goto v_reusejp_4448_;
}
v_reusejp_4448_:
{
lean_object* v___x_4450_; lean_object* v___x_4451_; 
v___x_4450_ = ((lean_object*)(l_Std_Time_parseModifier___closed__9));
v___x_4451_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__4(v___x_4450_, v_it_x27_4449_);
if (lean_obj_tag(v___x_4451_) == 0)
{
lean_object* v_pos_4452_; lean_object* v_res_4453_; lean_object* v___x_4454_; 
v_pos_4452_ = lean_ctor_get(v___x_4451_, 0);
lean_inc(v_pos_4452_);
v_res_4453_ = lean_ctor_get(v___x_4451_, 1);
lean_inc(v_res_4453_);
lean_dec_ref_known(v___x_4451_, 2);
v___x_4454_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseZoneName(v___f_4430_, v_res_4453_, v_pos_4452_);
if (lean_obj_tag(v___x_4454_) == 0)
{
lean_dec(v_snd_4436_);
return v___x_4454_;
}
else
{
lean_object* v_pos_4455_; 
v_pos_4455_ = lean_ctor_get(v___x_4454_, 0);
lean_inc(v_pos_4455_);
v_snd_4394_ = v_snd_4436_;
v___y_4395_ = v___x_4454_;
v_pos_4396_ = v_pos_4455_;
goto v___jp_4393_;
}
}
else
{
lean_object* v_pos_4456_; lean_object* v_err_4457_; 
v_pos_4456_ = lean_ctor_get(v___x_4451_, 0);
lean_inc(v_pos_4456_);
v_err_4457_ = lean_ctor_get(v___x_4451_, 1);
lean_inc(v_err_4457_);
lean_dec_ref_known(v___x_4451_, 2);
v_snd_4426_ = v_snd_4436_;
v_pos_4427_ = v_pos_4456_;
v_err_4428_ = v_err_4457_;
goto v___jp_4425_;
}
}
}
}
}
else
{
lean_object* v___x_4462_; 
v___x_4462_ = lean_box(0);
v_snd_4426_ = v_snd_4436_;
v_pos_4427_ = v_pos_4434_;
v_err_4428_ = v___x_4462_;
goto v___jp_4425_;
}
}
}
v___jp_4463_:
{
lean_object* v___x_4467_; 
lean_inc_ref(v_pos_4465_);
v___x_4467_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4467_, 0, v_pos_4465_);
lean_ctor_set(v___x_4467_, 1, v_err_4466_);
v_snd_4432_ = v_snd_4464_;
v___y_4433_ = v___x_4467_;
v_pos_4434_ = v_pos_4465_;
goto v___jp_4431_;
}
v___jp_4469_:
{
lean_object* v_fst_4473_; lean_object* v_snd_4474_; uint8_t v_decide_4475_; 
v_fst_4473_ = lean_ctor_get(v_pos_4472_, 0);
v_snd_4474_ = lean_ctor_get(v_pos_4472_, 1);
lean_inc(v_snd_4474_);
v_decide_4475_ = lean_nat_dec_eq(v_snd_4470_, v_snd_4474_);
lean_dec(v_snd_4470_);
if (v_decide_4475_ == 0)
{
lean_dec(v_snd_4474_);
lean_dec_ref(v_pos_4472_);
return v___y_4471_;
}
else
{
lean_object* v___x_4476_; uint8_t v_decide_4477_; 
lean_dec_ref(v___y_4471_);
v___x_4476_ = lean_string_utf8_byte_size(v_fst_4473_);
v_decide_4477_ = lean_nat_dec_eq(v_snd_4474_, v___x_4476_);
if (v_decide_4477_ == 0)
{
uint32_t v___x_4478_; uint32_t v_c_4479_; uint8_t v___x_4480_; 
v___x_4478_ = 122;
v_c_4479_ = lean_string_utf8_get_fast(v_fst_4473_, v_snd_4474_);
v___x_4480_ = lean_uint32_dec_eq(v_c_4479_, v___x_4478_);
if (v___x_4480_ == 0)
{
lean_object* v___x_4481_; 
v___x_4481_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__5___closed__1));
v_snd_4464_ = v_snd_4474_;
v_pos_4465_ = v_pos_4472_;
v_err_4466_ = v___x_4481_;
goto v___jp_4463_;
}
else
{
lean_object* v___x_4483_; uint8_t v_isShared_4484_; uint8_t v_isSharedCheck_4497_; 
lean_inc(v_fst_4473_);
v_isSharedCheck_4497_ = !lean_is_exclusive(v_pos_4472_);
if (v_isSharedCheck_4497_ == 0)
{
lean_object* v_unused_4498_; lean_object* v_unused_4499_; 
v_unused_4498_ = lean_ctor_get(v_pos_4472_, 1);
lean_dec(v_unused_4498_);
v_unused_4499_ = lean_ctor_get(v_pos_4472_, 0);
lean_dec(v_unused_4499_);
v___x_4483_ = v_pos_4472_;
v_isShared_4484_ = v_isSharedCheck_4497_;
goto v_resetjp_4482_;
}
else
{
lean_dec(v_pos_4472_);
v___x_4483_ = lean_box(0);
v_isShared_4484_ = v_isSharedCheck_4497_;
goto v_resetjp_4482_;
}
v_resetjp_4482_:
{
lean_object* v___x_4485_; lean_object* v_it_x27_4487_; 
v___x_4485_ = lean_string_utf8_next_fast(v_fst_4473_, v_snd_4474_);
if (v_isShared_4484_ == 0)
{
lean_ctor_set(v___x_4483_, 1, v___x_4485_);
v_it_x27_4487_ = v___x_4483_;
goto v_reusejp_4486_;
}
else
{
lean_object* v_reuseFailAlloc_4496_; 
v_reuseFailAlloc_4496_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4496_, 0, v_fst_4473_);
lean_ctor_set(v_reuseFailAlloc_4496_, 1, v___x_4485_);
v_it_x27_4487_ = v_reuseFailAlloc_4496_;
goto v_reusejp_4486_;
}
v_reusejp_4486_:
{
lean_object* v___x_4488_; lean_object* v___x_4489_; 
v___x_4488_ = ((lean_object*)(l_Std_Time_parseModifier___closed__11));
v___x_4489_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__5(v___x_4488_, v_it_x27_4487_);
if (lean_obj_tag(v___x_4489_) == 0)
{
lean_object* v_pos_4490_; lean_object* v_res_4491_; lean_object* v___x_4492_; 
v_pos_4490_ = lean_ctor_get(v___x_4489_, 0);
lean_inc(v_pos_4490_);
v_res_4491_ = lean_ctor_get(v___x_4489_, 1);
lean_inc(v_res_4491_);
lean_dec_ref_known(v___x_4489_, 2);
v___x_4492_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseZoneName(v___f_4468_, v_res_4491_, v_pos_4490_);
if (lean_obj_tag(v___x_4492_) == 0)
{
lean_dec(v_snd_4474_);
return v___x_4492_;
}
else
{
lean_object* v_pos_4493_; 
v_pos_4493_ = lean_ctor_get(v___x_4492_, 0);
lean_inc(v_pos_4493_);
v_snd_4432_ = v_snd_4474_;
v___y_4433_ = v___x_4492_;
v_pos_4434_ = v_pos_4493_;
goto v___jp_4431_;
}
}
else
{
lean_object* v_pos_4494_; lean_object* v_err_4495_; 
v_pos_4494_ = lean_ctor_get(v___x_4489_, 0);
lean_inc(v_pos_4494_);
v_err_4495_ = lean_ctor_get(v___x_4489_, 1);
lean_inc(v_err_4495_);
lean_dec_ref_known(v___x_4489_, 2);
v_snd_4464_ = v_snd_4474_;
v_pos_4465_ = v_pos_4494_;
v_err_4466_ = v_err_4495_;
goto v___jp_4463_;
}
}
}
}
}
else
{
lean_object* v___x_4500_; 
v___x_4500_ = lean_box(0);
v_snd_4464_ = v_snd_4474_;
v_pos_4465_ = v_pos_4472_;
v_err_4466_ = v___x_4500_;
goto v___jp_4463_;
}
}
}
v___jp_4501_:
{
lean_object* v___x_4505_; 
lean_inc_ref(v_pos_4503_);
v___x_4505_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4505_, 0, v_pos_4503_);
lean_ctor_set(v___x_4505_, 1, v_err_4504_);
v_snd_4470_ = v_snd_4502_;
v___y_4471_ = v___x_4505_;
v_pos_4472_ = v_pos_4503_;
goto v___jp_4469_;
}
v___jp_4506_:
{
lean_object* v_fst_4510_; lean_object* v_snd_4511_; uint8_t v_decide_4512_; 
v_fst_4510_ = lean_ctor_get(v_pos_4509_, 0);
v_snd_4511_ = lean_ctor_get(v_pos_4509_, 1);
lean_inc(v_snd_4511_);
v_decide_4512_ = lean_nat_dec_eq(v_snd_4507_, v_snd_4511_);
lean_dec(v_snd_4507_);
if (v_decide_4512_ == 0)
{
lean_dec(v_snd_4511_);
lean_dec_ref(v_pos_4509_);
return v___y_4508_;
}
else
{
lean_object* v___x_4513_; uint8_t v_decide_4514_; 
lean_dec_ref(v___y_4508_);
v___x_4513_ = lean_string_utf8_byte_size(v_fst_4510_);
v_decide_4514_ = lean_nat_dec_eq(v_snd_4511_, v___x_4513_);
if (v_decide_4514_ == 0)
{
uint32_t v___x_4515_; uint32_t v_c_4516_; uint8_t v___x_4517_; 
v___x_4515_ = 86;
v_c_4516_ = lean_string_utf8_get_fast(v_fst_4510_, v_snd_4511_);
v___x_4517_ = lean_uint32_dec_eq(v_c_4516_, v___x_4515_);
if (v___x_4517_ == 0)
{
lean_object* v___x_4518_; 
v___x_4518_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__6___closed__1));
v_snd_4502_ = v_snd_4511_;
v_pos_4503_ = v_pos_4509_;
v_err_4504_ = v___x_4518_;
goto v___jp_4501_;
}
else
{
lean_object* v___x_4520_; uint8_t v_isShared_4521_; uint8_t v_isSharedCheck_4534_; 
lean_inc(v_fst_4510_);
v_isSharedCheck_4534_ = !lean_is_exclusive(v_pos_4509_);
if (v_isSharedCheck_4534_ == 0)
{
lean_object* v_unused_4535_; lean_object* v_unused_4536_; 
v_unused_4535_ = lean_ctor_get(v_pos_4509_, 1);
lean_dec(v_unused_4535_);
v_unused_4536_ = lean_ctor_get(v_pos_4509_, 0);
lean_dec(v_unused_4536_);
v___x_4520_ = v_pos_4509_;
v_isShared_4521_ = v_isSharedCheck_4534_;
goto v_resetjp_4519_;
}
else
{
lean_dec(v_pos_4509_);
v___x_4520_ = lean_box(0);
v_isShared_4521_ = v_isSharedCheck_4534_;
goto v_resetjp_4519_;
}
v_resetjp_4519_:
{
lean_object* v___x_4522_; lean_object* v_it_x27_4524_; 
v___x_4522_ = lean_string_utf8_next_fast(v_fst_4510_, v_snd_4511_);
if (v_isShared_4521_ == 0)
{
lean_ctor_set(v___x_4520_, 1, v___x_4522_);
v_it_x27_4524_ = v___x_4520_;
goto v_reusejp_4523_;
}
else
{
lean_object* v_reuseFailAlloc_4533_; 
v_reuseFailAlloc_4533_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4533_, 0, v_fst_4510_);
lean_ctor_set(v_reuseFailAlloc_4533_, 1, v___x_4522_);
v_it_x27_4524_ = v_reuseFailAlloc_4533_;
goto v_reusejp_4523_;
}
v_reusejp_4523_:
{
lean_object* v___x_4525_; lean_object* v___x_4526_; 
v___x_4525_ = ((lean_object*)(l_Std_Time_parseModifier___closed__12));
v___x_4526_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__6(v___x_4525_, v_it_x27_4524_);
if (lean_obj_tag(v___x_4526_) == 0)
{
lean_object* v_pos_4527_; lean_object* v_res_4528_; lean_object* v___x_4529_; 
v_pos_4527_ = lean_ctor_get(v___x_4526_, 0);
lean_inc(v_pos_4527_);
v_res_4528_ = lean_ctor_get(v___x_4526_, 1);
lean_inc(v_res_4528_);
lean_dec_ref_known(v___x_4526_, 2);
v___x_4529_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseZoneId(v_res_4528_, v_pos_4527_);
if (lean_obj_tag(v___x_4529_) == 0)
{
lean_dec(v_snd_4511_);
return v___x_4529_;
}
else
{
lean_object* v_pos_4530_; 
v_pos_4530_ = lean_ctor_get(v___x_4529_, 0);
lean_inc(v_pos_4530_);
v_snd_4470_ = v_snd_4511_;
v___y_4471_ = v___x_4529_;
v_pos_4472_ = v_pos_4530_;
goto v___jp_4469_;
}
}
else
{
lean_object* v_pos_4531_; lean_object* v_err_4532_; 
v_pos_4531_ = lean_ctor_get(v___x_4526_, 0);
lean_inc(v_pos_4531_);
v_err_4532_ = lean_ctor_get(v___x_4526_, 1);
lean_inc(v_err_4532_);
lean_dec_ref_known(v___x_4526_, 2);
v_snd_4502_ = v_snd_4511_;
v_pos_4503_ = v_pos_4531_;
v_err_4504_ = v_err_4532_;
goto v___jp_4501_;
}
}
}
}
}
else
{
lean_object* v___x_4537_; 
v___x_4537_ = lean_box(0);
v_snd_4502_ = v_snd_4511_;
v_pos_4503_ = v_pos_4509_;
v_err_4504_ = v___x_4537_;
goto v___jp_4501_;
}
}
}
v___jp_4538_:
{
lean_object* v___x_4542_; 
lean_inc_ref(v_pos_4540_);
v___x_4542_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4542_, 0, v_pos_4540_);
lean_ctor_set(v___x_4542_, 1, v_err_4541_);
v_snd_4507_ = v_snd_4539_;
v___y_4508_ = v___x_4542_;
v_pos_4509_ = v_pos_4540_;
goto v___jp_4506_;
}
v___jp_4544_:
{
lean_object* v_fst_4548_; lean_object* v_snd_4549_; uint8_t v_decide_4550_; 
v_fst_4548_ = lean_ctor_get(v_pos_4547_, 0);
v_snd_4549_ = lean_ctor_get(v_pos_4547_, 1);
lean_inc(v_snd_4549_);
v_decide_4550_ = lean_nat_dec_eq(v_snd_4545_, v_snd_4549_);
lean_dec(v_snd_4545_);
if (v_decide_4550_ == 0)
{
lean_dec(v_snd_4549_);
lean_dec_ref(v_pos_4547_);
return v___y_4546_;
}
else
{
lean_object* v___x_4551_; uint8_t v_decide_4552_; 
lean_dec_ref(v___y_4546_);
v___x_4551_ = lean_string_utf8_byte_size(v_fst_4548_);
v_decide_4552_ = lean_nat_dec_eq(v_snd_4549_, v___x_4551_);
if (v_decide_4552_ == 0)
{
uint32_t v___x_4553_; uint32_t v_c_4554_; uint8_t v___x_4555_; 
v___x_4553_ = 78;
v_c_4554_ = lean_string_utf8_get_fast(v_fst_4548_, v_snd_4549_);
v___x_4555_ = lean_uint32_dec_eq(v_c_4554_, v___x_4553_);
if (v___x_4555_ == 0)
{
lean_object* v___x_4556_; 
v___x_4556_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__7___closed__1));
v_snd_4539_ = v_snd_4549_;
v_pos_4540_ = v_pos_4547_;
v_err_4541_ = v___x_4556_;
goto v___jp_4538_;
}
else
{
lean_object* v___x_4558_; uint8_t v_isShared_4559_; uint8_t v_isSharedCheck_4571_; 
lean_inc(v_fst_4548_);
v_isSharedCheck_4571_ = !lean_is_exclusive(v_pos_4547_);
if (v_isSharedCheck_4571_ == 0)
{
lean_object* v_unused_4572_; lean_object* v_unused_4573_; 
v_unused_4572_ = lean_ctor_get(v_pos_4547_, 1);
lean_dec(v_unused_4572_);
v_unused_4573_ = lean_ctor_get(v_pos_4547_, 0);
lean_dec(v_unused_4573_);
v___x_4558_ = v_pos_4547_;
v_isShared_4559_ = v_isSharedCheck_4571_;
goto v_resetjp_4557_;
}
else
{
lean_dec(v_pos_4547_);
v___x_4558_ = lean_box(0);
v_isShared_4559_ = v_isSharedCheck_4571_;
goto v_resetjp_4557_;
}
v_resetjp_4557_:
{
lean_object* v___x_4560_; lean_object* v_it_x27_4562_; 
v___x_4560_ = lean_string_utf8_next_fast(v_fst_4548_, v_snd_4549_);
if (v_isShared_4559_ == 0)
{
lean_ctor_set(v___x_4558_, 1, v___x_4560_);
v_it_x27_4562_ = v___x_4558_;
goto v_reusejp_4561_;
}
else
{
lean_object* v_reuseFailAlloc_4570_; 
v_reuseFailAlloc_4570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4570_, 0, v_fst_4548_);
lean_ctor_set(v_reuseFailAlloc_4570_, 1, v___x_4560_);
v_it_x27_4562_ = v_reuseFailAlloc_4570_;
goto v_reusejp_4561_;
}
v_reusejp_4561_:
{
lean_object* v___x_4563_; lean_object* v___x_4564_; 
v___x_4563_ = ((lean_object*)(l_Std_Time_parseModifier___closed__14));
v___x_4564_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__7(v___x_4563_, v_it_x27_4562_);
if (lean_obj_tag(v___x_4564_) == 0)
{
lean_object* v_pos_4565_; lean_object* v_res_4566_; lean_object* v___x_4567_; 
lean_dec(v_snd_4549_);
v_pos_4565_ = lean_ctor_get(v___x_4564_, 0);
lean_inc(v_pos_4565_);
v_res_4566_ = lean_ctor_get(v___x_4564_, 1);
lean_inc(v_res_4566_);
lean_dec_ref_known(v___x_4564_, 2);
v___x_4567_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseNumber(v___f_4543_, v_res_4566_, v_pos_4565_);
lean_dec(v_res_4566_);
return v___x_4567_;
}
else
{
lean_object* v_pos_4568_; lean_object* v_err_4569_; 
v_pos_4568_ = lean_ctor_get(v___x_4564_, 0);
lean_inc(v_pos_4568_);
v_err_4569_ = lean_ctor_get(v___x_4564_, 1);
lean_inc(v_err_4569_);
lean_dec_ref_known(v___x_4564_, 2);
v_snd_4539_ = v_snd_4549_;
v_pos_4540_ = v_pos_4568_;
v_err_4541_ = v_err_4569_;
goto v___jp_4538_;
}
}
}
}
}
else
{
lean_object* v___x_4574_; 
v___x_4574_ = lean_box(0);
v_snd_4539_ = v_snd_4549_;
v_pos_4540_ = v_pos_4547_;
v_err_4541_ = v___x_4574_;
goto v___jp_4538_;
}
}
}
v___jp_4575_:
{
lean_object* v___x_4579_; 
lean_inc_ref(v_pos_4577_);
v___x_4579_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4579_, 0, v_pos_4577_);
lean_ctor_set(v___x_4579_, 1, v_err_4578_);
v_snd_4545_ = v_snd_4576_;
v___y_4546_ = v___x_4579_;
v_pos_4547_ = v_pos_4577_;
goto v___jp_4544_;
}
v___jp_4581_:
{
lean_object* v_fst_4585_; lean_object* v_snd_4586_; uint8_t v_decide_4587_; 
v_fst_4585_ = lean_ctor_get(v_pos_4584_, 0);
v_snd_4586_ = lean_ctor_get(v_pos_4584_, 1);
lean_inc(v_snd_4586_);
v_decide_4587_ = lean_nat_dec_eq(v_snd_4582_, v_snd_4586_);
lean_dec(v_snd_4582_);
if (v_decide_4587_ == 0)
{
lean_dec(v_snd_4586_);
lean_dec_ref(v_pos_4584_);
return v___y_4583_;
}
else
{
lean_object* v___x_4588_; uint8_t v_decide_4589_; 
lean_dec_ref(v___y_4583_);
v___x_4588_ = lean_string_utf8_byte_size(v_fst_4585_);
v_decide_4589_ = lean_nat_dec_eq(v_snd_4586_, v___x_4588_);
if (v_decide_4589_ == 0)
{
uint32_t v___x_4590_; uint32_t v_c_4591_; uint8_t v___x_4592_; 
v___x_4590_ = 110;
v_c_4591_ = lean_string_utf8_get_fast(v_fst_4585_, v_snd_4586_);
v___x_4592_ = lean_uint32_dec_eq(v_c_4591_, v___x_4590_);
if (v___x_4592_ == 0)
{
lean_object* v___x_4593_; 
v___x_4593_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__8___closed__1));
v_snd_4576_ = v_snd_4586_;
v_pos_4577_ = v_pos_4584_;
v_err_4578_ = v___x_4593_;
goto v___jp_4575_;
}
else
{
lean_object* v___x_4595_; uint8_t v_isShared_4596_; uint8_t v_isSharedCheck_4608_; 
lean_inc(v_fst_4585_);
v_isSharedCheck_4608_ = !lean_is_exclusive(v_pos_4584_);
if (v_isSharedCheck_4608_ == 0)
{
lean_object* v_unused_4609_; lean_object* v_unused_4610_; 
v_unused_4609_ = lean_ctor_get(v_pos_4584_, 1);
lean_dec(v_unused_4609_);
v_unused_4610_ = lean_ctor_get(v_pos_4584_, 0);
lean_dec(v_unused_4610_);
v___x_4595_ = v_pos_4584_;
v_isShared_4596_ = v_isSharedCheck_4608_;
goto v_resetjp_4594_;
}
else
{
lean_dec(v_pos_4584_);
v___x_4595_ = lean_box(0);
v_isShared_4596_ = v_isSharedCheck_4608_;
goto v_resetjp_4594_;
}
v_resetjp_4594_:
{
lean_object* v___x_4597_; lean_object* v_it_x27_4599_; 
v___x_4597_ = lean_string_utf8_next_fast(v_fst_4585_, v_snd_4586_);
if (v_isShared_4596_ == 0)
{
lean_ctor_set(v___x_4595_, 1, v___x_4597_);
v_it_x27_4599_ = v___x_4595_;
goto v_reusejp_4598_;
}
else
{
lean_object* v_reuseFailAlloc_4607_; 
v_reuseFailAlloc_4607_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4607_, 0, v_fst_4585_);
lean_ctor_set(v_reuseFailAlloc_4607_, 1, v___x_4597_);
v_it_x27_4599_ = v_reuseFailAlloc_4607_;
goto v_reusejp_4598_;
}
v_reusejp_4598_:
{
lean_object* v___x_4600_; lean_object* v___x_4601_; 
v___x_4600_ = ((lean_object*)(l_Std_Time_parseModifier___closed__16));
v___x_4601_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__8(v___x_4600_, v_it_x27_4599_);
if (lean_obj_tag(v___x_4601_) == 0)
{
lean_object* v_pos_4602_; lean_object* v_res_4603_; lean_object* v___x_4604_; 
lean_dec(v_snd_4586_);
v_pos_4602_ = lean_ctor_get(v___x_4601_, 0);
lean_inc(v_pos_4602_);
v_res_4603_ = lean_ctor_get(v___x_4601_, 1);
lean_inc(v_res_4603_);
lean_dec_ref_known(v___x_4601_, 2);
v___x_4604_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseNumber(v___f_4580_, v_res_4603_, v_pos_4602_);
lean_dec(v_res_4603_);
return v___x_4604_;
}
else
{
lean_object* v_pos_4605_; lean_object* v_err_4606_; 
v_pos_4605_ = lean_ctor_get(v___x_4601_, 0);
lean_inc(v_pos_4605_);
v_err_4606_ = lean_ctor_get(v___x_4601_, 1);
lean_inc(v_err_4606_);
lean_dec_ref_known(v___x_4601_, 2);
v_snd_4576_ = v_snd_4586_;
v_pos_4577_ = v_pos_4605_;
v_err_4578_ = v_err_4606_;
goto v___jp_4575_;
}
}
}
}
}
else
{
lean_object* v___x_4611_; 
v___x_4611_ = lean_box(0);
v_snd_4576_ = v_snd_4586_;
v_pos_4577_ = v_pos_4584_;
v_err_4578_ = v___x_4611_;
goto v___jp_4575_;
}
}
}
v___jp_4612_:
{
lean_object* v___x_4616_; 
lean_inc_ref(v_pos_4614_);
v___x_4616_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4616_, 0, v_pos_4614_);
lean_ctor_set(v___x_4616_, 1, v_err_4615_);
v_snd_4582_ = v_snd_4613_;
v___y_4583_ = v___x_4616_;
v_pos_4584_ = v_pos_4614_;
goto v___jp_4581_;
}
v___jp_4618_:
{
lean_object* v_fst_4622_; lean_object* v_snd_4623_; uint8_t v_decide_4624_; 
v_fst_4622_ = lean_ctor_get(v_pos_4621_, 0);
v_snd_4623_ = lean_ctor_get(v_pos_4621_, 1);
lean_inc(v_snd_4623_);
v_decide_4624_ = lean_nat_dec_eq(v_snd_4619_, v_snd_4623_);
lean_dec(v_snd_4619_);
if (v_decide_4624_ == 0)
{
lean_dec(v_snd_4623_);
lean_dec_ref(v_pos_4621_);
return v___y_4620_;
}
else
{
lean_object* v___x_4625_; uint8_t v_decide_4626_; 
lean_dec_ref(v___y_4620_);
v___x_4625_ = lean_string_utf8_byte_size(v_fst_4622_);
v_decide_4626_ = lean_nat_dec_eq(v_snd_4623_, v___x_4625_);
if (v_decide_4626_ == 0)
{
uint32_t v___x_4627_; uint32_t v_c_4628_; uint8_t v___x_4629_; 
v___x_4627_ = 65;
v_c_4628_ = lean_string_utf8_get_fast(v_fst_4622_, v_snd_4623_);
v___x_4629_ = lean_uint32_dec_eq(v_c_4628_, v___x_4627_);
if (v___x_4629_ == 0)
{
lean_object* v___x_4630_; 
v___x_4630_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__9___closed__1));
v_snd_4613_ = v_snd_4623_;
v_pos_4614_ = v_pos_4621_;
v_err_4615_ = v___x_4630_;
goto v___jp_4612_;
}
else
{
lean_object* v___x_4632_; uint8_t v_isShared_4633_; uint8_t v_isSharedCheck_4645_; 
lean_inc(v_fst_4622_);
v_isSharedCheck_4645_ = !lean_is_exclusive(v_pos_4621_);
if (v_isSharedCheck_4645_ == 0)
{
lean_object* v_unused_4646_; lean_object* v_unused_4647_; 
v_unused_4646_ = lean_ctor_get(v_pos_4621_, 1);
lean_dec(v_unused_4646_);
v_unused_4647_ = lean_ctor_get(v_pos_4621_, 0);
lean_dec(v_unused_4647_);
v___x_4632_ = v_pos_4621_;
v_isShared_4633_ = v_isSharedCheck_4645_;
goto v_resetjp_4631_;
}
else
{
lean_dec(v_pos_4621_);
v___x_4632_ = lean_box(0);
v_isShared_4633_ = v_isSharedCheck_4645_;
goto v_resetjp_4631_;
}
v_resetjp_4631_:
{
lean_object* v___x_4634_; lean_object* v_it_x27_4636_; 
v___x_4634_ = lean_string_utf8_next_fast(v_fst_4622_, v_snd_4623_);
if (v_isShared_4633_ == 0)
{
lean_ctor_set(v___x_4632_, 1, v___x_4634_);
v_it_x27_4636_ = v___x_4632_;
goto v_reusejp_4635_;
}
else
{
lean_object* v_reuseFailAlloc_4644_; 
v_reuseFailAlloc_4644_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4644_, 0, v_fst_4622_);
lean_ctor_set(v_reuseFailAlloc_4644_, 1, v___x_4634_);
v_it_x27_4636_ = v_reuseFailAlloc_4644_;
goto v_reusejp_4635_;
}
v_reusejp_4635_:
{
lean_object* v___x_4637_; lean_object* v___x_4638_; 
v___x_4637_ = ((lean_object*)(l_Std_Time_parseModifier___closed__18));
v___x_4638_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__9(v___x_4637_, v_it_x27_4636_);
if (lean_obj_tag(v___x_4638_) == 0)
{
lean_object* v_pos_4639_; lean_object* v_res_4640_; lean_object* v___x_4641_; 
lean_dec(v_snd_4623_);
v_pos_4639_ = lean_ctor_get(v___x_4638_, 0);
lean_inc(v_pos_4639_);
v_res_4640_ = lean_ctor_get(v___x_4638_, 1);
lean_inc(v_res_4640_);
lean_dec_ref_known(v___x_4638_, 2);
v___x_4641_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseNumber(v___f_4617_, v_res_4640_, v_pos_4639_);
lean_dec(v_res_4640_);
return v___x_4641_;
}
else
{
lean_object* v_pos_4642_; lean_object* v_err_4643_; 
v_pos_4642_ = lean_ctor_get(v___x_4638_, 0);
lean_inc(v_pos_4642_);
v_err_4643_ = lean_ctor_get(v___x_4638_, 1);
lean_inc(v_err_4643_);
lean_dec_ref_known(v___x_4638_, 2);
v_snd_4613_ = v_snd_4623_;
v_pos_4614_ = v_pos_4642_;
v_err_4615_ = v_err_4643_;
goto v___jp_4612_;
}
}
}
}
}
else
{
lean_object* v___x_4648_; 
v___x_4648_ = lean_box(0);
v_snd_4613_ = v_snd_4623_;
v_pos_4614_ = v_pos_4621_;
v_err_4615_ = v___x_4648_;
goto v___jp_4612_;
}
}
}
v___jp_4649_:
{
lean_object* v___x_4653_; 
lean_inc_ref(v_pos_4651_);
v___x_4653_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4653_, 0, v_pos_4651_);
lean_ctor_set(v___x_4653_, 1, v_err_4652_);
v_snd_4619_ = v_snd_4650_;
v___y_4620_ = v___x_4653_;
v_pos_4621_ = v_pos_4651_;
goto v___jp_4618_;
}
v___jp_4655_:
{
lean_object* v_fst_4659_; lean_object* v_snd_4660_; uint8_t v_decide_4661_; 
v_fst_4659_ = lean_ctor_get(v_pos_4658_, 0);
v_snd_4660_ = lean_ctor_get(v_pos_4658_, 1);
lean_inc(v_snd_4660_);
v_decide_4661_ = lean_nat_dec_eq(v_snd_4656_, v_snd_4660_);
lean_dec(v_snd_4656_);
if (v_decide_4661_ == 0)
{
lean_dec(v_snd_4660_);
lean_dec_ref(v_pos_4658_);
return v___y_4657_;
}
else
{
lean_object* v___x_4662_; uint8_t v_decide_4663_; 
lean_dec_ref(v___y_4657_);
v___x_4662_ = lean_string_utf8_byte_size(v_fst_4659_);
v_decide_4663_ = lean_nat_dec_eq(v_snd_4660_, v___x_4662_);
if (v_decide_4663_ == 0)
{
uint32_t v___x_4664_; uint32_t v_c_4665_; uint8_t v___x_4666_; 
v___x_4664_ = 83;
v_c_4665_ = lean_string_utf8_get_fast(v_fst_4659_, v_snd_4660_);
v___x_4666_ = lean_uint32_dec_eq(v_c_4665_, v___x_4664_);
if (v___x_4666_ == 0)
{
lean_object* v___x_4667_; 
v___x_4667_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__10___closed__1));
v_snd_4650_ = v_snd_4660_;
v_pos_4651_ = v_pos_4658_;
v_err_4652_ = v___x_4667_;
goto v___jp_4649_;
}
else
{
lean_object* v___x_4669_; uint8_t v_isShared_4670_; uint8_t v_isSharedCheck_4683_; 
lean_inc(v_fst_4659_);
v_isSharedCheck_4683_ = !lean_is_exclusive(v_pos_4658_);
if (v_isSharedCheck_4683_ == 0)
{
lean_object* v_unused_4684_; lean_object* v_unused_4685_; 
v_unused_4684_ = lean_ctor_get(v_pos_4658_, 1);
lean_dec(v_unused_4684_);
v_unused_4685_ = lean_ctor_get(v_pos_4658_, 0);
lean_dec(v_unused_4685_);
v___x_4669_ = v_pos_4658_;
v_isShared_4670_ = v_isSharedCheck_4683_;
goto v_resetjp_4668_;
}
else
{
lean_dec(v_pos_4658_);
v___x_4669_ = lean_box(0);
v_isShared_4670_ = v_isSharedCheck_4683_;
goto v_resetjp_4668_;
}
v_resetjp_4668_:
{
lean_object* v___x_4671_; lean_object* v_it_x27_4673_; 
v___x_4671_ = lean_string_utf8_next_fast(v_fst_4659_, v_snd_4660_);
if (v_isShared_4670_ == 0)
{
lean_ctor_set(v___x_4669_, 1, v___x_4671_);
v_it_x27_4673_ = v___x_4669_;
goto v_reusejp_4672_;
}
else
{
lean_object* v_reuseFailAlloc_4682_; 
v_reuseFailAlloc_4682_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4682_, 0, v_fst_4659_);
lean_ctor_set(v_reuseFailAlloc_4682_, 1, v___x_4671_);
v_it_x27_4673_ = v_reuseFailAlloc_4682_;
goto v_reusejp_4672_;
}
v_reusejp_4672_:
{
lean_object* v___x_4674_; lean_object* v___x_4675_; 
v___x_4674_ = ((lean_object*)(l_Std_Time_parseModifier___closed__20));
v___x_4675_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__10(v___x_4674_, v_it_x27_4673_);
if (lean_obj_tag(v___x_4675_) == 0)
{
lean_object* v_pos_4676_; lean_object* v_res_4677_; lean_object* v___x_4678_; 
v_pos_4676_ = lean_ctor_get(v___x_4675_, 0);
lean_inc(v_pos_4676_);
v_res_4677_ = lean_ctor_get(v___x_4675_, 1);
lean_inc(v_res_4677_);
lean_dec_ref_known(v___x_4675_, 2);
v___x_4678_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseFraction(v___f_4654_, v_res_4677_, v_pos_4676_);
if (lean_obj_tag(v___x_4678_) == 0)
{
lean_dec(v_snd_4660_);
return v___x_4678_;
}
else
{
lean_object* v_pos_4679_; 
v_pos_4679_ = lean_ctor_get(v___x_4678_, 0);
lean_inc(v_pos_4679_);
v_snd_4619_ = v_snd_4660_;
v___y_4620_ = v___x_4678_;
v_pos_4621_ = v_pos_4679_;
goto v___jp_4618_;
}
}
else
{
lean_object* v_pos_4680_; lean_object* v_err_4681_; 
v_pos_4680_ = lean_ctor_get(v___x_4675_, 0);
lean_inc(v_pos_4680_);
v_err_4681_ = lean_ctor_get(v___x_4675_, 1);
lean_inc(v_err_4681_);
lean_dec_ref_known(v___x_4675_, 2);
v_snd_4650_ = v_snd_4660_;
v_pos_4651_ = v_pos_4680_;
v_err_4652_ = v_err_4681_;
goto v___jp_4649_;
}
}
}
}
}
else
{
lean_object* v___x_4686_; 
v___x_4686_ = lean_box(0);
v_snd_4650_ = v_snd_4660_;
v_pos_4651_ = v_pos_4658_;
v_err_4652_ = v___x_4686_;
goto v___jp_4649_;
}
}
}
v___jp_4687_:
{
lean_object* v___x_4691_; 
lean_inc_ref(v_pos_4689_);
v___x_4691_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4691_, 0, v_pos_4689_);
lean_ctor_set(v___x_4691_, 1, v_err_4690_);
v_snd_4656_ = v_snd_4688_;
v___y_4657_ = v___x_4691_;
v_pos_4658_ = v_pos_4689_;
goto v___jp_4655_;
}
v___jp_4693_:
{
lean_object* v_fst_4698_; lean_object* v_snd_4699_; uint8_t v_decide_4700_; 
v_fst_4698_ = lean_ctor_get(v_pos_4697_, 0);
v_snd_4699_ = lean_ctor_get(v_pos_4697_, 1);
lean_inc(v_snd_4699_);
v_decide_4700_ = lean_nat_dec_eq(v_snd_4695_, v_snd_4699_);
lean_dec(v_snd_4695_);
if (v_decide_4700_ == 0)
{
lean_dec(v_snd_4699_);
lean_dec_ref(v_pos_4697_);
lean_dec_ref(v___y_4694_);
return v___y_4696_;
}
else
{
lean_object* v___x_4701_; uint8_t v_decide_4702_; 
lean_dec_ref(v___y_4696_);
v___x_4701_ = lean_string_utf8_byte_size(v_fst_4698_);
v_decide_4702_ = lean_nat_dec_eq(v_snd_4699_, v___x_4701_);
if (v_decide_4702_ == 0)
{
uint32_t v___x_4703_; uint32_t v_c_4704_; uint8_t v___x_4705_; 
v___x_4703_ = 115;
v_c_4704_ = lean_string_utf8_get_fast(v_fst_4698_, v_snd_4699_);
v___x_4705_ = lean_uint32_dec_eq(v_c_4704_, v___x_4703_);
if (v___x_4705_ == 0)
{
lean_object* v___x_4706_; 
lean_dec_ref(v___y_4694_);
v___x_4706_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__11___closed__1));
v_snd_4688_ = v_snd_4699_;
v_pos_4689_ = v_pos_4697_;
v_err_4690_ = v___x_4706_;
goto v___jp_4687_;
}
else
{
lean_object* v___x_4708_; uint8_t v_isShared_4709_; uint8_t v_isSharedCheck_4722_; 
lean_inc(v_fst_4698_);
v_isSharedCheck_4722_ = !lean_is_exclusive(v_pos_4697_);
if (v_isSharedCheck_4722_ == 0)
{
lean_object* v_unused_4723_; lean_object* v_unused_4724_; 
v_unused_4723_ = lean_ctor_get(v_pos_4697_, 1);
lean_dec(v_unused_4723_);
v_unused_4724_ = lean_ctor_get(v_pos_4697_, 0);
lean_dec(v_unused_4724_);
v___x_4708_ = v_pos_4697_;
v_isShared_4709_ = v_isSharedCheck_4722_;
goto v_resetjp_4707_;
}
else
{
lean_dec(v_pos_4697_);
v___x_4708_ = lean_box(0);
v_isShared_4709_ = v_isSharedCheck_4722_;
goto v_resetjp_4707_;
}
v_resetjp_4707_:
{
lean_object* v___x_4710_; lean_object* v_it_x27_4712_; 
v___x_4710_ = lean_string_utf8_next_fast(v_fst_4698_, v_snd_4699_);
if (v_isShared_4709_ == 0)
{
lean_ctor_set(v___x_4708_, 1, v___x_4710_);
v_it_x27_4712_ = v___x_4708_;
goto v_reusejp_4711_;
}
else
{
lean_object* v_reuseFailAlloc_4721_; 
v_reuseFailAlloc_4721_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4721_, 0, v_fst_4698_);
lean_ctor_set(v_reuseFailAlloc_4721_, 1, v___x_4710_);
v_it_x27_4712_ = v_reuseFailAlloc_4721_;
goto v_reusejp_4711_;
}
v_reusejp_4711_:
{
lean_object* v___x_4713_; lean_object* v___x_4714_; 
v___x_4713_ = ((lean_object*)(l_Std_Time_parseModifier___closed__22));
v___x_4714_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__11(v___x_4713_, v_it_x27_4712_);
if (lean_obj_tag(v___x_4714_) == 0)
{
lean_object* v_pos_4715_; lean_object* v_res_4716_; lean_object* v___x_4717_; 
v_pos_4715_ = lean_ctor_get(v___x_4714_, 0);
lean_inc(v_pos_4715_);
v_res_4716_ = lean_ctor_get(v___x_4714_, 1);
lean_inc(v_res_4716_);
lean_dec_ref_known(v___x_4714_, 2);
v___x_4717_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg(v___f_4692_, v___y_4694_, v_res_4716_, v_pos_4715_);
if (lean_obj_tag(v___x_4717_) == 0)
{
lean_dec(v_snd_4699_);
return v___x_4717_;
}
else
{
lean_object* v_pos_4718_; 
v_pos_4718_ = lean_ctor_get(v___x_4717_, 0);
lean_inc(v_pos_4718_);
v_snd_4656_ = v_snd_4699_;
v___y_4657_ = v___x_4717_;
v_pos_4658_ = v_pos_4718_;
goto v___jp_4655_;
}
}
else
{
lean_object* v_pos_4719_; lean_object* v_err_4720_; 
lean_dec_ref(v___y_4694_);
v_pos_4719_ = lean_ctor_get(v___x_4714_, 0);
lean_inc(v_pos_4719_);
v_err_4720_ = lean_ctor_get(v___x_4714_, 1);
lean_inc(v_err_4720_);
lean_dec_ref_known(v___x_4714_, 2);
v_snd_4688_ = v_snd_4699_;
v_pos_4689_ = v_pos_4719_;
v_err_4690_ = v_err_4720_;
goto v___jp_4687_;
}
}
}
}
}
else
{
lean_object* v___x_4725_; 
lean_dec_ref(v___y_4694_);
v___x_4725_ = lean_box(0);
v_snd_4688_ = v_snd_4699_;
v_pos_4689_ = v_pos_4697_;
v_err_4690_ = v___x_4725_;
goto v___jp_4687_;
}
}
}
v___jp_4726_:
{
lean_object* v___x_4731_; 
lean_inc_ref(v_pos_4729_);
v___x_4731_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4731_, 0, v_pos_4729_);
lean_ctor_set(v___x_4731_, 1, v_err_4730_);
v___y_4694_ = v___y_4727_;
v_snd_4695_ = v_snd_4728_;
v___y_4696_ = v___x_4731_;
v_pos_4697_ = v_pos_4729_;
goto v___jp_4693_;
}
v___jp_4733_:
{
lean_object* v_fst_4738_; lean_object* v_snd_4739_; uint8_t v_decide_4740_; 
v_fst_4738_ = lean_ctor_get(v_pos_4737_, 0);
v_snd_4739_ = lean_ctor_get(v_pos_4737_, 1);
lean_inc(v_snd_4739_);
v_decide_4740_ = lean_nat_dec_eq(v_snd_4734_, v_snd_4739_);
lean_dec(v_snd_4734_);
if (v_decide_4740_ == 0)
{
lean_dec(v_snd_4739_);
lean_dec_ref(v_pos_4737_);
lean_dec_ref(v___y_4735_);
return v___y_4736_;
}
else
{
lean_object* v___x_4741_; uint8_t v_decide_4742_; 
lean_dec_ref(v___y_4736_);
v___x_4741_ = lean_string_utf8_byte_size(v_fst_4738_);
v_decide_4742_ = lean_nat_dec_eq(v_snd_4739_, v___x_4741_);
if (v_decide_4742_ == 0)
{
uint32_t v___x_4743_; uint32_t v_c_4744_; uint8_t v___x_4745_; 
v___x_4743_ = 109;
v_c_4744_ = lean_string_utf8_get_fast(v_fst_4738_, v_snd_4739_);
v___x_4745_ = lean_uint32_dec_eq(v_c_4744_, v___x_4743_);
if (v___x_4745_ == 0)
{
lean_object* v___x_4746_; 
v___x_4746_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__12___closed__1));
v___y_4727_ = v___y_4735_;
v_snd_4728_ = v_snd_4739_;
v_pos_4729_ = v_pos_4737_;
v_err_4730_ = v___x_4746_;
goto v___jp_4726_;
}
else
{
lean_object* v___x_4748_; uint8_t v_isShared_4749_; uint8_t v_isSharedCheck_4762_; 
lean_inc(v_fst_4738_);
v_isSharedCheck_4762_ = !lean_is_exclusive(v_pos_4737_);
if (v_isSharedCheck_4762_ == 0)
{
lean_object* v_unused_4763_; lean_object* v_unused_4764_; 
v_unused_4763_ = lean_ctor_get(v_pos_4737_, 1);
lean_dec(v_unused_4763_);
v_unused_4764_ = lean_ctor_get(v_pos_4737_, 0);
lean_dec(v_unused_4764_);
v___x_4748_ = v_pos_4737_;
v_isShared_4749_ = v_isSharedCheck_4762_;
goto v_resetjp_4747_;
}
else
{
lean_dec(v_pos_4737_);
v___x_4748_ = lean_box(0);
v_isShared_4749_ = v_isSharedCheck_4762_;
goto v_resetjp_4747_;
}
v_resetjp_4747_:
{
lean_object* v___x_4750_; lean_object* v_it_x27_4752_; 
v___x_4750_ = lean_string_utf8_next_fast(v_fst_4738_, v_snd_4739_);
if (v_isShared_4749_ == 0)
{
lean_ctor_set(v___x_4748_, 1, v___x_4750_);
v_it_x27_4752_ = v___x_4748_;
goto v_reusejp_4751_;
}
else
{
lean_object* v_reuseFailAlloc_4761_; 
v_reuseFailAlloc_4761_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4761_, 0, v_fst_4738_);
lean_ctor_set(v_reuseFailAlloc_4761_, 1, v___x_4750_);
v_it_x27_4752_ = v_reuseFailAlloc_4761_;
goto v_reusejp_4751_;
}
v_reusejp_4751_:
{
lean_object* v___x_4753_; lean_object* v___x_4754_; 
v___x_4753_ = ((lean_object*)(l_Std_Time_parseModifier___closed__24));
v___x_4754_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__12(v___x_4753_, v_it_x27_4752_);
if (lean_obj_tag(v___x_4754_) == 0)
{
lean_object* v_pos_4755_; lean_object* v_res_4756_; lean_object* v___x_4757_; 
v_pos_4755_ = lean_ctor_get(v___x_4754_, 0);
lean_inc(v_pos_4755_);
v_res_4756_ = lean_ctor_get(v___x_4754_, 1);
lean_inc(v_res_4756_);
lean_dec_ref_known(v___x_4754_, 2);
lean_inc_ref(v___y_4735_);
v___x_4757_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg(v___f_4732_, v___y_4735_, v_res_4756_, v_pos_4755_);
if (lean_obj_tag(v___x_4757_) == 0)
{
lean_dec(v_snd_4739_);
lean_dec_ref(v___y_4735_);
return v___x_4757_;
}
else
{
lean_object* v_pos_4758_; 
v_pos_4758_ = lean_ctor_get(v___x_4757_, 0);
lean_inc(v_pos_4758_);
v___y_4694_ = v___y_4735_;
v_snd_4695_ = v_snd_4739_;
v___y_4696_ = v___x_4757_;
v_pos_4697_ = v_pos_4758_;
goto v___jp_4693_;
}
}
else
{
lean_object* v_pos_4759_; lean_object* v_err_4760_; 
v_pos_4759_ = lean_ctor_get(v___x_4754_, 0);
lean_inc(v_pos_4759_);
v_err_4760_ = lean_ctor_get(v___x_4754_, 1);
lean_inc(v_err_4760_);
lean_dec_ref_known(v___x_4754_, 2);
v___y_4727_ = v___y_4735_;
v_snd_4728_ = v_snd_4739_;
v_pos_4729_ = v_pos_4759_;
v_err_4730_ = v_err_4760_;
goto v___jp_4726_;
}
}
}
}
}
else
{
lean_object* v___x_4765_; 
v___x_4765_ = lean_box(0);
v___y_4727_ = v___y_4735_;
v_snd_4728_ = v_snd_4739_;
v_pos_4729_ = v_pos_4737_;
v_err_4730_ = v___x_4765_;
goto v___jp_4726_;
}
}
}
v___jp_4766_:
{
lean_object* v___x_4771_; 
lean_inc_ref(v_pos_4769_);
v___x_4771_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4771_, 0, v_pos_4769_);
lean_ctor_set(v___x_4771_, 1, v_err_4770_);
v_snd_4734_ = v_snd_4767_;
v___y_4735_ = v___y_4768_;
v___y_4736_ = v___x_4771_;
v_pos_4737_ = v_pos_4769_;
goto v___jp_4733_;
}
v___jp_4773_:
{
lean_object* v_fst_4778_; lean_object* v_snd_4779_; uint8_t v_decide_4780_; 
v_fst_4778_ = lean_ctor_get(v_pos_4777_, 0);
v_snd_4779_ = lean_ctor_get(v_pos_4777_, 1);
lean_inc(v_snd_4779_);
v_decide_4780_ = lean_nat_dec_eq(v_snd_4775_, v_snd_4779_);
lean_dec(v_snd_4775_);
if (v_decide_4780_ == 0)
{
lean_dec(v_snd_4779_);
lean_dec_ref(v_pos_4777_);
lean_dec_ref(v___y_4774_);
return v___y_4776_;
}
else
{
lean_object* v___x_4781_; uint8_t v_decide_4782_; 
lean_dec_ref(v___y_4776_);
v___x_4781_ = lean_string_utf8_byte_size(v_fst_4778_);
v_decide_4782_ = lean_nat_dec_eq(v_snd_4779_, v___x_4781_);
if (v_decide_4782_ == 0)
{
uint32_t v___x_4783_; uint32_t v_c_4784_; uint8_t v___x_4785_; 
v___x_4783_ = 72;
v_c_4784_ = lean_string_utf8_get_fast(v_fst_4778_, v_snd_4779_);
v___x_4785_ = lean_uint32_dec_eq(v_c_4784_, v___x_4783_);
if (v___x_4785_ == 0)
{
lean_object* v___x_4786_; 
v___x_4786_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__13___closed__1));
v_snd_4767_ = v_snd_4779_;
v___y_4768_ = v___y_4774_;
v_pos_4769_ = v_pos_4777_;
v_err_4770_ = v___x_4786_;
goto v___jp_4766_;
}
else
{
lean_object* v___x_4788_; uint8_t v_isShared_4789_; uint8_t v_isSharedCheck_4802_; 
lean_inc(v_fst_4778_);
v_isSharedCheck_4802_ = !lean_is_exclusive(v_pos_4777_);
if (v_isSharedCheck_4802_ == 0)
{
lean_object* v_unused_4803_; lean_object* v_unused_4804_; 
v_unused_4803_ = lean_ctor_get(v_pos_4777_, 1);
lean_dec(v_unused_4803_);
v_unused_4804_ = lean_ctor_get(v_pos_4777_, 0);
lean_dec(v_unused_4804_);
v___x_4788_ = v_pos_4777_;
v_isShared_4789_ = v_isSharedCheck_4802_;
goto v_resetjp_4787_;
}
else
{
lean_dec(v_pos_4777_);
v___x_4788_ = lean_box(0);
v_isShared_4789_ = v_isSharedCheck_4802_;
goto v_resetjp_4787_;
}
v_resetjp_4787_:
{
lean_object* v___x_4790_; lean_object* v_it_x27_4792_; 
v___x_4790_ = lean_string_utf8_next_fast(v_fst_4778_, v_snd_4779_);
if (v_isShared_4789_ == 0)
{
lean_ctor_set(v___x_4788_, 1, v___x_4790_);
v_it_x27_4792_ = v___x_4788_;
goto v_reusejp_4791_;
}
else
{
lean_object* v_reuseFailAlloc_4801_; 
v_reuseFailAlloc_4801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4801_, 0, v_fst_4778_);
lean_ctor_set(v_reuseFailAlloc_4801_, 1, v___x_4790_);
v_it_x27_4792_ = v_reuseFailAlloc_4801_;
goto v_reusejp_4791_;
}
v_reusejp_4791_:
{
lean_object* v___x_4793_; lean_object* v___x_4794_; 
v___x_4793_ = ((lean_object*)(l_Std_Time_parseModifier___closed__26));
v___x_4794_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__13(v___x_4793_, v_it_x27_4792_);
if (lean_obj_tag(v___x_4794_) == 0)
{
lean_object* v_pos_4795_; lean_object* v_res_4796_; lean_object* v___x_4797_; 
v_pos_4795_ = lean_ctor_get(v___x_4794_, 0);
lean_inc(v_pos_4795_);
v_res_4796_ = lean_ctor_get(v___x_4794_, 1);
lean_inc(v_res_4796_);
lean_dec_ref_known(v___x_4794_, 2);
lean_inc_ref(v___y_4774_);
v___x_4797_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg(v___f_4772_, v___y_4774_, v_res_4796_, v_pos_4795_);
if (lean_obj_tag(v___x_4797_) == 0)
{
lean_dec(v_snd_4779_);
lean_dec_ref(v___y_4774_);
return v___x_4797_;
}
else
{
lean_object* v_pos_4798_; 
v_pos_4798_ = lean_ctor_get(v___x_4797_, 0);
lean_inc(v_pos_4798_);
v_snd_4734_ = v_snd_4779_;
v___y_4735_ = v___y_4774_;
v___y_4736_ = v___x_4797_;
v_pos_4737_ = v_pos_4798_;
goto v___jp_4733_;
}
}
else
{
lean_object* v_pos_4799_; lean_object* v_err_4800_; 
v_pos_4799_ = lean_ctor_get(v___x_4794_, 0);
lean_inc(v_pos_4799_);
v_err_4800_ = lean_ctor_get(v___x_4794_, 1);
lean_inc(v_err_4800_);
lean_dec_ref_known(v___x_4794_, 2);
v_snd_4767_ = v_snd_4779_;
v___y_4768_ = v___y_4774_;
v_pos_4769_ = v_pos_4799_;
v_err_4770_ = v_err_4800_;
goto v___jp_4766_;
}
}
}
}
}
else
{
lean_object* v___x_4805_; 
v___x_4805_ = lean_box(0);
v_snd_4767_ = v_snd_4779_;
v___y_4768_ = v___y_4774_;
v_pos_4769_ = v_pos_4777_;
v_err_4770_ = v___x_4805_;
goto v___jp_4766_;
}
}
}
v___jp_4806_:
{
lean_object* v___x_4811_; 
lean_inc_ref(v_pos_4809_);
v___x_4811_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4811_, 0, v_pos_4809_);
lean_ctor_set(v___x_4811_, 1, v_err_4810_);
v___y_4774_ = v___y_4807_;
v_snd_4775_ = v_snd_4808_;
v___y_4776_ = v___x_4811_;
v_pos_4777_ = v_pos_4809_;
goto v___jp_4773_;
}
v___jp_4813_:
{
lean_object* v_fst_4818_; lean_object* v_snd_4819_; uint8_t v_decide_4820_; 
v_fst_4818_ = lean_ctor_get(v_pos_4817_, 0);
v_snd_4819_ = lean_ctor_get(v_pos_4817_, 1);
lean_inc(v_snd_4819_);
v_decide_4820_ = lean_nat_dec_eq(v_snd_4815_, v_snd_4819_);
lean_dec(v_snd_4815_);
if (v_decide_4820_ == 0)
{
lean_dec(v_snd_4819_);
lean_dec_ref(v_pos_4817_);
lean_dec_ref(v___y_4814_);
return v___y_4816_;
}
else
{
lean_object* v___x_4821_; uint8_t v_decide_4822_; 
lean_dec_ref(v___y_4816_);
v___x_4821_ = lean_string_utf8_byte_size(v_fst_4818_);
v_decide_4822_ = lean_nat_dec_eq(v_snd_4819_, v___x_4821_);
if (v_decide_4822_ == 0)
{
uint32_t v___x_4823_; uint32_t v_c_4824_; uint8_t v___x_4825_; 
v___x_4823_ = 107;
v_c_4824_ = lean_string_utf8_get_fast(v_fst_4818_, v_snd_4819_);
v___x_4825_ = lean_uint32_dec_eq(v_c_4824_, v___x_4823_);
if (v___x_4825_ == 0)
{
lean_object* v___x_4826_; 
v___x_4826_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__14___closed__1));
v___y_4807_ = v___y_4814_;
v_snd_4808_ = v_snd_4819_;
v_pos_4809_ = v_pos_4817_;
v_err_4810_ = v___x_4826_;
goto v___jp_4806_;
}
else
{
lean_object* v___x_4828_; uint8_t v_isShared_4829_; uint8_t v_isSharedCheck_4842_; 
lean_inc(v_fst_4818_);
v_isSharedCheck_4842_ = !lean_is_exclusive(v_pos_4817_);
if (v_isSharedCheck_4842_ == 0)
{
lean_object* v_unused_4843_; lean_object* v_unused_4844_; 
v_unused_4843_ = lean_ctor_get(v_pos_4817_, 1);
lean_dec(v_unused_4843_);
v_unused_4844_ = lean_ctor_get(v_pos_4817_, 0);
lean_dec(v_unused_4844_);
v___x_4828_ = v_pos_4817_;
v_isShared_4829_ = v_isSharedCheck_4842_;
goto v_resetjp_4827_;
}
else
{
lean_dec(v_pos_4817_);
v___x_4828_ = lean_box(0);
v_isShared_4829_ = v_isSharedCheck_4842_;
goto v_resetjp_4827_;
}
v_resetjp_4827_:
{
lean_object* v___x_4830_; lean_object* v_it_x27_4832_; 
v___x_4830_ = lean_string_utf8_next_fast(v_fst_4818_, v_snd_4819_);
if (v_isShared_4829_ == 0)
{
lean_ctor_set(v___x_4828_, 1, v___x_4830_);
v_it_x27_4832_ = v___x_4828_;
goto v_reusejp_4831_;
}
else
{
lean_object* v_reuseFailAlloc_4841_; 
v_reuseFailAlloc_4841_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4841_, 0, v_fst_4818_);
lean_ctor_set(v_reuseFailAlloc_4841_, 1, v___x_4830_);
v_it_x27_4832_ = v_reuseFailAlloc_4841_;
goto v_reusejp_4831_;
}
v_reusejp_4831_:
{
lean_object* v___x_4833_; lean_object* v___x_4834_; 
v___x_4833_ = ((lean_object*)(l_Std_Time_parseModifier___closed__28));
v___x_4834_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__14(v___x_4833_, v_it_x27_4832_);
if (lean_obj_tag(v___x_4834_) == 0)
{
lean_object* v_pos_4835_; lean_object* v_res_4836_; lean_object* v___x_4837_; 
v_pos_4835_ = lean_ctor_get(v___x_4834_, 0);
lean_inc(v_pos_4835_);
v_res_4836_ = lean_ctor_get(v___x_4834_, 1);
lean_inc(v_res_4836_);
lean_dec_ref_known(v___x_4834_, 2);
lean_inc_ref(v___y_4814_);
v___x_4837_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg(v___f_4812_, v___y_4814_, v_res_4836_, v_pos_4835_);
if (lean_obj_tag(v___x_4837_) == 0)
{
lean_dec(v_snd_4819_);
lean_dec_ref(v___y_4814_);
return v___x_4837_;
}
else
{
lean_object* v_pos_4838_; 
v_pos_4838_ = lean_ctor_get(v___x_4837_, 0);
lean_inc(v_pos_4838_);
v___y_4774_ = v___y_4814_;
v_snd_4775_ = v_snd_4819_;
v___y_4776_ = v___x_4837_;
v_pos_4777_ = v_pos_4838_;
goto v___jp_4773_;
}
}
else
{
lean_object* v_pos_4839_; lean_object* v_err_4840_; 
v_pos_4839_ = lean_ctor_get(v___x_4834_, 0);
lean_inc(v_pos_4839_);
v_err_4840_ = lean_ctor_get(v___x_4834_, 1);
lean_inc(v_err_4840_);
lean_dec_ref_known(v___x_4834_, 2);
v___y_4807_ = v___y_4814_;
v_snd_4808_ = v_snd_4819_;
v_pos_4809_ = v_pos_4839_;
v_err_4810_ = v_err_4840_;
goto v___jp_4806_;
}
}
}
}
}
else
{
lean_object* v___x_4845_; 
v___x_4845_ = lean_box(0);
v___y_4807_ = v___y_4814_;
v_snd_4808_ = v_snd_4819_;
v_pos_4809_ = v_pos_4817_;
v_err_4810_ = v___x_4845_;
goto v___jp_4806_;
}
}
}
v___jp_4846_:
{
lean_object* v___x_4851_; 
lean_inc_ref(v_pos_4849_);
v___x_4851_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4851_, 0, v_pos_4849_);
lean_ctor_set(v___x_4851_, 1, v_err_4850_);
v___y_4814_ = v___y_4847_;
v_snd_4815_ = v_snd_4848_;
v___y_4816_ = v___x_4851_;
v_pos_4817_ = v_pos_4849_;
goto v___jp_4813_;
}
v___jp_4853_:
{
lean_object* v_fst_4858_; lean_object* v_snd_4859_; uint8_t v_decide_4860_; 
v_fst_4858_ = lean_ctor_get(v_pos_4857_, 0);
v_snd_4859_ = lean_ctor_get(v_pos_4857_, 1);
lean_inc(v_snd_4859_);
v_decide_4860_ = lean_nat_dec_eq(v_snd_4855_, v_snd_4859_);
lean_dec(v_snd_4855_);
if (v_decide_4860_ == 0)
{
lean_dec(v_snd_4859_);
lean_dec_ref(v_pos_4857_);
lean_dec_ref(v___y_4854_);
return v___y_4856_;
}
else
{
lean_object* v___x_4861_; uint8_t v_decide_4862_; 
lean_dec_ref(v___y_4856_);
v___x_4861_ = lean_string_utf8_byte_size(v_fst_4858_);
v_decide_4862_ = lean_nat_dec_eq(v_snd_4859_, v___x_4861_);
if (v_decide_4862_ == 0)
{
uint32_t v___x_4863_; uint32_t v_c_4864_; uint8_t v___x_4865_; 
v___x_4863_ = 75;
v_c_4864_ = lean_string_utf8_get_fast(v_fst_4858_, v_snd_4859_);
v___x_4865_ = lean_uint32_dec_eq(v_c_4864_, v___x_4863_);
if (v___x_4865_ == 0)
{
lean_object* v___x_4866_; 
v___x_4866_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__15___closed__1));
v___y_4847_ = v___y_4854_;
v_snd_4848_ = v_snd_4859_;
v_pos_4849_ = v_pos_4857_;
v_err_4850_ = v___x_4866_;
goto v___jp_4846_;
}
else
{
lean_object* v___x_4868_; uint8_t v_isShared_4869_; uint8_t v_isSharedCheck_4882_; 
lean_inc(v_fst_4858_);
v_isSharedCheck_4882_ = !lean_is_exclusive(v_pos_4857_);
if (v_isSharedCheck_4882_ == 0)
{
lean_object* v_unused_4883_; lean_object* v_unused_4884_; 
v_unused_4883_ = lean_ctor_get(v_pos_4857_, 1);
lean_dec(v_unused_4883_);
v_unused_4884_ = lean_ctor_get(v_pos_4857_, 0);
lean_dec(v_unused_4884_);
v___x_4868_ = v_pos_4857_;
v_isShared_4869_ = v_isSharedCheck_4882_;
goto v_resetjp_4867_;
}
else
{
lean_dec(v_pos_4857_);
v___x_4868_ = lean_box(0);
v_isShared_4869_ = v_isSharedCheck_4882_;
goto v_resetjp_4867_;
}
v_resetjp_4867_:
{
lean_object* v___x_4870_; lean_object* v_it_x27_4872_; 
v___x_4870_ = lean_string_utf8_next_fast(v_fst_4858_, v_snd_4859_);
if (v_isShared_4869_ == 0)
{
lean_ctor_set(v___x_4868_, 1, v___x_4870_);
v_it_x27_4872_ = v___x_4868_;
goto v_reusejp_4871_;
}
else
{
lean_object* v_reuseFailAlloc_4881_; 
v_reuseFailAlloc_4881_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4881_, 0, v_fst_4858_);
lean_ctor_set(v_reuseFailAlloc_4881_, 1, v___x_4870_);
v_it_x27_4872_ = v_reuseFailAlloc_4881_;
goto v_reusejp_4871_;
}
v_reusejp_4871_:
{
lean_object* v___x_4873_; lean_object* v___x_4874_; 
v___x_4873_ = ((lean_object*)(l_Std_Time_parseModifier___closed__30));
v___x_4874_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__15(v___x_4873_, v_it_x27_4872_);
if (lean_obj_tag(v___x_4874_) == 0)
{
lean_object* v_pos_4875_; lean_object* v_res_4876_; lean_object* v___x_4877_; 
v_pos_4875_ = lean_ctor_get(v___x_4874_, 0);
lean_inc(v_pos_4875_);
v_res_4876_ = lean_ctor_get(v___x_4874_, 1);
lean_inc(v_res_4876_);
lean_dec_ref_known(v___x_4874_, 2);
lean_inc_ref(v___y_4854_);
v___x_4877_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg(v___f_4852_, v___y_4854_, v_res_4876_, v_pos_4875_);
if (lean_obj_tag(v___x_4877_) == 0)
{
lean_dec(v_snd_4859_);
lean_dec_ref(v___y_4854_);
return v___x_4877_;
}
else
{
lean_object* v_pos_4878_; 
v_pos_4878_ = lean_ctor_get(v___x_4877_, 0);
lean_inc(v_pos_4878_);
v___y_4814_ = v___y_4854_;
v_snd_4815_ = v_snd_4859_;
v___y_4816_ = v___x_4877_;
v_pos_4817_ = v_pos_4878_;
goto v___jp_4813_;
}
}
else
{
lean_object* v_pos_4879_; lean_object* v_err_4880_; 
v_pos_4879_ = lean_ctor_get(v___x_4874_, 0);
lean_inc(v_pos_4879_);
v_err_4880_ = lean_ctor_get(v___x_4874_, 1);
lean_inc(v_err_4880_);
lean_dec_ref_known(v___x_4874_, 2);
v___y_4847_ = v___y_4854_;
v_snd_4848_ = v_snd_4859_;
v_pos_4849_ = v_pos_4879_;
v_err_4850_ = v_err_4880_;
goto v___jp_4846_;
}
}
}
}
}
else
{
lean_object* v___x_4885_; 
v___x_4885_ = lean_box(0);
v___y_4847_ = v___y_4854_;
v_snd_4848_ = v_snd_4859_;
v_pos_4849_ = v_pos_4857_;
v_err_4850_ = v___x_4885_;
goto v___jp_4846_;
}
}
}
v___jp_4886_:
{
lean_object* v___x_4891_; 
lean_inc_ref(v_pos_4889_);
v___x_4891_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4891_, 0, v_pos_4889_);
lean_ctor_set(v___x_4891_, 1, v_err_4890_);
v___y_4854_ = v___y_4887_;
v_snd_4855_ = v_snd_4888_;
v___y_4856_ = v___x_4891_;
v_pos_4857_ = v_pos_4889_;
goto v___jp_4853_;
}
v___jp_4893_:
{
lean_object* v_fst_4898_; lean_object* v_snd_4899_; uint8_t v_decide_4900_; 
v_fst_4898_ = lean_ctor_get(v_pos_4897_, 0);
v_snd_4899_ = lean_ctor_get(v_pos_4897_, 1);
lean_inc(v_snd_4899_);
v_decide_4900_ = lean_nat_dec_eq(v_snd_4895_, v_snd_4899_);
lean_dec(v_snd_4895_);
if (v_decide_4900_ == 0)
{
lean_dec(v_snd_4899_);
lean_dec_ref(v_pos_4897_);
lean_dec_ref(v___y_4894_);
return v___y_4896_;
}
else
{
lean_object* v___x_4901_; uint8_t v_decide_4902_; 
lean_dec_ref(v___y_4896_);
v___x_4901_ = lean_string_utf8_byte_size(v_fst_4898_);
v_decide_4902_ = lean_nat_dec_eq(v_snd_4899_, v___x_4901_);
if (v_decide_4902_ == 0)
{
uint32_t v___x_4903_; uint32_t v_c_4904_; uint8_t v___x_4905_; 
v___x_4903_ = 104;
v_c_4904_ = lean_string_utf8_get_fast(v_fst_4898_, v_snd_4899_);
v___x_4905_ = lean_uint32_dec_eq(v_c_4904_, v___x_4903_);
if (v___x_4905_ == 0)
{
lean_object* v___x_4906_; 
v___x_4906_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__16___closed__1));
v___y_4887_ = v___y_4894_;
v_snd_4888_ = v_snd_4899_;
v_pos_4889_ = v_pos_4897_;
v_err_4890_ = v___x_4906_;
goto v___jp_4886_;
}
else
{
lean_object* v___x_4908_; uint8_t v_isShared_4909_; uint8_t v_isSharedCheck_4922_; 
lean_inc(v_fst_4898_);
v_isSharedCheck_4922_ = !lean_is_exclusive(v_pos_4897_);
if (v_isSharedCheck_4922_ == 0)
{
lean_object* v_unused_4923_; lean_object* v_unused_4924_; 
v_unused_4923_ = lean_ctor_get(v_pos_4897_, 1);
lean_dec(v_unused_4923_);
v_unused_4924_ = lean_ctor_get(v_pos_4897_, 0);
lean_dec(v_unused_4924_);
v___x_4908_ = v_pos_4897_;
v_isShared_4909_ = v_isSharedCheck_4922_;
goto v_resetjp_4907_;
}
else
{
lean_dec(v_pos_4897_);
v___x_4908_ = lean_box(0);
v_isShared_4909_ = v_isSharedCheck_4922_;
goto v_resetjp_4907_;
}
v_resetjp_4907_:
{
lean_object* v___x_4910_; lean_object* v_it_x27_4912_; 
v___x_4910_ = lean_string_utf8_next_fast(v_fst_4898_, v_snd_4899_);
if (v_isShared_4909_ == 0)
{
lean_ctor_set(v___x_4908_, 1, v___x_4910_);
v_it_x27_4912_ = v___x_4908_;
goto v_reusejp_4911_;
}
else
{
lean_object* v_reuseFailAlloc_4921_; 
v_reuseFailAlloc_4921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4921_, 0, v_fst_4898_);
lean_ctor_set(v_reuseFailAlloc_4921_, 1, v___x_4910_);
v_it_x27_4912_ = v_reuseFailAlloc_4921_;
goto v_reusejp_4911_;
}
v_reusejp_4911_:
{
lean_object* v___x_4913_; lean_object* v___x_4914_; 
v___x_4913_ = ((lean_object*)(l_Std_Time_parseModifier___closed__32));
v___x_4914_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__16(v___x_4913_, v_it_x27_4912_);
if (lean_obj_tag(v___x_4914_) == 0)
{
lean_object* v_pos_4915_; lean_object* v_res_4916_; lean_object* v___x_4917_; 
v_pos_4915_ = lean_ctor_get(v___x_4914_, 0);
lean_inc(v_pos_4915_);
v_res_4916_ = lean_ctor_get(v___x_4914_, 1);
lean_inc(v_res_4916_);
lean_dec_ref_known(v___x_4914_, 2);
lean_inc_ref(v___y_4894_);
v___x_4917_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg(v___f_4892_, v___y_4894_, v_res_4916_, v_pos_4915_);
if (lean_obj_tag(v___x_4917_) == 0)
{
lean_dec(v_snd_4899_);
lean_dec_ref(v___y_4894_);
return v___x_4917_;
}
else
{
lean_object* v_pos_4918_; 
v_pos_4918_ = lean_ctor_get(v___x_4917_, 0);
lean_inc(v_pos_4918_);
v___y_4854_ = v___y_4894_;
v_snd_4855_ = v_snd_4899_;
v___y_4856_ = v___x_4917_;
v_pos_4857_ = v_pos_4918_;
goto v___jp_4853_;
}
}
else
{
lean_object* v_pos_4919_; lean_object* v_err_4920_; 
v_pos_4919_ = lean_ctor_get(v___x_4914_, 0);
lean_inc(v_pos_4919_);
v_err_4920_ = lean_ctor_get(v___x_4914_, 1);
lean_inc(v_err_4920_);
lean_dec_ref_known(v___x_4914_, 2);
v___y_4887_ = v___y_4894_;
v_snd_4888_ = v_snd_4899_;
v_pos_4889_ = v_pos_4919_;
v_err_4890_ = v_err_4920_;
goto v___jp_4886_;
}
}
}
}
}
else
{
lean_object* v___x_4925_; 
v___x_4925_ = lean_box(0);
v___y_4887_ = v___y_4894_;
v_snd_4888_ = v_snd_4899_;
v_pos_4889_ = v_pos_4897_;
v_err_4890_ = v___x_4925_;
goto v___jp_4886_;
}
}
}
v___jp_4926_:
{
lean_object* v___x_4931_; 
lean_inc_ref(v_pos_4929_);
v___x_4931_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4931_, 0, v_pos_4929_);
lean_ctor_set(v___x_4931_, 1, v_err_4930_);
v___y_4894_ = v___y_4927_;
v_snd_4895_ = v_snd_4928_;
v___y_4896_ = v___x_4931_;
v_pos_4897_ = v_pos_4929_;
goto v___jp_4893_;
}
v___jp_4932_:
{
lean_object* v_fst_4937_; lean_object* v_snd_4938_; uint8_t v_decide_4939_; 
v_fst_4937_ = lean_ctor_get(v_pos_4936_, 0);
v_snd_4938_ = lean_ctor_get(v_pos_4936_, 1);
lean_inc(v_snd_4938_);
v_decide_4939_ = lean_nat_dec_eq(v_snd_4934_, v_snd_4938_);
lean_dec(v_snd_4934_);
if (v_decide_4939_ == 0)
{
lean_dec(v_snd_4938_);
lean_dec_ref(v_pos_4936_);
lean_dec_ref(v___y_4933_);
return v___y_4935_;
}
else
{
lean_object* v___x_4940_; uint8_t v_decide_4941_; 
lean_dec_ref(v___y_4935_);
v___x_4940_ = lean_string_utf8_byte_size(v_fst_4937_);
v_decide_4941_ = lean_nat_dec_eq(v_snd_4938_, v___x_4940_);
if (v_decide_4941_ == 0)
{
uint32_t v___x_4942_; uint32_t v_c_4943_; uint8_t v___x_4944_; 
v___x_4942_ = 66;
v_c_4943_ = lean_string_utf8_get_fast(v_fst_4937_, v_snd_4938_);
v___x_4944_ = lean_uint32_dec_eq(v_c_4943_, v___x_4942_);
if (v___x_4944_ == 0)
{
lean_object* v___x_4945_; 
v___x_4945_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__17___closed__1));
v___y_4927_ = v___y_4933_;
v_snd_4928_ = v_snd_4938_;
v_pos_4929_ = v_pos_4936_;
v_err_4930_ = v___x_4945_;
goto v___jp_4926_;
}
else
{
lean_object* v___x_4947_; uint8_t v_isShared_4948_; uint8_t v_isSharedCheck_4961_; 
lean_inc(v_fst_4937_);
v_isSharedCheck_4961_ = !lean_is_exclusive(v_pos_4936_);
if (v_isSharedCheck_4961_ == 0)
{
lean_object* v_unused_4962_; lean_object* v_unused_4963_; 
v_unused_4962_ = lean_ctor_get(v_pos_4936_, 1);
lean_dec(v_unused_4962_);
v_unused_4963_ = lean_ctor_get(v_pos_4936_, 0);
lean_dec(v_unused_4963_);
v___x_4947_ = v_pos_4936_;
v_isShared_4948_ = v_isSharedCheck_4961_;
goto v_resetjp_4946_;
}
else
{
lean_dec(v_pos_4936_);
v___x_4947_ = lean_box(0);
v_isShared_4948_ = v_isSharedCheck_4961_;
goto v_resetjp_4946_;
}
v_resetjp_4946_:
{
lean_object* v___x_4949_; lean_object* v_it_x27_4951_; 
v___x_4949_ = lean_string_utf8_next_fast(v_fst_4937_, v_snd_4938_);
if (v_isShared_4948_ == 0)
{
lean_ctor_set(v___x_4947_, 1, v___x_4949_);
v_it_x27_4951_ = v___x_4947_;
goto v_reusejp_4950_;
}
else
{
lean_object* v_reuseFailAlloc_4960_; 
v_reuseFailAlloc_4960_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4960_, 0, v_fst_4937_);
lean_ctor_set(v_reuseFailAlloc_4960_, 1, v___x_4949_);
v_it_x27_4951_ = v_reuseFailAlloc_4960_;
goto v_reusejp_4950_;
}
v_reusejp_4950_:
{
lean_object* v___x_4952_; lean_object* v___x_4953_; 
v___x_4952_ = ((lean_object*)(l_Std_Time_parseModifier___closed__33));
v___x_4953_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__17(v___x_4952_, v_it_x27_4951_);
if (lean_obj_tag(v___x_4953_) == 0)
{
lean_object* v_pos_4954_; lean_object* v_res_4955_; lean_object* v___x_4956_; 
v_pos_4954_ = lean_ctor_get(v___x_4953_, 0);
lean_inc(v_pos_4954_);
v_res_4955_ = lean_ctor_get(v___x_4953_, 1);
lean_inc(v_res_4955_);
lean_dec_ref_known(v___x_4953_, 2);
v___x_4956_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseBPeriod(v_res_4955_, v_pos_4954_);
if (lean_obj_tag(v___x_4956_) == 0)
{
lean_dec(v_snd_4938_);
lean_dec_ref(v___y_4933_);
return v___x_4956_;
}
else
{
lean_object* v_pos_4957_; 
v_pos_4957_ = lean_ctor_get(v___x_4956_, 0);
lean_inc(v_pos_4957_);
v___y_4894_ = v___y_4933_;
v_snd_4895_ = v_snd_4938_;
v___y_4896_ = v___x_4956_;
v_pos_4897_ = v_pos_4957_;
goto v___jp_4893_;
}
}
else
{
lean_object* v_pos_4958_; lean_object* v_err_4959_; 
v_pos_4958_ = lean_ctor_get(v___x_4953_, 0);
lean_inc(v_pos_4958_);
v_err_4959_ = lean_ctor_get(v___x_4953_, 1);
lean_inc(v_err_4959_);
lean_dec_ref_known(v___x_4953_, 2);
v___y_4927_ = v___y_4933_;
v_snd_4928_ = v_snd_4938_;
v_pos_4929_ = v_pos_4958_;
v_err_4930_ = v_err_4959_;
goto v___jp_4926_;
}
}
}
}
}
else
{
lean_object* v___x_4964_; 
v___x_4964_ = lean_box(0);
v___y_4927_ = v___y_4933_;
v_snd_4928_ = v_snd_4938_;
v_pos_4929_ = v_pos_4936_;
v_err_4930_ = v___x_4964_;
goto v___jp_4926_;
}
}
}
v___jp_4965_:
{
lean_object* v___x_4970_; 
lean_inc_ref(v_pos_4968_);
v___x_4970_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4970_, 0, v_pos_4968_);
lean_ctor_set(v___x_4970_, 1, v_err_4969_);
v___y_4933_ = v___y_4966_;
v_snd_4934_ = v_snd_4967_;
v___y_4935_ = v___x_4970_;
v_pos_4936_ = v_pos_4968_;
goto v___jp_4932_;
}
v___jp_4971_:
{
lean_object* v_fst_4976_; lean_object* v_snd_4977_; uint8_t v_decide_4978_; 
v_fst_4976_ = lean_ctor_get(v_pos_4975_, 0);
v_snd_4977_ = lean_ctor_get(v_pos_4975_, 1);
lean_inc(v_snd_4977_);
v_decide_4978_ = lean_nat_dec_eq(v_snd_4973_, v_snd_4977_);
lean_dec(v_snd_4973_);
if (v_decide_4978_ == 0)
{
lean_dec(v_snd_4977_);
lean_dec_ref(v_pos_4975_);
lean_dec_ref(v___y_4972_);
return v___y_4974_;
}
else
{
lean_object* v___x_4979_; uint8_t v_decide_4980_; 
lean_dec_ref(v___y_4974_);
v___x_4979_ = lean_string_utf8_byte_size(v_fst_4976_);
v_decide_4980_ = lean_nat_dec_eq(v_snd_4977_, v___x_4979_);
if (v_decide_4980_ == 0)
{
uint32_t v___x_4981_; uint32_t v_c_4982_; uint8_t v___x_4983_; 
v___x_4981_ = 98;
v_c_4982_ = lean_string_utf8_get_fast(v_fst_4976_, v_snd_4977_);
v___x_4983_ = lean_uint32_dec_eq(v_c_4982_, v___x_4981_);
if (v___x_4983_ == 0)
{
lean_object* v___x_4984_; 
v___x_4984_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__18___closed__1));
v___y_4966_ = v___y_4972_;
v_snd_4967_ = v_snd_4977_;
v_pos_4968_ = v_pos_4975_;
v_err_4969_ = v___x_4984_;
goto v___jp_4965_;
}
else
{
lean_object* v___x_4986_; uint8_t v_isShared_4987_; uint8_t v_isSharedCheck_5000_; 
lean_inc(v_fst_4976_);
v_isSharedCheck_5000_ = !lean_is_exclusive(v_pos_4975_);
if (v_isSharedCheck_5000_ == 0)
{
lean_object* v_unused_5001_; lean_object* v_unused_5002_; 
v_unused_5001_ = lean_ctor_get(v_pos_4975_, 1);
lean_dec(v_unused_5001_);
v_unused_5002_ = lean_ctor_get(v_pos_4975_, 0);
lean_dec(v_unused_5002_);
v___x_4986_ = v_pos_4975_;
v_isShared_4987_ = v_isSharedCheck_5000_;
goto v_resetjp_4985_;
}
else
{
lean_dec(v_pos_4975_);
v___x_4986_ = lean_box(0);
v_isShared_4987_ = v_isSharedCheck_5000_;
goto v_resetjp_4985_;
}
v_resetjp_4985_:
{
lean_object* v___x_4988_; lean_object* v_it_x27_4990_; 
v___x_4988_ = lean_string_utf8_next_fast(v_fst_4976_, v_snd_4977_);
if (v_isShared_4987_ == 0)
{
lean_ctor_set(v___x_4986_, 1, v___x_4988_);
v_it_x27_4990_ = v___x_4986_;
goto v_reusejp_4989_;
}
else
{
lean_object* v_reuseFailAlloc_4999_; 
v_reuseFailAlloc_4999_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4999_, 0, v_fst_4976_);
lean_ctor_set(v_reuseFailAlloc_4999_, 1, v___x_4988_);
v_it_x27_4990_ = v_reuseFailAlloc_4999_;
goto v_reusejp_4989_;
}
v_reusejp_4989_:
{
lean_object* v___x_4991_; lean_object* v___x_4992_; 
v___x_4991_ = ((lean_object*)(l_Std_Time_parseModifier___closed__34));
v___x_4992_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__18(v___x_4991_, v_it_x27_4990_);
if (lean_obj_tag(v___x_4992_) == 0)
{
lean_object* v_pos_4993_; lean_object* v_res_4994_; lean_object* v___x_4995_; 
v_pos_4993_ = lean_ctor_get(v___x_4992_, 0);
lean_inc(v_pos_4993_);
v_res_4994_ = lean_ctor_get(v___x_4992_, 1);
lean_inc(v_res_4994_);
lean_dec_ref_known(v___x_4992_, 2);
v___x_4995_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseDayPeriod(v_res_4994_, v_pos_4993_);
if (lean_obj_tag(v___x_4995_) == 0)
{
lean_dec(v_snd_4977_);
lean_dec_ref(v___y_4972_);
return v___x_4995_;
}
else
{
lean_object* v_pos_4996_; 
v_pos_4996_ = lean_ctor_get(v___x_4995_, 0);
lean_inc(v_pos_4996_);
v___y_4933_ = v___y_4972_;
v_snd_4934_ = v_snd_4977_;
v___y_4935_ = v___x_4995_;
v_pos_4936_ = v_pos_4996_;
goto v___jp_4932_;
}
}
else
{
lean_object* v_pos_4997_; lean_object* v_err_4998_; 
v_pos_4997_ = lean_ctor_get(v___x_4992_, 0);
lean_inc(v_pos_4997_);
v_err_4998_ = lean_ctor_get(v___x_4992_, 1);
lean_inc(v_err_4998_);
lean_dec_ref_known(v___x_4992_, 2);
v___y_4966_ = v___y_4972_;
v_snd_4967_ = v_snd_4977_;
v_pos_4968_ = v_pos_4997_;
v_err_4969_ = v_err_4998_;
goto v___jp_4965_;
}
}
}
}
}
else
{
lean_object* v___x_5003_; 
v___x_5003_ = lean_box(0);
v___y_4966_ = v___y_4972_;
v_snd_4967_ = v_snd_4977_;
v_pos_4968_ = v_pos_4975_;
v_err_4969_ = v___x_5003_;
goto v___jp_4965_;
}
}
}
v___jp_5004_:
{
lean_object* v___x_5009_; 
lean_inc_ref(v_pos_5007_);
v___x_5009_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5009_, 0, v_pos_5007_);
lean_ctor_set(v___x_5009_, 1, v_err_5008_);
v___y_4972_ = v___y_5005_;
v_snd_4973_ = v_snd_5006_;
v___y_4974_ = v___x_5009_;
v_pos_4975_ = v_pos_5007_;
goto v___jp_4971_;
}
v___jp_5010_:
{
lean_object* v_fst_5015_; lean_object* v_snd_5016_; uint8_t v_decide_5017_; 
v_fst_5015_ = lean_ctor_get(v_pos_5014_, 0);
v_snd_5016_ = lean_ctor_get(v_pos_5014_, 1);
lean_inc(v_snd_5016_);
v_decide_5017_ = lean_nat_dec_eq(v_snd_5011_, v_snd_5016_);
lean_dec(v_snd_5011_);
if (v_decide_5017_ == 0)
{
lean_dec(v_snd_5016_);
lean_dec_ref(v_pos_5014_);
lean_dec_ref(v___y_5012_);
return v___y_5013_;
}
else
{
lean_object* v___x_5018_; uint8_t v_decide_5019_; 
lean_dec_ref(v___y_5013_);
v___x_5018_ = lean_string_utf8_byte_size(v_fst_5015_);
v_decide_5019_ = lean_nat_dec_eq(v_snd_5016_, v___x_5018_);
if (v_decide_5019_ == 0)
{
uint32_t v___x_5020_; uint32_t v_c_5021_; uint8_t v___x_5022_; 
v___x_5020_ = 97;
v_c_5021_ = lean_string_utf8_get_fast(v_fst_5015_, v_snd_5016_);
v___x_5022_ = lean_uint32_dec_eq(v_c_5021_, v___x_5020_);
if (v___x_5022_ == 0)
{
lean_object* v___x_5023_; 
v___x_5023_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__19___closed__1));
v___y_5005_ = v___y_5012_;
v_snd_5006_ = v_snd_5016_;
v_pos_5007_ = v_pos_5014_;
v_err_5008_ = v___x_5023_;
goto v___jp_5004_;
}
else
{
lean_object* v___x_5025_; uint8_t v_isShared_5026_; uint8_t v_isSharedCheck_5039_; 
lean_inc(v_fst_5015_);
v_isSharedCheck_5039_ = !lean_is_exclusive(v_pos_5014_);
if (v_isSharedCheck_5039_ == 0)
{
lean_object* v_unused_5040_; lean_object* v_unused_5041_; 
v_unused_5040_ = lean_ctor_get(v_pos_5014_, 1);
lean_dec(v_unused_5040_);
v_unused_5041_ = lean_ctor_get(v_pos_5014_, 0);
lean_dec(v_unused_5041_);
v___x_5025_ = v_pos_5014_;
v_isShared_5026_ = v_isSharedCheck_5039_;
goto v_resetjp_5024_;
}
else
{
lean_dec(v_pos_5014_);
v___x_5025_ = lean_box(0);
v_isShared_5026_ = v_isSharedCheck_5039_;
goto v_resetjp_5024_;
}
v_resetjp_5024_:
{
lean_object* v___x_5027_; lean_object* v_it_x27_5029_; 
v___x_5027_ = lean_string_utf8_next_fast(v_fst_5015_, v_snd_5016_);
if (v_isShared_5026_ == 0)
{
lean_ctor_set(v___x_5025_, 1, v___x_5027_);
v_it_x27_5029_ = v___x_5025_;
goto v_reusejp_5028_;
}
else
{
lean_object* v_reuseFailAlloc_5038_; 
v_reuseFailAlloc_5038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5038_, 0, v_fst_5015_);
lean_ctor_set(v_reuseFailAlloc_5038_, 1, v___x_5027_);
v_it_x27_5029_ = v_reuseFailAlloc_5038_;
goto v_reusejp_5028_;
}
v_reusejp_5028_:
{
lean_object* v___x_5030_; lean_object* v___x_5031_; 
v___x_5030_ = ((lean_object*)(l_Std_Time_parseModifier___closed__35));
v___x_5031_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__19(v___x_5030_, v_it_x27_5029_);
if (lean_obj_tag(v___x_5031_) == 0)
{
lean_object* v_pos_5032_; lean_object* v_res_5033_; lean_object* v___x_5034_; 
v_pos_5032_ = lean_ctor_get(v___x_5031_, 0);
lean_inc(v_pos_5032_);
v_res_5033_ = lean_ctor_get(v___x_5031_, 1);
lean_inc(v_res_5033_);
lean_dec_ref_known(v___x_5031_, 2);
v___x_5034_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseAMPM(v_res_5033_, v_pos_5032_);
if (lean_obj_tag(v___x_5034_) == 0)
{
lean_dec(v_snd_5016_);
lean_dec_ref(v___y_5012_);
return v___x_5034_;
}
else
{
lean_object* v_pos_5035_; 
v_pos_5035_ = lean_ctor_get(v___x_5034_, 0);
lean_inc(v_pos_5035_);
v___y_4972_ = v___y_5012_;
v_snd_4973_ = v_snd_5016_;
v___y_4974_ = v___x_5034_;
v_pos_4975_ = v_pos_5035_;
goto v___jp_4971_;
}
}
else
{
lean_object* v_pos_5036_; lean_object* v_err_5037_; 
v_pos_5036_ = lean_ctor_get(v___x_5031_, 0);
lean_inc(v_pos_5036_);
v_err_5037_ = lean_ctor_get(v___x_5031_, 1);
lean_inc(v_err_5037_);
lean_dec_ref_known(v___x_5031_, 2);
v___y_5005_ = v___y_5012_;
v_snd_5006_ = v_snd_5016_;
v_pos_5007_ = v_pos_5036_;
v_err_5008_ = v_err_5037_;
goto v___jp_5004_;
}
}
}
}
}
else
{
lean_object* v___x_5042_; 
v___x_5042_ = lean_box(0);
v___y_5005_ = v___y_5012_;
v_snd_5006_ = v_snd_5016_;
v_pos_5007_ = v_pos_5014_;
v_err_5008_ = v___x_5042_;
goto v___jp_5004_;
}
}
}
v___jp_5043_:
{
lean_object* v___x_5048_; 
lean_inc_ref(v_pos_5046_);
v___x_5048_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5048_, 0, v_pos_5046_);
lean_ctor_set(v___x_5048_, 1, v_err_5047_);
v_snd_5011_ = v_snd_5045_;
v___y_5012_ = v___y_5044_;
v___y_5013_ = v___x_5048_;
v_pos_5014_ = v_pos_5046_;
goto v___jp_5010_;
}
v___jp_5050_:
{
lean_object* v_fst_5056_; lean_object* v_snd_5057_; uint8_t v_decide_5058_; 
v_fst_5056_ = lean_ctor_get(v_pos_5055_, 0);
v_snd_5057_ = lean_ctor_get(v_pos_5055_, 1);
lean_inc(v_snd_5057_);
v_decide_5058_ = lean_nat_dec_eq(v_snd_5052_, v_snd_5057_);
lean_dec(v_snd_5052_);
if (v_decide_5058_ == 0)
{
lean_dec(v_snd_5057_);
lean_dec_ref(v_pos_5055_);
lean_dec_ref(v___y_5053_);
lean_dec_ref(v___y_5051_);
return v___y_5054_;
}
else
{
lean_object* v___x_5059_; uint8_t v_decide_5060_; 
lean_dec_ref(v___y_5054_);
v___x_5059_ = lean_string_utf8_byte_size(v_fst_5056_);
v_decide_5060_ = lean_nat_dec_eq(v_snd_5057_, v___x_5059_);
if (v_decide_5060_ == 0)
{
uint32_t v___x_5061_; uint32_t v_c_5062_; uint8_t v___x_5063_; 
v___x_5061_ = 70;
v_c_5062_ = lean_string_utf8_get_fast(v_fst_5056_, v_snd_5057_);
v___x_5063_ = lean_uint32_dec_eq(v_c_5062_, v___x_5061_);
if (v___x_5063_ == 0)
{
lean_object* v___x_5064_; 
lean_dec_ref(v___y_5053_);
v___x_5064_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__20___closed__1));
v___y_5044_ = v___y_5051_;
v_snd_5045_ = v_snd_5057_;
v_pos_5046_ = v_pos_5055_;
v_err_5047_ = v___x_5064_;
goto v___jp_5043_;
}
else
{
lean_object* v___x_5066_; uint8_t v_isShared_5067_; uint8_t v_isSharedCheck_5080_; 
lean_inc(v_fst_5056_);
v_isSharedCheck_5080_ = !lean_is_exclusive(v_pos_5055_);
if (v_isSharedCheck_5080_ == 0)
{
lean_object* v_unused_5081_; lean_object* v_unused_5082_; 
v_unused_5081_ = lean_ctor_get(v_pos_5055_, 1);
lean_dec(v_unused_5081_);
v_unused_5082_ = lean_ctor_get(v_pos_5055_, 0);
lean_dec(v_unused_5082_);
v___x_5066_ = v_pos_5055_;
v_isShared_5067_ = v_isSharedCheck_5080_;
goto v_resetjp_5065_;
}
else
{
lean_dec(v_pos_5055_);
v___x_5066_ = lean_box(0);
v_isShared_5067_ = v_isSharedCheck_5080_;
goto v_resetjp_5065_;
}
v_resetjp_5065_:
{
lean_object* v___x_5068_; lean_object* v_it_x27_5070_; 
v___x_5068_ = lean_string_utf8_next_fast(v_fst_5056_, v_snd_5057_);
if (v_isShared_5067_ == 0)
{
lean_ctor_set(v___x_5066_, 1, v___x_5068_);
v_it_x27_5070_ = v___x_5066_;
goto v_reusejp_5069_;
}
else
{
lean_object* v_reuseFailAlloc_5079_; 
v_reuseFailAlloc_5079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5079_, 0, v_fst_5056_);
lean_ctor_set(v_reuseFailAlloc_5079_, 1, v___x_5068_);
v_it_x27_5070_ = v_reuseFailAlloc_5079_;
goto v_reusejp_5069_;
}
v_reusejp_5069_:
{
lean_object* v___x_5071_; lean_object* v___x_5072_; 
v___x_5071_ = ((lean_object*)(l_Std_Time_parseModifier___closed__37));
v___x_5072_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__20(v___x_5071_, v_it_x27_5070_);
if (lean_obj_tag(v___x_5072_) == 0)
{
lean_object* v_pos_5073_; lean_object* v_res_5074_; lean_object* v___x_5075_; 
v_pos_5073_ = lean_ctor_get(v___x_5072_, 0);
lean_inc(v_pos_5073_);
v_res_5074_ = lean_ctor_get(v___x_5072_, 1);
lean_inc(v_res_5074_);
lean_dec_ref_known(v___x_5072_, 2);
v___x_5075_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg(v___f_5049_, v___y_5053_, v_res_5074_, v_pos_5073_);
if (lean_obj_tag(v___x_5075_) == 0)
{
lean_dec(v_snd_5057_);
lean_dec_ref(v___y_5051_);
return v___x_5075_;
}
else
{
lean_object* v_pos_5076_; 
v_pos_5076_ = lean_ctor_get(v___x_5075_, 0);
lean_inc(v_pos_5076_);
v_snd_5011_ = v_snd_5057_;
v___y_5012_ = v___y_5051_;
v___y_5013_ = v___x_5075_;
v_pos_5014_ = v_pos_5076_;
goto v___jp_5010_;
}
}
else
{
lean_object* v_pos_5077_; lean_object* v_err_5078_; 
lean_dec_ref(v___y_5053_);
v_pos_5077_ = lean_ctor_get(v___x_5072_, 0);
lean_inc(v_pos_5077_);
v_err_5078_ = lean_ctor_get(v___x_5072_, 1);
lean_inc(v_err_5078_);
lean_dec_ref_known(v___x_5072_, 2);
v___y_5044_ = v___y_5051_;
v_snd_5045_ = v_snd_5057_;
v_pos_5046_ = v_pos_5077_;
v_err_5047_ = v_err_5078_;
goto v___jp_5043_;
}
}
}
}
}
else
{
lean_object* v___x_5083_; 
lean_dec_ref(v___y_5053_);
v___x_5083_ = lean_box(0);
v___y_5044_ = v___y_5051_;
v_snd_5045_ = v_snd_5057_;
v_pos_5046_ = v_pos_5055_;
v_err_5047_ = v___x_5083_;
goto v___jp_5043_;
}
}
}
v___jp_5084_:
{
lean_object* v___x_5090_; 
lean_inc_ref(v_pos_5088_);
v___x_5090_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5090_, 0, v_pos_5088_);
lean_ctor_set(v___x_5090_, 1, v_err_5089_);
v___y_5051_ = v___y_5085_;
v_snd_5052_ = v_snd_5086_;
v___y_5053_ = v___y_5087_;
v___y_5054_ = v___x_5090_;
v_pos_5055_ = v_pos_5088_;
goto v___jp_5050_;
}
v___jp_5092_:
{
lean_object* v_fst_5098_; lean_object* v_snd_5099_; uint8_t v_decide_5100_; 
v_fst_5098_ = lean_ctor_get(v_pos_5097_, 0);
v_snd_5099_ = lean_ctor_get(v_pos_5097_, 1);
lean_inc(v_snd_5099_);
v_decide_5100_ = lean_nat_dec_eq(v_snd_5093_, v_snd_5099_);
lean_dec(v_snd_5093_);
if (v_decide_5100_ == 0)
{
lean_dec(v_snd_5099_);
lean_dec_ref(v_pos_5097_);
lean_dec_ref(v___y_5095_);
lean_dec_ref(v___y_5094_);
return v___y_5096_;
}
else
{
lean_object* v___x_5101_; uint8_t v_decide_5102_; 
lean_dec_ref(v___y_5096_);
v___x_5101_ = lean_string_utf8_byte_size(v_fst_5098_);
v_decide_5102_ = lean_nat_dec_eq(v_snd_5099_, v___x_5101_);
if (v_decide_5102_ == 0)
{
uint32_t v___x_5103_; uint32_t v_c_5104_; uint8_t v___x_5105_; 
v___x_5103_ = 99;
v_c_5104_ = lean_string_utf8_get_fast(v_fst_5098_, v_snd_5099_);
v___x_5105_ = lean_uint32_dec_eq(v_c_5104_, v___x_5103_);
if (v___x_5105_ == 0)
{
lean_object* v___x_5106_; 
v___x_5106_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__21___closed__1));
v___y_5085_ = v___y_5094_;
v_snd_5086_ = v_snd_5099_;
v___y_5087_ = v___y_5095_;
v_pos_5088_ = v_pos_5097_;
v_err_5089_ = v___x_5106_;
goto v___jp_5084_;
}
else
{
lean_object* v___x_5108_; uint8_t v_isShared_5109_; uint8_t v_isSharedCheck_5122_; 
lean_inc(v_fst_5098_);
v_isSharedCheck_5122_ = !lean_is_exclusive(v_pos_5097_);
if (v_isSharedCheck_5122_ == 0)
{
lean_object* v_unused_5123_; lean_object* v_unused_5124_; 
v_unused_5123_ = lean_ctor_get(v_pos_5097_, 1);
lean_dec(v_unused_5123_);
v_unused_5124_ = lean_ctor_get(v_pos_5097_, 0);
lean_dec(v_unused_5124_);
v___x_5108_ = v_pos_5097_;
v_isShared_5109_ = v_isSharedCheck_5122_;
goto v_resetjp_5107_;
}
else
{
lean_dec(v_pos_5097_);
v___x_5108_ = lean_box(0);
v_isShared_5109_ = v_isSharedCheck_5122_;
goto v_resetjp_5107_;
}
v_resetjp_5107_:
{
lean_object* v___x_5110_; lean_object* v_it_x27_5112_; 
v___x_5110_ = lean_string_utf8_next_fast(v_fst_5098_, v_snd_5099_);
if (v_isShared_5109_ == 0)
{
lean_ctor_set(v___x_5108_, 1, v___x_5110_);
v_it_x27_5112_ = v___x_5108_;
goto v_reusejp_5111_;
}
else
{
lean_object* v_reuseFailAlloc_5121_; 
v_reuseFailAlloc_5121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5121_, 0, v_fst_5098_);
lean_ctor_set(v_reuseFailAlloc_5121_, 1, v___x_5110_);
v_it_x27_5112_ = v_reuseFailAlloc_5121_;
goto v_reusejp_5111_;
}
v_reusejp_5111_:
{
lean_object* v___x_5113_; lean_object* v___x_5114_; 
v___x_5113_ = ((lean_object*)(l_Std_Time_parseModifier___closed__39));
v___x_5114_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__21(v___x_5113_, v_it_x27_5112_);
if (lean_obj_tag(v___x_5114_) == 0)
{
lean_object* v_pos_5115_; lean_object* v_res_5116_; lean_object* v___x_5117_; 
v_pos_5115_ = lean_ctor_get(v___x_5114_, 0);
lean_inc(v_pos_5115_);
v_res_5116_ = lean_ctor_get(v___x_5114_, 1);
lean_inc(v_res_5116_);
lean_dec_ref_known(v___x_5114_, 2);
v___x_5117_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseStandaloneWeekdayNumberText(v___f_5091_, v_res_5116_, v_pos_5115_);
if (lean_obj_tag(v___x_5117_) == 0)
{
lean_dec(v_snd_5099_);
lean_dec_ref(v___y_5095_);
lean_dec_ref(v___y_5094_);
return v___x_5117_;
}
else
{
lean_object* v_pos_5118_; 
v_pos_5118_ = lean_ctor_get(v___x_5117_, 0);
lean_inc(v_pos_5118_);
v___y_5051_ = v___y_5094_;
v_snd_5052_ = v_snd_5099_;
v___y_5053_ = v___y_5095_;
v___y_5054_ = v___x_5117_;
v_pos_5055_ = v_pos_5118_;
goto v___jp_5050_;
}
}
else
{
lean_object* v_pos_5119_; lean_object* v_err_5120_; 
v_pos_5119_ = lean_ctor_get(v___x_5114_, 0);
lean_inc(v_pos_5119_);
v_err_5120_ = lean_ctor_get(v___x_5114_, 1);
lean_inc(v_err_5120_);
lean_dec_ref_known(v___x_5114_, 2);
v___y_5085_ = v___y_5094_;
v_snd_5086_ = v_snd_5099_;
v___y_5087_ = v___y_5095_;
v_pos_5088_ = v_pos_5119_;
v_err_5089_ = v_err_5120_;
goto v___jp_5084_;
}
}
}
}
}
else
{
lean_object* v___x_5125_; 
v___x_5125_ = lean_box(0);
v___y_5085_ = v___y_5094_;
v_snd_5086_ = v_snd_5099_;
v___y_5087_ = v___y_5095_;
v_pos_5088_ = v_pos_5097_;
v_err_5089_ = v___x_5125_;
goto v___jp_5084_;
}
}
}
v___jp_5126_:
{
lean_object* v___x_5132_; 
lean_inc_ref(v_pos_5130_);
v___x_5132_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5132_, 0, v_pos_5130_);
lean_ctor_set(v___x_5132_, 1, v_err_5131_);
v_snd_5093_ = v_snd_5127_;
v___y_5094_ = v___y_5128_;
v___y_5095_ = v___y_5129_;
v___y_5096_ = v___x_5132_;
v_pos_5097_ = v_pos_5130_;
goto v___jp_5092_;
}
v___jp_5134_:
{
lean_object* v_fst_5140_; lean_object* v_snd_5141_; uint8_t v_decide_5142_; 
v_fst_5140_ = lean_ctor_get(v_pos_5139_, 0);
v_snd_5141_ = lean_ctor_get(v_pos_5139_, 1);
lean_inc(v_snd_5141_);
v_decide_5142_ = lean_nat_dec_eq(v_snd_5136_, v_snd_5141_);
lean_dec(v_snd_5136_);
if (v_decide_5142_ == 0)
{
lean_dec(v_snd_5141_);
lean_dec_ref(v_pos_5139_);
lean_dec_ref(v___y_5137_);
lean_dec_ref(v___y_5135_);
return v___y_5138_;
}
else
{
lean_object* v___x_5143_; uint8_t v_decide_5144_; 
lean_dec_ref(v___y_5138_);
v___x_5143_ = lean_string_utf8_byte_size(v_fst_5140_);
v_decide_5144_ = lean_nat_dec_eq(v_snd_5141_, v___x_5143_);
if (v_decide_5144_ == 0)
{
uint32_t v___x_5145_; uint32_t v_c_5146_; uint8_t v___x_5147_; 
v___x_5145_ = 101;
v_c_5146_ = lean_string_utf8_get_fast(v_fst_5140_, v_snd_5141_);
v___x_5147_ = lean_uint32_dec_eq(v_c_5146_, v___x_5145_);
if (v___x_5147_ == 0)
{
lean_object* v___x_5148_; 
v___x_5148_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__22___closed__1));
v_snd_5127_ = v_snd_5141_;
v___y_5128_ = v___y_5135_;
v___y_5129_ = v___y_5137_;
v_pos_5130_ = v_pos_5139_;
v_err_5131_ = v___x_5148_;
goto v___jp_5126_;
}
else
{
lean_object* v___x_5150_; uint8_t v_isShared_5151_; uint8_t v_isSharedCheck_5164_; 
lean_inc(v_fst_5140_);
v_isSharedCheck_5164_ = !lean_is_exclusive(v_pos_5139_);
if (v_isSharedCheck_5164_ == 0)
{
lean_object* v_unused_5165_; lean_object* v_unused_5166_; 
v_unused_5165_ = lean_ctor_get(v_pos_5139_, 1);
lean_dec(v_unused_5165_);
v_unused_5166_ = lean_ctor_get(v_pos_5139_, 0);
lean_dec(v_unused_5166_);
v___x_5150_ = v_pos_5139_;
v_isShared_5151_ = v_isSharedCheck_5164_;
goto v_resetjp_5149_;
}
else
{
lean_dec(v_pos_5139_);
v___x_5150_ = lean_box(0);
v_isShared_5151_ = v_isSharedCheck_5164_;
goto v_resetjp_5149_;
}
v_resetjp_5149_:
{
lean_object* v___x_5152_; lean_object* v_it_x27_5154_; 
v___x_5152_ = lean_string_utf8_next_fast(v_fst_5140_, v_snd_5141_);
if (v_isShared_5151_ == 0)
{
lean_ctor_set(v___x_5150_, 1, v___x_5152_);
v_it_x27_5154_ = v___x_5150_;
goto v_reusejp_5153_;
}
else
{
lean_object* v_reuseFailAlloc_5163_; 
v_reuseFailAlloc_5163_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5163_, 0, v_fst_5140_);
lean_ctor_set(v_reuseFailAlloc_5163_, 1, v___x_5152_);
v_it_x27_5154_ = v_reuseFailAlloc_5163_;
goto v_reusejp_5153_;
}
v_reusejp_5153_:
{
lean_object* v___x_5155_; lean_object* v___x_5156_; 
v___x_5155_ = ((lean_object*)(l_Std_Time_parseModifier___closed__41));
v___x_5156_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__22(v___x_5155_, v_it_x27_5154_);
if (lean_obj_tag(v___x_5156_) == 0)
{
lean_object* v_pos_5157_; lean_object* v_res_5158_; lean_object* v___x_5159_; 
v_pos_5157_ = lean_ctor_get(v___x_5156_, 0);
lean_inc(v_pos_5157_);
v_res_5158_ = lean_ctor_get(v___x_5156_, 1);
lean_inc(v_res_5158_);
lean_dec_ref_known(v___x_5156_, 2);
v___x_5159_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseWeekdayNumberText(v___f_5133_, v_res_5158_, v_pos_5157_);
if (lean_obj_tag(v___x_5159_) == 0)
{
lean_dec(v_snd_5141_);
lean_dec_ref(v___y_5137_);
lean_dec_ref(v___y_5135_);
return v___x_5159_;
}
else
{
lean_object* v_pos_5160_; 
v_pos_5160_ = lean_ctor_get(v___x_5159_, 0);
lean_inc(v_pos_5160_);
v_snd_5093_ = v_snd_5141_;
v___y_5094_ = v___y_5135_;
v___y_5095_ = v___y_5137_;
v___y_5096_ = v___x_5159_;
v_pos_5097_ = v_pos_5160_;
goto v___jp_5092_;
}
}
else
{
lean_object* v_pos_5161_; lean_object* v_err_5162_; 
v_pos_5161_ = lean_ctor_get(v___x_5156_, 0);
lean_inc(v_pos_5161_);
v_err_5162_ = lean_ctor_get(v___x_5156_, 1);
lean_inc(v_err_5162_);
lean_dec_ref_known(v___x_5156_, 2);
v_snd_5127_ = v_snd_5141_;
v___y_5128_ = v___y_5135_;
v___y_5129_ = v___y_5137_;
v_pos_5130_ = v_pos_5161_;
v_err_5131_ = v_err_5162_;
goto v___jp_5126_;
}
}
}
}
}
else
{
lean_object* v___x_5167_; 
v___x_5167_ = lean_box(0);
v_snd_5127_ = v_snd_5141_;
v___y_5128_ = v___y_5135_;
v___y_5129_ = v___y_5137_;
v_pos_5130_ = v_pos_5139_;
v_err_5131_ = v___x_5167_;
goto v___jp_5126_;
}
}
}
v___jp_5168_:
{
lean_object* v___x_5174_; 
lean_inc_ref(v_pos_5172_);
v___x_5174_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5174_, 0, v_pos_5172_);
lean_ctor_set(v___x_5174_, 1, v_err_5173_);
v___y_5135_ = v___y_5169_;
v_snd_5136_ = v_snd_5170_;
v___y_5137_ = v___y_5171_;
v___y_5138_ = v___x_5174_;
v_pos_5139_ = v_pos_5172_;
goto v___jp_5134_;
}
v___jp_5176_:
{
lean_object* v_fst_5182_; lean_object* v_snd_5183_; uint8_t v_decide_5184_; 
v_fst_5182_ = lean_ctor_get(v_pos_5181_, 0);
v_snd_5183_ = lean_ctor_get(v_pos_5181_, 1);
lean_inc(v_snd_5183_);
v_decide_5184_ = lean_nat_dec_eq(v___y_5178_, v_snd_5183_);
lean_dec(v___y_5178_);
if (v_decide_5184_ == 0)
{
lean_dec(v_snd_5183_);
lean_dec_ref(v_pos_5181_);
lean_dec_ref(v___y_5179_);
lean_dec_ref(v___y_5177_);
return v___y_5180_;
}
else
{
lean_object* v___x_5185_; uint8_t v_decide_5186_; 
lean_dec_ref(v___y_5180_);
v___x_5185_ = lean_string_utf8_byte_size(v_fst_5182_);
v_decide_5186_ = lean_nat_dec_eq(v_snd_5183_, v___x_5185_);
if (v_decide_5186_ == 0)
{
uint32_t v___x_5187_; uint32_t v_c_5188_; uint8_t v___x_5189_; 
v___x_5187_ = 69;
v_c_5188_ = lean_string_utf8_get_fast(v_fst_5182_, v_snd_5183_);
v___x_5189_ = lean_uint32_dec_eq(v_c_5188_, v___x_5187_);
if (v___x_5189_ == 0)
{
lean_object* v___x_5190_; 
v___x_5190_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__23___closed__1));
v___y_5169_ = v___y_5177_;
v_snd_5170_ = v_snd_5183_;
v___y_5171_ = v___y_5179_;
v_pos_5172_ = v_pos_5181_;
v_err_5173_ = v___x_5190_;
goto v___jp_5168_;
}
else
{
lean_object* v___x_5192_; uint8_t v_isShared_5193_; uint8_t v_isSharedCheck_5206_; 
lean_inc(v_fst_5182_);
v_isSharedCheck_5206_ = !lean_is_exclusive(v_pos_5181_);
if (v_isSharedCheck_5206_ == 0)
{
lean_object* v_unused_5207_; lean_object* v_unused_5208_; 
v_unused_5207_ = lean_ctor_get(v_pos_5181_, 1);
lean_dec(v_unused_5207_);
v_unused_5208_ = lean_ctor_get(v_pos_5181_, 0);
lean_dec(v_unused_5208_);
v___x_5192_ = v_pos_5181_;
v_isShared_5193_ = v_isSharedCheck_5206_;
goto v_resetjp_5191_;
}
else
{
lean_dec(v_pos_5181_);
v___x_5192_ = lean_box(0);
v_isShared_5193_ = v_isSharedCheck_5206_;
goto v_resetjp_5191_;
}
v_resetjp_5191_:
{
lean_object* v___x_5194_; lean_object* v_it_x27_5196_; 
v___x_5194_ = lean_string_utf8_next_fast(v_fst_5182_, v_snd_5183_);
if (v_isShared_5193_ == 0)
{
lean_ctor_set(v___x_5192_, 1, v___x_5194_);
v_it_x27_5196_ = v___x_5192_;
goto v_reusejp_5195_;
}
else
{
lean_object* v_reuseFailAlloc_5205_; 
v_reuseFailAlloc_5205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5205_, 0, v_fst_5182_);
lean_ctor_set(v_reuseFailAlloc_5205_, 1, v___x_5194_);
v_it_x27_5196_ = v_reuseFailAlloc_5205_;
goto v_reusejp_5195_;
}
v_reusejp_5195_:
{
lean_object* v___x_5197_; lean_object* v___x_5198_; 
v___x_5197_ = ((lean_object*)(l_Std_Time_parseModifier___closed__43));
v___x_5198_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__23(v___x_5197_, v_it_x27_5196_);
if (lean_obj_tag(v___x_5198_) == 0)
{
lean_object* v_pos_5199_; lean_object* v_res_5200_; lean_object* v___x_5201_; 
v_pos_5199_ = lean_ctor_get(v___x_5198_, 0);
lean_inc(v_pos_5199_);
v_res_5200_ = lean_ctor_get(v___x_5198_, 1);
lean_inc(v_res_5200_);
lean_dec_ref_known(v___x_5198_, 2);
v___x_5201_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseWeekdayText(v___f_5175_, v_res_5200_, v_pos_5199_);
if (lean_obj_tag(v___x_5201_) == 0)
{
lean_dec(v_snd_5183_);
lean_dec_ref(v___y_5179_);
lean_dec_ref(v___y_5177_);
return v___x_5201_;
}
else
{
lean_object* v_pos_5202_; 
v_pos_5202_ = lean_ctor_get(v___x_5201_, 0);
lean_inc(v_pos_5202_);
v___y_5135_ = v___y_5177_;
v_snd_5136_ = v_snd_5183_;
v___y_5137_ = v___y_5179_;
v___y_5138_ = v___x_5201_;
v_pos_5139_ = v_pos_5202_;
goto v___jp_5134_;
}
}
else
{
lean_object* v_pos_5203_; lean_object* v_err_5204_; 
v_pos_5203_ = lean_ctor_get(v___x_5198_, 0);
lean_inc(v_pos_5203_);
v_err_5204_ = lean_ctor_get(v___x_5198_, 1);
lean_inc(v_err_5204_);
lean_dec_ref_known(v___x_5198_, 2);
v___y_5169_ = v___y_5177_;
v_snd_5170_ = v_snd_5183_;
v___y_5171_ = v___y_5179_;
v_pos_5172_ = v_pos_5203_;
v_err_5173_ = v_err_5204_;
goto v___jp_5168_;
}
}
}
}
}
else
{
lean_object* v___x_5209_; 
v___x_5209_ = lean_box(0);
v___y_5169_ = v___y_5177_;
v_snd_5170_ = v_snd_5183_;
v___y_5171_ = v___y_5179_;
v_pos_5172_ = v_pos_5181_;
v_err_5173_ = v___x_5209_;
goto v___jp_5168_;
}
}
}
v___jp_5210_:
{
lean_object* v___x_5216_; 
lean_inc_ref(v_pos_5214_);
v___x_5216_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5216_, 0, v_pos_5214_);
lean_ctor_set(v___x_5216_, 1, v_err_5215_);
v___y_5177_ = v___y_5211_;
v___y_5178_ = v___y_5212_;
v___y_5179_ = v___y_5213_;
v___y_5180_ = v___x_5216_;
v_pos_5181_ = v_pos_5214_;
goto v___jp_5176_;
}
v___jp_5218_:
{
lean_object* v_fst_5223_; lean_object* v_snd_5224_; uint8_t v_decide_5225_; 
v_fst_5223_ = lean_ctor_get(v_pos_5222_, 0);
v_snd_5224_ = lean_ctor_get(v_pos_5222_, 1);
lean_inc(v_snd_5224_);
v_decide_5225_ = lean_nat_dec_eq(v_snd_5220_, v_snd_5224_);
lean_dec(v_snd_5220_);
if (v_decide_5225_ == 0)
{
lean_dec(v_snd_5224_);
lean_dec_ref(v_pos_5222_);
lean_dec_ref(v___y_5219_);
return v___y_5221_;
}
else
{
lean_object* v___x_5226_; lean_object* v___x_5227_; uint8_t v_decide_5228_; 
lean_dec_ref(v___y_5221_);
v___x_5226_ = ((lean_object*)(l_Std_Time_parseModifier___closed__45));
v___x_5227_ = lean_string_utf8_byte_size(v_fst_5223_);
v_decide_5228_ = lean_nat_dec_eq(v_snd_5224_, v___x_5227_);
if (v_decide_5228_ == 0)
{
uint32_t v___x_5229_; uint32_t v_c_5230_; uint8_t v___x_5231_; 
v___x_5229_ = 87;
v_c_5230_ = lean_string_utf8_get_fast(v_fst_5223_, v_snd_5224_);
v___x_5231_ = lean_uint32_dec_eq(v_c_5230_, v___x_5229_);
if (v___x_5231_ == 0)
{
lean_object* v___x_5232_; 
v___x_5232_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__24___closed__1));
v___y_5211_ = v___y_5219_;
v___y_5212_ = v_snd_5224_;
v___y_5213_ = v___x_5226_;
v_pos_5214_ = v_pos_5222_;
v_err_5215_ = v___x_5232_;
goto v___jp_5210_;
}
else
{
lean_object* v___x_5234_; uint8_t v_isShared_5235_; uint8_t v_isSharedCheck_5248_; 
lean_inc(v_fst_5223_);
v_isSharedCheck_5248_ = !lean_is_exclusive(v_pos_5222_);
if (v_isSharedCheck_5248_ == 0)
{
lean_object* v_unused_5249_; lean_object* v_unused_5250_; 
v_unused_5249_ = lean_ctor_get(v_pos_5222_, 1);
lean_dec(v_unused_5249_);
v_unused_5250_ = lean_ctor_get(v_pos_5222_, 0);
lean_dec(v_unused_5250_);
v___x_5234_ = v_pos_5222_;
v_isShared_5235_ = v_isSharedCheck_5248_;
goto v_resetjp_5233_;
}
else
{
lean_dec(v_pos_5222_);
v___x_5234_ = lean_box(0);
v_isShared_5235_ = v_isSharedCheck_5248_;
goto v_resetjp_5233_;
}
v_resetjp_5233_:
{
lean_object* v___x_5236_; lean_object* v_it_x27_5238_; 
v___x_5236_ = lean_string_utf8_next_fast(v_fst_5223_, v_snd_5224_);
if (v_isShared_5235_ == 0)
{
lean_ctor_set(v___x_5234_, 1, v___x_5236_);
v_it_x27_5238_ = v___x_5234_;
goto v_reusejp_5237_;
}
else
{
lean_object* v_reuseFailAlloc_5247_; 
v_reuseFailAlloc_5247_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5247_, 0, v_fst_5223_);
lean_ctor_set(v_reuseFailAlloc_5247_, 1, v___x_5236_);
v_it_x27_5238_ = v_reuseFailAlloc_5247_;
goto v_reusejp_5237_;
}
v_reusejp_5237_:
{
lean_object* v___x_5239_; lean_object* v___x_5240_; 
v___x_5239_ = ((lean_object*)(l_Std_Time_parseModifier___closed__46));
v___x_5240_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__24(v___x_5239_, v_it_x27_5238_);
if (lean_obj_tag(v___x_5240_) == 0)
{
lean_object* v_pos_5241_; lean_object* v_res_5242_; lean_object* v___x_5243_; 
v_pos_5241_ = lean_ctor_get(v___x_5240_, 0);
lean_inc(v_pos_5241_);
v_res_5242_ = lean_ctor_get(v___x_5240_, 1);
lean_inc(v_res_5242_);
lean_dec_ref_known(v___x_5240_, 2);
v___x_5243_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg(v___f_5217_, v___x_5226_, v_res_5242_, v_pos_5241_);
if (lean_obj_tag(v___x_5243_) == 0)
{
lean_dec(v_snd_5224_);
lean_dec_ref(v___y_5219_);
return v___x_5243_;
}
else
{
lean_object* v_pos_5244_; 
v_pos_5244_ = lean_ctor_get(v___x_5243_, 0);
lean_inc(v_pos_5244_);
v___y_5177_ = v___y_5219_;
v___y_5178_ = v_snd_5224_;
v___y_5179_ = v___x_5226_;
v___y_5180_ = v___x_5243_;
v_pos_5181_ = v_pos_5244_;
goto v___jp_5176_;
}
}
else
{
lean_object* v_pos_5245_; lean_object* v_err_5246_; 
v_pos_5245_ = lean_ctor_get(v___x_5240_, 0);
lean_inc(v_pos_5245_);
v_err_5246_ = lean_ctor_get(v___x_5240_, 1);
lean_inc(v_err_5246_);
lean_dec_ref_known(v___x_5240_, 2);
v___y_5211_ = v___y_5219_;
v___y_5212_ = v_snd_5224_;
v___y_5213_ = v___x_5226_;
v_pos_5214_ = v_pos_5245_;
v_err_5215_ = v_err_5246_;
goto v___jp_5210_;
}
}
}
}
}
else
{
lean_object* v___x_5251_; 
v___x_5251_ = lean_box(0);
v___y_5211_ = v___y_5219_;
v___y_5212_ = v_snd_5224_;
v___y_5213_ = v___x_5226_;
v_pos_5214_ = v_pos_5222_;
v_err_5215_ = v___x_5251_;
goto v___jp_5210_;
}
}
}
v___jp_5252_:
{
lean_object* v___x_5257_; 
lean_inc_ref(v_pos_5255_);
v___x_5257_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5257_, 0, v_pos_5255_);
lean_ctor_set(v___x_5257_, 1, v_err_5256_);
v___y_5219_ = v___y_5253_;
v_snd_5220_ = v_snd_5254_;
v___y_5221_ = v___x_5257_;
v_pos_5222_ = v_pos_5255_;
goto v___jp_5218_;
}
v___jp_5259_:
{
lean_object* v_fst_5264_; lean_object* v_snd_5265_; uint8_t v_decide_5266_; 
v_fst_5264_ = lean_ctor_get(v_pos_5263_, 0);
v_snd_5265_ = lean_ctor_get(v_pos_5263_, 1);
lean_inc(v_snd_5265_);
v_decide_5266_ = lean_nat_dec_eq(v_snd_5261_, v_snd_5265_);
lean_dec(v_snd_5261_);
if (v_decide_5266_ == 0)
{
lean_dec(v_snd_5265_);
lean_dec_ref(v_pos_5263_);
lean_dec_ref(v___y_5260_);
return v___y_5262_;
}
else
{
lean_object* v___x_5267_; uint8_t v_decide_5268_; 
lean_dec_ref(v___y_5262_);
v___x_5267_ = lean_string_utf8_byte_size(v_fst_5264_);
v_decide_5268_ = lean_nat_dec_eq(v_snd_5265_, v___x_5267_);
if (v_decide_5268_ == 0)
{
uint32_t v___x_5269_; uint32_t v_c_5270_; uint8_t v___x_5271_; 
v___x_5269_ = 119;
v_c_5270_ = lean_string_utf8_get_fast(v_fst_5264_, v_snd_5265_);
v___x_5271_ = lean_uint32_dec_eq(v_c_5270_, v___x_5269_);
if (v___x_5271_ == 0)
{
lean_object* v___x_5272_; 
v___x_5272_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__25___closed__1));
v___y_5253_ = v___y_5260_;
v_snd_5254_ = v_snd_5265_;
v_pos_5255_ = v_pos_5263_;
v_err_5256_ = v___x_5272_;
goto v___jp_5252_;
}
else
{
lean_object* v___x_5274_; uint8_t v_isShared_5275_; uint8_t v_isSharedCheck_5288_; 
lean_inc(v_fst_5264_);
v_isSharedCheck_5288_ = !lean_is_exclusive(v_pos_5263_);
if (v_isSharedCheck_5288_ == 0)
{
lean_object* v_unused_5289_; lean_object* v_unused_5290_; 
v_unused_5289_ = lean_ctor_get(v_pos_5263_, 1);
lean_dec(v_unused_5289_);
v_unused_5290_ = lean_ctor_get(v_pos_5263_, 0);
lean_dec(v_unused_5290_);
v___x_5274_ = v_pos_5263_;
v_isShared_5275_ = v_isSharedCheck_5288_;
goto v_resetjp_5273_;
}
else
{
lean_dec(v_pos_5263_);
v___x_5274_ = lean_box(0);
v_isShared_5275_ = v_isSharedCheck_5288_;
goto v_resetjp_5273_;
}
v_resetjp_5273_:
{
lean_object* v___x_5276_; lean_object* v_it_x27_5278_; 
v___x_5276_ = lean_string_utf8_next_fast(v_fst_5264_, v_snd_5265_);
if (v_isShared_5275_ == 0)
{
lean_ctor_set(v___x_5274_, 1, v___x_5276_);
v_it_x27_5278_ = v___x_5274_;
goto v_reusejp_5277_;
}
else
{
lean_object* v_reuseFailAlloc_5287_; 
v_reuseFailAlloc_5287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5287_, 0, v_fst_5264_);
lean_ctor_set(v_reuseFailAlloc_5287_, 1, v___x_5276_);
v_it_x27_5278_ = v_reuseFailAlloc_5287_;
goto v_reusejp_5277_;
}
v_reusejp_5277_:
{
lean_object* v___x_5279_; lean_object* v___x_5280_; 
v___x_5279_ = ((lean_object*)(l_Std_Time_parseModifier___closed__48));
v___x_5280_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__25(v___x_5279_, v_it_x27_5278_);
if (lean_obj_tag(v___x_5280_) == 0)
{
lean_object* v_pos_5281_; lean_object* v_res_5282_; lean_object* v___x_5283_; 
v_pos_5281_ = lean_ctor_get(v___x_5280_, 0);
lean_inc(v_pos_5281_);
v_res_5282_ = lean_ctor_get(v___x_5280_, 1);
lean_inc(v_res_5282_);
lean_dec_ref_known(v___x_5280_, 2);
lean_inc_ref(v___y_5260_);
v___x_5283_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg(v___f_5258_, v___y_5260_, v_res_5282_, v_pos_5281_);
if (lean_obj_tag(v___x_5283_) == 0)
{
lean_dec(v_snd_5265_);
lean_dec_ref(v___y_5260_);
return v___x_5283_;
}
else
{
lean_object* v_pos_5284_; 
v_pos_5284_ = lean_ctor_get(v___x_5283_, 0);
lean_inc(v_pos_5284_);
v___y_5219_ = v___y_5260_;
v_snd_5220_ = v_snd_5265_;
v___y_5221_ = v___x_5283_;
v_pos_5222_ = v_pos_5284_;
goto v___jp_5218_;
}
}
else
{
lean_object* v_pos_5285_; lean_object* v_err_5286_; 
v_pos_5285_ = lean_ctor_get(v___x_5280_, 0);
lean_inc(v_pos_5285_);
v_err_5286_ = lean_ctor_get(v___x_5280_, 1);
lean_inc(v_err_5286_);
lean_dec_ref_known(v___x_5280_, 2);
v___y_5253_ = v___y_5260_;
v_snd_5254_ = v_snd_5265_;
v_pos_5255_ = v_pos_5285_;
v_err_5256_ = v_err_5286_;
goto v___jp_5252_;
}
}
}
}
}
else
{
lean_object* v___x_5291_; 
v___x_5291_ = lean_box(0);
v___y_5253_ = v___y_5260_;
v_snd_5254_ = v_snd_5265_;
v_pos_5255_ = v_pos_5263_;
v_err_5256_ = v___x_5291_;
goto v___jp_5252_;
}
}
}
v___jp_5292_:
{
lean_object* v___x_5297_; 
lean_inc_ref(v_pos_5295_);
v___x_5297_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5297_, 0, v_pos_5295_);
lean_ctor_set(v___x_5297_, 1, v_err_5296_);
v___y_5260_ = v___y_5293_;
v_snd_5261_ = v_snd_5294_;
v___y_5262_ = v___x_5297_;
v_pos_5263_ = v_pos_5295_;
goto v___jp_5259_;
}
v___jp_5299_:
{
lean_object* v_fst_5304_; lean_object* v_snd_5305_; uint8_t v_decide_5306_; 
v_fst_5304_ = lean_ctor_get(v_pos_5303_, 0);
v_snd_5305_ = lean_ctor_get(v_pos_5303_, 1);
lean_inc(v_snd_5305_);
v_decide_5306_ = lean_nat_dec_eq(v_snd_5301_, v_snd_5305_);
lean_dec(v_snd_5301_);
if (v_decide_5306_ == 0)
{
lean_dec(v_snd_5305_);
lean_dec_ref(v_pos_5303_);
lean_dec_ref(v___y_5300_);
return v___y_5302_;
}
else
{
lean_object* v___x_5307_; uint8_t v_decide_5308_; 
lean_dec_ref(v___y_5302_);
v___x_5307_ = lean_string_utf8_byte_size(v_fst_5304_);
v_decide_5308_ = lean_nat_dec_eq(v_snd_5305_, v___x_5307_);
if (v_decide_5308_ == 0)
{
uint32_t v___x_5309_; uint32_t v_c_5310_; uint8_t v___x_5311_; 
v___x_5309_ = 113;
v_c_5310_ = lean_string_utf8_get_fast(v_fst_5304_, v_snd_5305_);
v___x_5311_ = lean_uint32_dec_eq(v_c_5310_, v___x_5309_);
if (v___x_5311_ == 0)
{
lean_object* v___x_5312_; 
v___x_5312_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__26___closed__1));
v___y_5293_ = v___y_5300_;
v_snd_5294_ = v_snd_5305_;
v_pos_5295_ = v_pos_5303_;
v_err_5296_ = v___x_5312_;
goto v___jp_5292_;
}
else
{
lean_object* v___x_5314_; uint8_t v_isShared_5315_; uint8_t v_isSharedCheck_5328_; 
lean_inc(v_fst_5304_);
v_isSharedCheck_5328_ = !lean_is_exclusive(v_pos_5303_);
if (v_isSharedCheck_5328_ == 0)
{
lean_object* v_unused_5329_; lean_object* v_unused_5330_; 
v_unused_5329_ = lean_ctor_get(v_pos_5303_, 1);
lean_dec(v_unused_5329_);
v_unused_5330_ = lean_ctor_get(v_pos_5303_, 0);
lean_dec(v_unused_5330_);
v___x_5314_ = v_pos_5303_;
v_isShared_5315_ = v_isSharedCheck_5328_;
goto v_resetjp_5313_;
}
else
{
lean_dec(v_pos_5303_);
v___x_5314_ = lean_box(0);
v_isShared_5315_ = v_isSharedCheck_5328_;
goto v_resetjp_5313_;
}
v_resetjp_5313_:
{
lean_object* v___x_5316_; lean_object* v_it_x27_5318_; 
v___x_5316_ = lean_string_utf8_next_fast(v_fst_5304_, v_snd_5305_);
if (v_isShared_5315_ == 0)
{
lean_ctor_set(v___x_5314_, 1, v___x_5316_);
v_it_x27_5318_ = v___x_5314_;
goto v_reusejp_5317_;
}
else
{
lean_object* v_reuseFailAlloc_5327_; 
v_reuseFailAlloc_5327_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5327_, 0, v_fst_5304_);
lean_ctor_set(v_reuseFailAlloc_5327_, 1, v___x_5316_);
v_it_x27_5318_ = v_reuseFailAlloc_5327_;
goto v_reusejp_5317_;
}
v_reusejp_5317_:
{
lean_object* v___x_5319_; lean_object* v___x_5320_; 
v___x_5319_ = ((lean_object*)(l_Std_Time_parseModifier___closed__50));
v___x_5320_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__26(v___x_5319_, v_it_x27_5318_);
if (lean_obj_tag(v___x_5320_) == 0)
{
lean_object* v_pos_5321_; lean_object* v_res_5322_; lean_object* v___x_5323_; 
v_pos_5321_ = lean_ctor_get(v___x_5320_, 0);
lean_inc(v_pos_5321_);
v_res_5322_ = lean_ctor_get(v___x_5320_, 1);
lean_inc(v_res_5322_);
lean_dec_ref_known(v___x_5320_, 2);
v___x_5323_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseNumberText(v___f_5298_, v_res_5322_, v_pos_5321_);
if (lean_obj_tag(v___x_5323_) == 0)
{
lean_dec(v_snd_5305_);
lean_dec_ref(v___y_5300_);
return v___x_5323_;
}
else
{
lean_object* v_pos_5324_; 
v_pos_5324_ = lean_ctor_get(v___x_5323_, 0);
lean_inc(v_pos_5324_);
v___y_5260_ = v___y_5300_;
v_snd_5261_ = v_snd_5305_;
v___y_5262_ = v___x_5323_;
v_pos_5263_ = v_pos_5324_;
goto v___jp_5259_;
}
}
else
{
lean_object* v_pos_5325_; lean_object* v_err_5326_; 
v_pos_5325_ = lean_ctor_get(v___x_5320_, 0);
lean_inc(v_pos_5325_);
v_err_5326_ = lean_ctor_get(v___x_5320_, 1);
lean_inc(v_err_5326_);
lean_dec_ref_known(v___x_5320_, 2);
v___y_5293_ = v___y_5300_;
v_snd_5294_ = v_snd_5305_;
v_pos_5295_ = v_pos_5325_;
v_err_5296_ = v_err_5326_;
goto v___jp_5292_;
}
}
}
}
}
else
{
lean_object* v___x_5331_; 
v___x_5331_ = lean_box(0);
v___y_5293_ = v___y_5300_;
v_snd_5294_ = v_snd_5305_;
v_pos_5295_ = v_pos_5303_;
v_err_5296_ = v___x_5331_;
goto v___jp_5292_;
}
}
}
v___jp_5332_:
{
lean_object* v___x_5337_; 
lean_inc_ref(v_pos_5335_);
v___x_5337_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5337_, 0, v_pos_5335_);
lean_ctor_set(v___x_5337_, 1, v_err_5336_);
v___y_5300_ = v___y_5333_;
v_snd_5301_ = v_snd_5334_;
v___y_5302_ = v___x_5337_;
v_pos_5303_ = v_pos_5335_;
goto v___jp_5299_;
}
v___jp_5339_:
{
lean_object* v_fst_5344_; lean_object* v_snd_5345_; uint8_t v_decide_5346_; 
v_fst_5344_ = lean_ctor_get(v_pos_5343_, 0);
v_snd_5345_ = lean_ctor_get(v_pos_5343_, 1);
lean_inc(v_snd_5345_);
v_decide_5346_ = lean_nat_dec_eq(v___y_5340_, v_snd_5345_);
lean_dec(v___y_5340_);
if (v_decide_5346_ == 0)
{
lean_dec(v_snd_5345_);
lean_dec_ref(v_pos_5343_);
lean_dec_ref(v___y_5341_);
return v___y_5342_;
}
else
{
lean_object* v___x_5347_; uint8_t v_decide_5348_; 
lean_dec_ref(v___y_5342_);
v___x_5347_ = lean_string_utf8_byte_size(v_fst_5344_);
v_decide_5348_ = lean_nat_dec_eq(v_snd_5345_, v___x_5347_);
if (v_decide_5348_ == 0)
{
uint32_t v___x_5349_; uint32_t v_c_5350_; uint8_t v___x_5351_; 
v___x_5349_ = 81;
v_c_5350_ = lean_string_utf8_get_fast(v_fst_5344_, v_snd_5345_);
v___x_5351_ = lean_uint32_dec_eq(v_c_5350_, v___x_5349_);
if (v___x_5351_ == 0)
{
lean_object* v___x_5352_; 
v___x_5352_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__27___closed__1));
v___y_5333_ = v___y_5341_;
v_snd_5334_ = v_snd_5345_;
v_pos_5335_ = v_pos_5343_;
v_err_5336_ = v___x_5352_;
goto v___jp_5332_;
}
else
{
lean_object* v___x_5354_; uint8_t v_isShared_5355_; uint8_t v_isSharedCheck_5368_; 
lean_inc(v_fst_5344_);
v_isSharedCheck_5368_ = !lean_is_exclusive(v_pos_5343_);
if (v_isSharedCheck_5368_ == 0)
{
lean_object* v_unused_5369_; lean_object* v_unused_5370_; 
v_unused_5369_ = lean_ctor_get(v_pos_5343_, 1);
lean_dec(v_unused_5369_);
v_unused_5370_ = lean_ctor_get(v_pos_5343_, 0);
lean_dec(v_unused_5370_);
v___x_5354_ = v_pos_5343_;
v_isShared_5355_ = v_isSharedCheck_5368_;
goto v_resetjp_5353_;
}
else
{
lean_dec(v_pos_5343_);
v___x_5354_ = lean_box(0);
v_isShared_5355_ = v_isSharedCheck_5368_;
goto v_resetjp_5353_;
}
v_resetjp_5353_:
{
lean_object* v___x_5356_; lean_object* v_it_x27_5358_; 
v___x_5356_ = lean_string_utf8_next_fast(v_fst_5344_, v_snd_5345_);
if (v_isShared_5355_ == 0)
{
lean_ctor_set(v___x_5354_, 1, v___x_5356_);
v_it_x27_5358_ = v___x_5354_;
goto v_reusejp_5357_;
}
else
{
lean_object* v_reuseFailAlloc_5367_; 
v_reuseFailAlloc_5367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5367_, 0, v_fst_5344_);
lean_ctor_set(v_reuseFailAlloc_5367_, 1, v___x_5356_);
v_it_x27_5358_ = v_reuseFailAlloc_5367_;
goto v_reusejp_5357_;
}
v_reusejp_5357_:
{
lean_object* v___x_5359_; lean_object* v___x_5360_; 
v___x_5359_ = ((lean_object*)(l_Std_Time_parseModifier___closed__52));
v___x_5360_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__27(v___x_5359_, v_it_x27_5358_);
if (lean_obj_tag(v___x_5360_) == 0)
{
lean_object* v_pos_5361_; lean_object* v_res_5362_; lean_object* v___x_5363_; 
v_pos_5361_ = lean_ctor_get(v___x_5360_, 0);
lean_inc(v_pos_5361_);
v_res_5362_ = lean_ctor_get(v___x_5360_, 1);
lean_inc(v_res_5362_);
lean_dec_ref_known(v___x_5360_, 2);
v___x_5363_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseNumberText(v___f_5338_, v_res_5362_, v_pos_5361_);
if (lean_obj_tag(v___x_5363_) == 0)
{
lean_dec(v_snd_5345_);
lean_dec_ref(v___y_5341_);
return v___x_5363_;
}
else
{
lean_object* v_pos_5364_; 
v_pos_5364_ = lean_ctor_get(v___x_5363_, 0);
lean_inc(v_pos_5364_);
v___y_5300_ = v___y_5341_;
v_snd_5301_ = v_snd_5345_;
v___y_5302_ = v___x_5363_;
v_pos_5303_ = v_pos_5364_;
goto v___jp_5299_;
}
}
else
{
lean_object* v_pos_5365_; lean_object* v_err_5366_; 
v_pos_5365_ = lean_ctor_get(v___x_5360_, 0);
lean_inc(v_pos_5365_);
v_err_5366_ = lean_ctor_get(v___x_5360_, 1);
lean_inc(v_err_5366_);
lean_dec_ref_known(v___x_5360_, 2);
v___y_5333_ = v___y_5341_;
v_snd_5334_ = v_snd_5345_;
v_pos_5335_ = v_pos_5365_;
v_err_5336_ = v_err_5366_;
goto v___jp_5332_;
}
}
}
}
}
else
{
lean_object* v___x_5371_; 
v___x_5371_ = lean_box(0);
v___y_5333_ = v___y_5341_;
v_snd_5334_ = v_snd_5345_;
v_pos_5335_ = v_pos_5343_;
v_err_5336_ = v___x_5371_;
goto v___jp_5332_;
}
}
}
v___jp_5372_:
{
lean_object* v___x_5377_; 
lean_inc_ref(v_pos_5375_);
v___x_5377_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5377_, 0, v_pos_5375_);
lean_ctor_set(v___x_5377_, 1, v_err_5376_);
v___y_5340_ = v___y_5373_;
v___y_5341_ = v___y_5374_;
v___y_5342_ = v___x_5377_;
v_pos_5343_ = v_pos_5375_;
goto v___jp_5339_;
}
v___jp_5379_:
{
lean_object* v_fst_5383_; lean_object* v_snd_5384_; uint8_t v_decide_5385_; 
v_fst_5383_ = lean_ctor_get(v_pos_5382_, 0);
v_snd_5384_ = lean_ctor_get(v_pos_5382_, 1);
lean_inc(v_snd_5384_);
v_decide_5385_ = lean_nat_dec_eq(v_snd_5380_, v_snd_5384_);
lean_dec(v_snd_5380_);
if (v_decide_5385_ == 0)
{
lean_dec(v_snd_5384_);
lean_dec_ref(v_pos_5382_);
return v___y_5381_;
}
else
{
lean_object* v___x_5386_; lean_object* v___x_5387_; uint8_t v_decide_5388_; 
lean_dec_ref(v___y_5381_);
v___x_5386_ = ((lean_object*)(l_Std_Time_parseModifier___closed__54));
v___x_5387_ = lean_string_utf8_byte_size(v_fst_5383_);
v_decide_5388_ = lean_nat_dec_eq(v_snd_5384_, v___x_5387_);
if (v_decide_5388_ == 0)
{
uint32_t v___x_5389_; uint32_t v_c_5390_; uint8_t v___x_5391_; 
v___x_5389_ = 100;
v_c_5390_ = lean_string_utf8_get_fast(v_fst_5383_, v_snd_5384_);
v___x_5391_ = lean_uint32_dec_eq(v_c_5390_, v___x_5389_);
if (v___x_5391_ == 0)
{
lean_object* v___x_5392_; 
v___x_5392_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__28___closed__1));
v___y_5373_ = v_snd_5384_;
v___y_5374_ = v___x_5386_;
v_pos_5375_ = v_pos_5382_;
v_err_5376_ = v___x_5392_;
goto v___jp_5372_;
}
else
{
lean_object* v___x_5394_; uint8_t v_isShared_5395_; uint8_t v_isSharedCheck_5408_; 
lean_inc(v_fst_5383_);
v_isSharedCheck_5408_ = !lean_is_exclusive(v_pos_5382_);
if (v_isSharedCheck_5408_ == 0)
{
lean_object* v_unused_5409_; lean_object* v_unused_5410_; 
v_unused_5409_ = lean_ctor_get(v_pos_5382_, 1);
lean_dec(v_unused_5409_);
v_unused_5410_ = lean_ctor_get(v_pos_5382_, 0);
lean_dec(v_unused_5410_);
v___x_5394_ = v_pos_5382_;
v_isShared_5395_ = v_isSharedCheck_5408_;
goto v_resetjp_5393_;
}
else
{
lean_dec(v_pos_5382_);
v___x_5394_ = lean_box(0);
v_isShared_5395_ = v_isSharedCheck_5408_;
goto v_resetjp_5393_;
}
v_resetjp_5393_:
{
lean_object* v___x_5396_; lean_object* v_it_x27_5398_; 
v___x_5396_ = lean_string_utf8_next_fast(v_fst_5383_, v_snd_5384_);
if (v_isShared_5395_ == 0)
{
lean_ctor_set(v___x_5394_, 1, v___x_5396_);
v_it_x27_5398_ = v___x_5394_;
goto v_reusejp_5397_;
}
else
{
lean_object* v_reuseFailAlloc_5407_; 
v_reuseFailAlloc_5407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5407_, 0, v_fst_5383_);
lean_ctor_set(v_reuseFailAlloc_5407_, 1, v___x_5396_);
v_it_x27_5398_ = v_reuseFailAlloc_5407_;
goto v_reusejp_5397_;
}
v_reusejp_5397_:
{
lean_object* v___x_5399_; lean_object* v___x_5400_; 
v___x_5399_ = ((lean_object*)(l_Std_Time_parseModifier___closed__55));
v___x_5400_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__28(v___x_5399_, v_it_x27_5398_);
if (lean_obj_tag(v___x_5400_) == 0)
{
lean_object* v_pos_5401_; lean_object* v_res_5402_; lean_object* v___x_5403_; 
v_pos_5401_ = lean_ctor_get(v___x_5400_, 0);
lean_inc(v_pos_5401_);
v_res_5402_ = lean_ctor_get(v___x_5400_, 1);
lean_inc(v_res_5402_);
lean_dec_ref_known(v___x_5400_, 2);
v___x_5403_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg(v___f_5378_, v___x_5386_, v_res_5402_, v_pos_5401_);
if (lean_obj_tag(v___x_5403_) == 0)
{
lean_dec(v_snd_5384_);
return v___x_5403_;
}
else
{
lean_object* v_pos_5404_; 
v_pos_5404_ = lean_ctor_get(v___x_5403_, 0);
lean_inc(v_pos_5404_);
v___y_5340_ = v_snd_5384_;
v___y_5341_ = v___x_5386_;
v___y_5342_ = v___x_5403_;
v_pos_5343_ = v_pos_5404_;
goto v___jp_5339_;
}
}
else
{
lean_object* v_pos_5405_; lean_object* v_err_5406_; 
v_pos_5405_ = lean_ctor_get(v___x_5400_, 0);
lean_inc(v_pos_5405_);
v_err_5406_ = lean_ctor_get(v___x_5400_, 1);
lean_inc(v_err_5406_);
lean_dec_ref_known(v___x_5400_, 2);
v___y_5373_ = v_snd_5384_;
v___y_5374_ = v___x_5386_;
v_pos_5375_ = v_pos_5405_;
v_err_5376_ = v_err_5406_;
goto v___jp_5372_;
}
}
}
}
}
else
{
lean_object* v___x_5411_; 
v___x_5411_ = lean_box(0);
v___y_5373_ = v_snd_5384_;
v___y_5374_ = v___x_5386_;
v_pos_5375_ = v_pos_5382_;
v_err_5376_ = v___x_5411_;
goto v___jp_5372_;
}
}
}
v___jp_5412_:
{
lean_object* v___x_5416_; 
lean_inc_ref(v_pos_5414_);
v___x_5416_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5416_, 0, v_pos_5414_);
lean_ctor_set(v___x_5416_, 1, v_err_5415_);
v_snd_5380_ = v_snd_5413_;
v___y_5381_ = v___x_5416_;
v_pos_5382_ = v_pos_5414_;
goto v___jp_5379_;
}
v___jp_5418_:
{
lean_object* v_fst_5422_; lean_object* v_snd_5423_; uint8_t v_decide_5424_; 
v_fst_5422_ = lean_ctor_get(v_pos_5421_, 0);
v_snd_5423_ = lean_ctor_get(v_pos_5421_, 1);
lean_inc(v_snd_5423_);
v_decide_5424_ = lean_nat_dec_eq(v_snd_5419_, v_snd_5423_);
lean_dec(v_snd_5419_);
if (v_decide_5424_ == 0)
{
lean_dec(v_snd_5423_);
lean_dec_ref(v_pos_5421_);
return v___y_5420_;
}
else
{
lean_object* v___x_5425_; uint8_t v_decide_5426_; 
lean_dec_ref(v___y_5420_);
v___x_5425_ = lean_string_utf8_byte_size(v_fst_5422_);
v_decide_5426_ = lean_nat_dec_eq(v_snd_5423_, v___x_5425_);
if (v_decide_5426_ == 0)
{
uint32_t v___x_5427_; uint32_t v_c_5428_; uint8_t v___x_5429_; 
v___x_5427_ = 76;
v_c_5428_ = lean_string_utf8_get_fast(v_fst_5422_, v_snd_5423_);
v___x_5429_ = lean_uint32_dec_eq(v_c_5428_, v___x_5427_);
if (v___x_5429_ == 0)
{
lean_object* v___x_5430_; 
v___x_5430_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__29___closed__1));
v_snd_5413_ = v_snd_5423_;
v_pos_5414_ = v_pos_5421_;
v_err_5415_ = v___x_5430_;
goto v___jp_5412_;
}
else
{
lean_object* v___x_5432_; uint8_t v_isShared_5433_; uint8_t v_isSharedCheck_5446_; 
lean_inc(v_fst_5422_);
v_isSharedCheck_5446_ = !lean_is_exclusive(v_pos_5421_);
if (v_isSharedCheck_5446_ == 0)
{
lean_object* v_unused_5447_; lean_object* v_unused_5448_; 
v_unused_5447_ = lean_ctor_get(v_pos_5421_, 1);
lean_dec(v_unused_5447_);
v_unused_5448_ = lean_ctor_get(v_pos_5421_, 0);
lean_dec(v_unused_5448_);
v___x_5432_ = v_pos_5421_;
v_isShared_5433_ = v_isSharedCheck_5446_;
goto v_resetjp_5431_;
}
else
{
lean_dec(v_pos_5421_);
v___x_5432_ = lean_box(0);
v_isShared_5433_ = v_isSharedCheck_5446_;
goto v_resetjp_5431_;
}
v_resetjp_5431_:
{
lean_object* v___x_5434_; lean_object* v_it_x27_5436_; 
v___x_5434_ = lean_string_utf8_next_fast(v_fst_5422_, v_snd_5423_);
if (v_isShared_5433_ == 0)
{
lean_ctor_set(v___x_5432_, 1, v___x_5434_);
v_it_x27_5436_ = v___x_5432_;
goto v_reusejp_5435_;
}
else
{
lean_object* v_reuseFailAlloc_5445_; 
v_reuseFailAlloc_5445_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5445_, 0, v_fst_5422_);
lean_ctor_set(v_reuseFailAlloc_5445_, 1, v___x_5434_);
v_it_x27_5436_ = v_reuseFailAlloc_5445_;
goto v_reusejp_5435_;
}
v_reusejp_5435_:
{
lean_object* v___x_5437_; lean_object* v___x_5438_; 
v___x_5437_ = ((lean_object*)(l_Std_Time_parseModifier___closed__57));
v___x_5438_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__29(v___x_5437_, v_it_x27_5436_);
if (lean_obj_tag(v___x_5438_) == 0)
{
lean_object* v_pos_5439_; lean_object* v_res_5440_; lean_object* v___x_5441_; 
v_pos_5439_ = lean_ctor_get(v___x_5438_, 0);
lean_inc(v_pos_5439_);
v_res_5440_ = lean_ctor_get(v___x_5438_, 1);
lean_inc(v_res_5440_);
lean_dec_ref_known(v___x_5438_, 2);
v___x_5441_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseNumberText(v___f_5417_, v_res_5440_, v_pos_5439_);
if (lean_obj_tag(v___x_5441_) == 0)
{
lean_dec(v_snd_5423_);
return v___x_5441_;
}
else
{
lean_object* v_pos_5442_; 
v_pos_5442_ = lean_ctor_get(v___x_5441_, 0);
lean_inc(v_pos_5442_);
v_snd_5380_ = v_snd_5423_;
v___y_5381_ = v___x_5441_;
v_pos_5382_ = v_pos_5442_;
goto v___jp_5379_;
}
}
else
{
lean_object* v_pos_5443_; lean_object* v_err_5444_; 
v_pos_5443_ = lean_ctor_get(v___x_5438_, 0);
lean_inc(v_pos_5443_);
v_err_5444_ = lean_ctor_get(v___x_5438_, 1);
lean_inc(v_err_5444_);
lean_dec_ref_known(v___x_5438_, 2);
v_snd_5413_ = v_snd_5423_;
v_pos_5414_ = v_pos_5443_;
v_err_5415_ = v_err_5444_;
goto v___jp_5412_;
}
}
}
}
}
else
{
lean_object* v___x_5449_; 
v___x_5449_ = lean_box(0);
v_snd_5413_ = v_snd_5423_;
v_pos_5414_ = v_pos_5421_;
v_err_5415_ = v___x_5449_;
goto v___jp_5412_;
}
}
}
v___jp_5450_:
{
lean_object* v___x_5454_; 
lean_inc_ref(v_pos_5452_);
v___x_5454_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5454_, 0, v_pos_5452_);
lean_ctor_set(v___x_5454_, 1, v_err_5453_);
v_snd_5419_ = v_snd_5451_;
v___y_5420_ = v___x_5454_;
v_pos_5421_ = v_pos_5452_;
goto v___jp_5418_;
}
v___jp_5456_:
{
lean_object* v_fst_5460_; lean_object* v_snd_5461_; uint8_t v_decide_5462_; 
v_fst_5460_ = lean_ctor_get(v_pos_5459_, 0);
v_snd_5461_ = lean_ctor_get(v_pos_5459_, 1);
lean_inc(v_snd_5461_);
v_decide_5462_ = lean_nat_dec_eq(v_snd_5457_, v_snd_5461_);
lean_dec(v_snd_5457_);
if (v_decide_5462_ == 0)
{
lean_dec(v_snd_5461_);
lean_dec_ref(v_pos_5459_);
return v___y_5458_;
}
else
{
lean_object* v___x_5463_; uint8_t v_decide_5464_; 
lean_dec_ref(v___y_5458_);
v___x_5463_ = lean_string_utf8_byte_size(v_fst_5460_);
v_decide_5464_ = lean_nat_dec_eq(v_snd_5461_, v___x_5463_);
if (v_decide_5464_ == 0)
{
uint32_t v___x_5465_; uint32_t v_c_5466_; uint8_t v___x_5467_; 
v___x_5465_ = 77;
v_c_5466_ = lean_string_utf8_get_fast(v_fst_5460_, v_snd_5461_);
v___x_5467_ = lean_uint32_dec_eq(v_c_5466_, v___x_5465_);
if (v___x_5467_ == 0)
{
lean_object* v___x_5468_; 
v___x_5468_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__30___closed__1));
v_snd_5451_ = v_snd_5461_;
v_pos_5452_ = v_pos_5459_;
v_err_5453_ = v___x_5468_;
goto v___jp_5450_;
}
else
{
lean_object* v___x_5470_; uint8_t v_isShared_5471_; uint8_t v_isSharedCheck_5484_; 
lean_inc(v_fst_5460_);
v_isSharedCheck_5484_ = !lean_is_exclusive(v_pos_5459_);
if (v_isSharedCheck_5484_ == 0)
{
lean_object* v_unused_5485_; lean_object* v_unused_5486_; 
v_unused_5485_ = lean_ctor_get(v_pos_5459_, 1);
lean_dec(v_unused_5485_);
v_unused_5486_ = lean_ctor_get(v_pos_5459_, 0);
lean_dec(v_unused_5486_);
v___x_5470_ = v_pos_5459_;
v_isShared_5471_ = v_isSharedCheck_5484_;
goto v_resetjp_5469_;
}
else
{
lean_dec(v_pos_5459_);
v___x_5470_ = lean_box(0);
v_isShared_5471_ = v_isSharedCheck_5484_;
goto v_resetjp_5469_;
}
v_resetjp_5469_:
{
lean_object* v___x_5472_; lean_object* v_it_x27_5474_; 
v___x_5472_ = lean_string_utf8_next_fast(v_fst_5460_, v_snd_5461_);
if (v_isShared_5471_ == 0)
{
lean_ctor_set(v___x_5470_, 1, v___x_5472_);
v_it_x27_5474_ = v___x_5470_;
goto v_reusejp_5473_;
}
else
{
lean_object* v_reuseFailAlloc_5483_; 
v_reuseFailAlloc_5483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5483_, 0, v_fst_5460_);
lean_ctor_set(v_reuseFailAlloc_5483_, 1, v___x_5472_);
v_it_x27_5474_ = v_reuseFailAlloc_5483_;
goto v_reusejp_5473_;
}
v_reusejp_5473_:
{
lean_object* v___x_5475_; lean_object* v___x_5476_; 
v___x_5475_ = ((lean_object*)(l_Std_Time_parseModifier___closed__59));
v___x_5476_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__30(v___x_5475_, v_it_x27_5474_);
if (lean_obj_tag(v___x_5476_) == 0)
{
lean_object* v_pos_5477_; lean_object* v_res_5478_; lean_object* v___x_5479_; 
v_pos_5477_ = lean_ctor_get(v___x_5476_, 0);
lean_inc(v_pos_5477_);
v_res_5478_ = lean_ctor_get(v___x_5476_, 1);
lean_inc(v_res_5478_);
lean_dec_ref_known(v___x_5476_, 2);
v___x_5479_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseNumberText(v___f_5455_, v_res_5478_, v_pos_5477_);
if (lean_obj_tag(v___x_5479_) == 0)
{
lean_dec(v_snd_5461_);
return v___x_5479_;
}
else
{
lean_object* v_pos_5480_; 
v_pos_5480_ = lean_ctor_get(v___x_5479_, 0);
lean_inc(v_pos_5480_);
v_snd_5419_ = v_snd_5461_;
v___y_5420_ = v___x_5479_;
v_pos_5421_ = v_pos_5480_;
goto v___jp_5418_;
}
}
else
{
lean_object* v_pos_5481_; lean_object* v_err_5482_; 
v_pos_5481_ = lean_ctor_get(v___x_5476_, 0);
lean_inc(v_pos_5481_);
v_err_5482_ = lean_ctor_get(v___x_5476_, 1);
lean_inc(v_err_5482_);
lean_dec_ref_known(v___x_5476_, 2);
v_snd_5451_ = v_snd_5461_;
v_pos_5452_ = v_pos_5481_;
v_err_5453_ = v_err_5482_;
goto v___jp_5450_;
}
}
}
}
}
else
{
lean_object* v___x_5487_; 
v___x_5487_ = lean_box(0);
v_snd_5451_ = v_snd_5461_;
v_pos_5452_ = v_pos_5459_;
v_err_5453_ = v___x_5487_;
goto v___jp_5450_;
}
}
}
v___jp_5488_:
{
lean_object* v___x_5492_; 
lean_inc_ref(v_pos_5490_);
v___x_5492_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5492_, 0, v_pos_5490_);
lean_ctor_set(v___x_5492_, 1, v_err_5491_);
v_snd_5457_ = v_snd_5489_;
v___y_5458_ = v___x_5492_;
v_pos_5459_ = v_pos_5490_;
goto v___jp_5456_;
}
v___jp_5494_:
{
lean_object* v_fst_5498_; lean_object* v_snd_5499_; uint8_t v_decide_5500_; 
v_fst_5498_ = lean_ctor_get(v_pos_5497_, 0);
v_snd_5499_ = lean_ctor_get(v_pos_5497_, 1);
lean_inc(v_snd_5499_);
v_decide_5500_ = lean_nat_dec_eq(v_snd_5495_, v_snd_5499_);
lean_dec(v_snd_5495_);
if (v_decide_5500_ == 0)
{
lean_dec(v_snd_5499_);
lean_dec_ref(v_pos_5497_);
return v___y_5496_;
}
else
{
lean_object* v___x_5501_; uint8_t v_decide_5502_; 
lean_dec_ref(v___y_5496_);
v___x_5501_ = lean_string_utf8_byte_size(v_fst_5498_);
v_decide_5502_ = lean_nat_dec_eq(v_snd_5499_, v___x_5501_);
if (v_decide_5502_ == 0)
{
uint32_t v___x_5503_; uint32_t v_c_5504_; uint8_t v___x_5505_; 
v___x_5503_ = 68;
v_c_5504_ = lean_string_utf8_get_fast(v_fst_5498_, v_snd_5499_);
v___x_5505_ = lean_uint32_dec_eq(v_c_5504_, v___x_5503_);
if (v___x_5505_ == 0)
{
lean_object* v___x_5506_; 
v___x_5506_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__31___closed__1));
v_snd_5489_ = v_snd_5499_;
v_pos_5490_ = v_pos_5497_;
v_err_5491_ = v___x_5506_;
goto v___jp_5488_;
}
else
{
lean_object* v___x_5508_; uint8_t v_isShared_5509_; uint8_t v_isSharedCheck_5523_; 
lean_inc(v_fst_5498_);
v_isSharedCheck_5523_ = !lean_is_exclusive(v_pos_5497_);
if (v_isSharedCheck_5523_ == 0)
{
lean_object* v_unused_5524_; lean_object* v_unused_5525_; 
v_unused_5524_ = lean_ctor_get(v_pos_5497_, 1);
lean_dec(v_unused_5524_);
v_unused_5525_ = lean_ctor_get(v_pos_5497_, 0);
lean_dec(v_unused_5525_);
v___x_5508_ = v_pos_5497_;
v_isShared_5509_ = v_isSharedCheck_5523_;
goto v_resetjp_5507_;
}
else
{
lean_dec(v_pos_5497_);
v___x_5508_ = lean_box(0);
v_isShared_5509_ = v_isSharedCheck_5523_;
goto v_resetjp_5507_;
}
v_resetjp_5507_:
{
lean_object* v___x_5510_; lean_object* v_it_x27_5512_; 
v___x_5510_ = lean_string_utf8_next_fast(v_fst_5498_, v_snd_5499_);
if (v_isShared_5509_ == 0)
{
lean_ctor_set(v___x_5508_, 1, v___x_5510_);
v_it_x27_5512_ = v___x_5508_;
goto v_reusejp_5511_;
}
else
{
lean_object* v_reuseFailAlloc_5522_; 
v_reuseFailAlloc_5522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5522_, 0, v_fst_5498_);
lean_ctor_set(v_reuseFailAlloc_5522_, 1, v___x_5510_);
v_it_x27_5512_ = v_reuseFailAlloc_5522_;
goto v_reusejp_5511_;
}
v_reusejp_5511_:
{
lean_object* v___x_5513_; lean_object* v___x_5514_; 
v___x_5513_ = ((lean_object*)(l_Std_Time_parseModifier___closed__61));
v___x_5514_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__31(v___x_5513_, v_it_x27_5512_);
if (lean_obj_tag(v___x_5514_) == 0)
{
lean_object* v_pos_5515_; lean_object* v_res_5516_; lean_object* v___x_5517_; lean_object* v___x_5518_; 
v_pos_5515_ = lean_ctor_get(v___x_5514_, 0);
lean_inc(v_pos_5515_);
v_res_5516_ = lean_ctor_get(v___x_5514_, 1);
lean_inc(v_res_5516_);
lean_dec_ref_known(v___x_5514_, 2);
v___x_5517_ = ((lean_object*)(l_Std_Time_parseModifier___closed__62));
v___x_5518_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseMod___redArg(v___f_5493_, v___x_5517_, v_res_5516_, v_pos_5515_);
if (lean_obj_tag(v___x_5518_) == 0)
{
lean_dec(v_snd_5499_);
return v___x_5518_;
}
else
{
lean_object* v_pos_5519_; 
v_pos_5519_ = lean_ctor_get(v___x_5518_, 0);
lean_inc(v_pos_5519_);
v_snd_5457_ = v_snd_5499_;
v___y_5458_ = v___x_5518_;
v_pos_5459_ = v_pos_5519_;
goto v___jp_5456_;
}
}
else
{
lean_object* v_pos_5520_; lean_object* v_err_5521_; 
v_pos_5520_ = lean_ctor_get(v___x_5514_, 0);
lean_inc(v_pos_5520_);
v_err_5521_ = lean_ctor_get(v___x_5514_, 1);
lean_inc(v_err_5521_);
lean_dec_ref_known(v___x_5514_, 2);
v_snd_5489_ = v_snd_5499_;
v_pos_5490_ = v_pos_5520_;
v_err_5491_ = v_err_5521_;
goto v___jp_5488_;
}
}
}
}
}
else
{
lean_object* v___x_5526_; 
v___x_5526_ = lean_box(0);
v_snd_5489_ = v_snd_5499_;
v_pos_5490_ = v_pos_5497_;
v_err_5491_ = v___x_5526_;
goto v___jp_5488_;
}
}
}
v___jp_5527_:
{
lean_object* v___x_5531_; 
lean_inc_ref(v_pos_5529_);
v___x_5531_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5531_, 0, v_pos_5529_);
lean_ctor_set(v___x_5531_, 1, v_err_5530_);
v_snd_5495_ = v_snd_5528_;
v___y_5496_ = v___x_5531_;
v_pos_5497_ = v_pos_5529_;
goto v___jp_5494_;
}
v___jp_5533_:
{
lean_object* v_fst_5537_; lean_object* v_snd_5538_; uint8_t v_decide_5539_; 
v_fst_5537_ = lean_ctor_get(v_pos_5536_, 0);
v_snd_5538_ = lean_ctor_get(v_pos_5536_, 1);
lean_inc(v_snd_5538_);
v_decide_5539_ = lean_nat_dec_eq(v_snd_5534_, v_snd_5538_);
lean_dec(v_snd_5534_);
if (v_decide_5539_ == 0)
{
lean_dec(v_snd_5538_);
lean_dec_ref(v_pos_5536_);
return v___y_5535_;
}
else
{
lean_object* v___x_5540_; uint8_t v_decide_5541_; 
lean_dec_ref(v___y_5535_);
v___x_5540_ = lean_string_utf8_byte_size(v_fst_5537_);
v_decide_5541_ = lean_nat_dec_eq(v_snd_5538_, v___x_5540_);
if (v_decide_5541_ == 0)
{
uint32_t v___x_5542_; uint32_t v_c_5543_; uint8_t v___x_5544_; 
v___x_5542_ = 117;
v_c_5543_ = lean_string_utf8_get_fast(v_fst_5537_, v_snd_5538_);
v___x_5544_ = lean_uint32_dec_eq(v_c_5543_, v___x_5542_);
if (v___x_5544_ == 0)
{
lean_object* v___x_5545_; 
v___x_5545_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__32___closed__1));
v_snd_5528_ = v_snd_5538_;
v_pos_5529_ = v_pos_5536_;
v_err_5530_ = v___x_5545_;
goto v___jp_5527_;
}
else
{
lean_object* v___x_5547_; uint8_t v_isShared_5548_; uint8_t v_isSharedCheck_5561_; 
lean_inc(v_fst_5537_);
v_isSharedCheck_5561_ = !lean_is_exclusive(v_pos_5536_);
if (v_isSharedCheck_5561_ == 0)
{
lean_object* v_unused_5562_; lean_object* v_unused_5563_; 
v_unused_5562_ = lean_ctor_get(v_pos_5536_, 1);
lean_dec(v_unused_5562_);
v_unused_5563_ = lean_ctor_get(v_pos_5536_, 0);
lean_dec(v_unused_5563_);
v___x_5547_ = v_pos_5536_;
v_isShared_5548_ = v_isSharedCheck_5561_;
goto v_resetjp_5546_;
}
else
{
lean_dec(v_pos_5536_);
v___x_5547_ = lean_box(0);
v_isShared_5548_ = v_isSharedCheck_5561_;
goto v_resetjp_5546_;
}
v_resetjp_5546_:
{
lean_object* v___x_5549_; lean_object* v_it_x27_5551_; 
v___x_5549_ = lean_string_utf8_next_fast(v_fst_5537_, v_snd_5538_);
if (v_isShared_5548_ == 0)
{
lean_ctor_set(v___x_5547_, 1, v___x_5549_);
v_it_x27_5551_ = v___x_5547_;
goto v_reusejp_5550_;
}
else
{
lean_object* v_reuseFailAlloc_5560_; 
v_reuseFailAlloc_5560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5560_, 0, v_fst_5537_);
lean_ctor_set(v_reuseFailAlloc_5560_, 1, v___x_5549_);
v_it_x27_5551_ = v_reuseFailAlloc_5560_;
goto v_reusejp_5550_;
}
v_reusejp_5550_:
{
lean_object* v___x_5552_; lean_object* v___x_5553_; 
v___x_5552_ = ((lean_object*)(l_Std_Time_parseModifier___closed__64));
v___x_5553_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__32(v___x_5552_, v_it_x27_5551_);
if (lean_obj_tag(v___x_5553_) == 0)
{
lean_object* v_pos_5554_; lean_object* v_res_5555_; lean_object* v___x_5556_; 
v_pos_5554_ = lean_ctor_get(v___x_5553_, 0);
lean_inc(v_pos_5554_);
v_res_5555_ = lean_ctor_get(v___x_5553_, 1);
lean_inc(v_res_5555_);
lean_dec_ref_known(v___x_5553_, 2);
v___x_5556_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseYear(v___f_5532_, v_res_5555_, v_pos_5554_);
if (lean_obj_tag(v___x_5556_) == 0)
{
lean_dec(v_snd_5538_);
return v___x_5556_;
}
else
{
lean_object* v_pos_5557_; 
v_pos_5557_ = lean_ctor_get(v___x_5556_, 0);
lean_inc(v_pos_5557_);
v_snd_5495_ = v_snd_5538_;
v___y_5496_ = v___x_5556_;
v_pos_5497_ = v_pos_5557_;
goto v___jp_5494_;
}
}
else
{
lean_object* v_pos_5558_; lean_object* v_err_5559_; 
v_pos_5558_ = lean_ctor_get(v___x_5553_, 0);
lean_inc(v_pos_5558_);
v_err_5559_ = lean_ctor_get(v___x_5553_, 1);
lean_inc(v_err_5559_);
lean_dec_ref_known(v___x_5553_, 2);
v_snd_5528_ = v_snd_5538_;
v_pos_5529_ = v_pos_5558_;
v_err_5530_ = v_err_5559_;
goto v___jp_5527_;
}
}
}
}
}
else
{
lean_object* v___x_5564_; 
v___x_5564_ = lean_box(0);
v_snd_5528_ = v_snd_5538_;
v_pos_5529_ = v_pos_5536_;
v_err_5530_ = v___x_5564_;
goto v___jp_5527_;
}
}
}
v___jp_5565_:
{
lean_object* v___x_5569_; 
lean_inc_ref(v_pos_5567_);
v___x_5569_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5569_, 0, v_pos_5567_);
lean_ctor_set(v___x_5569_, 1, v_err_5568_);
v_snd_5534_ = v_snd_5566_;
v___y_5535_ = v___x_5569_;
v_pos_5536_ = v_pos_5567_;
goto v___jp_5533_;
}
v___jp_5571_:
{
lean_object* v_fst_5575_; lean_object* v_snd_5576_; uint8_t v_decide_5577_; 
v_fst_5575_ = lean_ctor_get(v_pos_5574_, 0);
v_snd_5576_ = lean_ctor_get(v_pos_5574_, 1);
lean_inc(v_snd_5576_);
v_decide_5577_ = lean_nat_dec_eq(v_snd_5572_, v_snd_5576_);
lean_dec(v_snd_5572_);
if (v_decide_5577_ == 0)
{
lean_dec(v_snd_5576_);
lean_dec_ref(v_pos_5574_);
return v___y_5573_;
}
else
{
lean_object* v___x_5578_; uint8_t v_decide_5579_; 
lean_dec_ref(v___y_5573_);
v___x_5578_ = lean_string_utf8_byte_size(v_fst_5575_);
v_decide_5579_ = lean_nat_dec_eq(v_snd_5576_, v___x_5578_);
if (v_decide_5579_ == 0)
{
uint32_t v___x_5580_; uint32_t v_c_5581_; uint8_t v___x_5582_; 
v___x_5580_ = 89;
v_c_5581_ = lean_string_utf8_get_fast(v_fst_5575_, v_snd_5576_);
v___x_5582_ = lean_uint32_dec_eq(v_c_5581_, v___x_5580_);
if (v___x_5582_ == 0)
{
lean_object* v___x_5583_; 
v___x_5583_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__33___closed__1));
v_snd_5566_ = v_snd_5576_;
v_pos_5567_ = v_pos_5574_;
v_err_5568_ = v___x_5583_;
goto v___jp_5565_;
}
else
{
lean_object* v___x_5585_; uint8_t v_isShared_5586_; uint8_t v_isSharedCheck_5599_; 
lean_inc(v_fst_5575_);
v_isSharedCheck_5599_ = !lean_is_exclusive(v_pos_5574_);
if (v_isSharedCheck_5599_ == 0)
{
lean_object* v_unused_5600_; lean_object* v_unused_5601_; 
v_unused_5600_ = lean_ctor_get(v_pos_5574_, 1);
lean_dec(v_unused_5600_);
v_unused_5601_ = lean_ctor_get(v_pos_5574_, 0);
lean_dec(v_unused_5601_);
v___x_5585_ = v_pos_5574_;
v_isShared_5586_ = v_isSharedCheck_5599_;
goto v_resetjp_5584_;
}
else
{
lean_dec(v_pos_5574_);
v___x_5585_ = lean_box(0);
v_isShared_5586_ = v_isSharedCheck_5599_;
goto v_resetjp_5584_;
}
v_resetjp_5584_:
{
lean_object* v___x_5587_; lean_object* v_it_x27_5589_; 
v___x_5587_ = lean_string_utf8_next_fast(v_fst_5575_, v_snd_5576_);
if (v_isShared_5586_ == 0)
{
lean_ctor_set(v___x_5585_, 1, v___x_5587_);
v_it_x27_5589_ = v___x_5585_;
goto v_reusejp_5588_;
}
else
{
lean_object* v_reuseFailAlloc_5598_; 
v_reuseFailAlloc_5598_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5598_, 0, v_fst_5575_);
lean_ctor_set(v_reuseFailAlloc_5598_, 1, v___x_5587_);
v_it_x27_5589_ = v_reuseFailAlloc_5598_;
goto v_reusejp_5588_;
}
v_reusejp_5588_:
{
lean_object* v___x_5590_; lean_object* v___x_5591_; 
v___x_5590_ = ((lean_object*)(l_Std_Time_parseModifier___closed__66));
v___x_5591_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__33(v___x_5590_, v_it_x27_5589_);
if (lean_obj_tag(v___x_5591_) == 0)
{
lean_object* v_pos_5592_; lean_object* v_res_5593_; lean_object* v___x_5594_; 
v_pos_5592_ = lean_ctor_get(v___x_5591_, 0);
lean_inc(v_pos_5592_);
v_res_5593_ = lean_ctor_get(v___x_5591_, 1);
lean_inc(v_res_5593_);
lean_dec_ref_known(v___x_5591_, 2);
v___x_5594_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseYear(v___f_5570_, v_res_5593_, v_pos_5592_);
if (lean_obj_tag(v___x_5594_) == 0)
{
lean_dec(v_snd_5576_);
return v___x_5594_;
}
else
{
lean_object* v_pos_5595_; 
v_pos_5595_ = lean_ctor_get(v___x_5594_, 0);
lean_inc(v_pos_5595_);
v_snd_5534_ = v_snd_5576_;
v___y_5535_ = v___x_5594_;
v_pos_5536_ = v_pos_5595_;
goto v___jp_5533_;
}
}
else
{
lean_object* v_pos_5596_; lean_object* v_err_5597_; 
v_pos_5596_ = lean_ctor_get(v___x_5591_, 0);
lean_inc(v_pos_5596_);
v_err_5597_ = lean_ctor_get(v___x_5591_, 1);
lean_inc(v_err_5597_);
lean_dec_ref_known(v___x_5591_, 2);
v_snd_5566_ = v_snd_5576_;
v_pos_5567_ = v_pos_5596_;
v_err_5568_ = v_err_5597_;
goto v___jp_5565_;
}
}
}
}
}
else
{
lean_object* v___x_5602_; 
v___x_5602_ = lean_box(0);
v_snd_5566_ = v_snd_5576_;
v_pos_5567_ = v_pos_5574_;
v_err_5568_ = v___x_5602_;
goto v___jp_5565_;
}
}
}
v___jp_5603_:
{
lean_object* v___x_5607_; 
lean_inc_ref(v_pos_5605_);
v___x_5607_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5607_, 0, v_pos_5605_);
lean_ctor_set(v___x_5607_, 1, v_err_5606_);
v_snd_5572_ = v_snd_5604_;
v___y_5573_ = v___x_5607_;
v_pos_5574_ = v_pos_5605_;
goto v___jp_5571_;
}
v___jp_5609_:
{
lean_object* v_fst_5612_; lean_object* v_snd_5613_; uint8_t v_decide_5614_; 
v_fst_5612_ = lean_ctor_get(v_pos_5611_, 0);
v_snd_5613_ = lean_ctor_get(v_pos_5611_, 1);
lean_inc(v_snd_5613_);
v_decide_5614_ = lean_nat_dec_eq(v_snd_4269_, v_snd_5613_);
lean_dec(v_snd_4269_);
if (v_decide_5614_ == 0)
{
lean_dec(v_snd_5613_);
lean_dec_ref(v_pos_5611_);
return v___y_5610_;
}
else
{
lean_object* v___x_5615_; uint8_t v_decide_5616_; 
lean_dec_ref(v___y_5610_);
v___x_5615_ = lean_string_utf8_byte_size(v_fst_5612_);
v_decide_5616_ = lean_nat_dec_eq(v_snd_5613_, v___x_5615_);
if (v_decide_5616_ == 0)
{
uint32_t v___x_5617_; uint32_t v_c_5618_; uint8_t v___x_5619_; 
v___x_5617_ = 121;
v_c_5618_ = lean_string_utf8_get_fast(v_fst_5612_, v_snd_5613_);
v___x_5619_ = lean_uint32_dec_eq(v_c_5618_, v___x_5617_);
if (v___x_5619_ == 0)
{
lean_object* v___x_5620_; 
v___x_5620_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__34___closed__1));
v_snd_5604_ = v_snd_5613_;
v_pos_5605_ = v_pos_5611_;
v_err_5606_ = v___x_5620_;
goto v___jp_5603_;
}
else
{
lean_object* v___x_5622_; uint8_t v_isShared_5623_; uint8_t v_isSharedCheck_5636_; 
lean_inc(v_fst_5612_);
v_isSharedCheck_5636_ = !lean_is_exclusive(v_pos_5611_);
if (v_isSharedCheck_5636_ == 0)
{
lean_object* v_unused_5637_; lean_object* v_unused_5638_; 
v_unused_5637_ = lean_ctor_get(v_pos_5611_, 1);
lean_dec(v_unused_5637_);
v_unused_5638_ = lean_ctor_get(v_pos_5611_, 0);
lean_dec(v_unused_5638_);
v___x_5622_ = v_pos_5611_;
v_isShared_5623_ = v_isSharedCheck_5636_;
goto v_resetjp_5621_;
}
else
{
lean_dec(v_pos_5611_);
v___x_5622_ = lean_box(0);
v_isShared_5623_ = v_isSharedCheck_5636_;
goto v_resetjp_5621_;
}
v_resetjp_5621_:
{
lean_object* v___x_5624_; lean_object* v_it_x27_5626_; 
v___x_5624_ = lean_string_utf8_next_fast(v_fst_5612_, v_snd_5613_);
if (v_isShared_5623_ == 0)
{
lean_ctor_set(v___x_5622_, 1, v___x_5624_);
v_it_x27_5626_ = v___x_5622_;
goto v_reusejp_5625_;
}
else
{
lean_object* v_reuseFailAlloc_5635_; 
v_reuseFailAlloc_5635_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5635_, 0, v_fst_5612_);
lean_ctor_set(v_reuseFailAlloc_5635_, 1, v___x_5624_);
v_it_x27_5626_ = v_reuseFailAlloc_5635_;
goto v_reusejp_5625_;
}
v_reusejp_5625_:
{
lean_object* v___x_5627_; lean_object* v___x_5628_; 
v___x_5627_ = ((lean_object*)(l_Std_Time_parseModifier___closed__68));
v___x_5628_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Time_parseModifier_spec__34(v___x_5627_, v_it_x27_5626_);
if (lean_obj_tag(v___x_5628_) == 0)
{
lean_object* v_pos_5629_; lean_object* v_res_5630_; lean_object* v___x_5631_; 
v_pos_5629_ = lean_ctor_get(v___x_5628_, 0);
lean_inc(v_pos_5629_);
v_res_5630_ = lean_ctor_get(v___x_5628_, 1);
lean_inc(v_res_5630_);
lean_dec_ref_known(v___x_5628_, 2);
v___x_5631_ = l___private_Std_Time_Format_Modifier_0__Std_Time_parseYear(v___f_5608_, v_res_5630_, v_pos_5629_);
if (lean_obj_tag(v___x_5631_) == 0)
{
lean_dec(v_snd_5613_);
return v___x_5631_;
}
else
{
lean_object* v_pos_5632_; 
v_pos_5632_ = lean_ctor_get(v___x_5631_, 0);
lean_inc(v_pos_5632_);
v_snd_5572_ = v_snd_5613_;
v___y_5573_ = v___x_5631_;
v_pos_5574_ = v_pos_5632_;
goto v___jp_5571_;
}
}
else
{
lean_object* v_pos_5633_; lean_object* v_err_5634_; 
v_pos_5633_ = lean_ctor_get(v___x_5628_, 0);
lean_inc(v_pos_5633_);
v_err_5634_ = lean_ctor_get(v___x_5628_, 1);
lean_inc(v_err_5634_);
lean_dec_ref_known(v___x_5628_, 2);
v_snd_5604_ = v_snd_5613_;
v_pos_5605_ = v_pos_5633_;
v_err_5606_ = v_err_5634_;
goto v___jp_5603_;
}
}
}
}
}
else
{
lean_object* v___x_5639_; 
v___x_5639_ = lean_box(0);
v_snd_5604_ = v_snd_5613_;
v_pos_5605_ = v_pos_5611_;
v_err_5606_ = v___x_5639_;
goto v___jp_5603_;
}
}
}
v___jp_5640_:
{
lean_object* v___x_5643_; 
lean_inc_ref(v_pos_5641_);
v___x_5643_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5643_, 0, v_pos_5641_);
lean_ctor_set(v___x_5643_, 1, v_err_5642_);
v___y_5610_ = v___x_5643_;
v_pos_5611_ = v_pos_5641_;
goto v___jp_5609_;
}
}
}
lean_object* runtime_initialize_Std_Time_Zoned(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Time_Format_Modifier(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Time_Zoned(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Std_Time_instInhabitedText_default = _init_l_Std_Time_instInhabitedText_default();
l_Std_Time_instInhabitedText = _init_l_Std_Time_instInhabitedText();
l_Std_Time_instInhabitedNumber_default = _init_l_Std_Time_instInhabitedNumber_default();
lean_mark_persistent(l_Std_Time_instInhabitedNumber_default);
l_Std_Time_instInhabitedNumber = _init_l_Std_Time_instInhabitedNumber();
lean_mark_persistent(l_Std_Time_instInhabitedNumber);
l_Std_Time_instInhabitedFraction_default = _init_l_Std_Time_instInhabitedFraction_default();
lean_mark_persistent(l_Std_Time_instInhabitedFraction_default);
l_Std_Time_instInhabitedFraction = _init_l_Std_Time_instInhabitedFraction();
lean_mark_persistent(l_Std_Time_instInhabitedFraction);
l_Std_Time_instInhabitedYear_default = _init_l_Std_Time_instInhabitedYear_default();
lean_mark_persistent(l_Std_Time_instInhabitedYear_default);
l_Std_Time_instInhabitedYear = _init_l_Std_Time_instInhabitedYear();
lean_mark_persistent(l_Std_Time_instInhabitedYear);
l_Std_Time_instInhabitedZoneId_default = _init_l_Std_Time_instInhabitedZoneId_default();
l_Std_Time_instInhabitedZoneId = _init_l_Std_Time_instInhabitedZoneId();
l_Std_Time_instInhabitedZoneName_default = _init_l_Std_Time_instInhabitedZoneName_default();
l_Std_Time_instInhabitedZoneName = _init_l_Std_Time_instInhabitedZoneName();
l_Std_Time_instInhabitedOffsetX_default = _init_l_Std_Time_instInhabitedOffsetX_default();
l_Std_Time_instInhabitedOffsetX = _init_l_Std_Time_instInhabitedOffsetX();
l_Std_Time_instInhabitedOffsetO_default = _init_l_Std_Time_instInhabitedOffsetO_default();
l_Std_Time_instInhabitedOffsetO = _init_l_Std_Time_instInhabitedOffsetO();
l_Std_Time_instInhabitedOffsetZ_default = _init_l_Std_Time_instInhabitedOffsetZ_default();
l_Std_Time_instInhabitedOffsetZ = _init_l_Std_Time_instInhabitedOffsetZ();
l_Std_Time_instInhabitedDayPeriod_default = _init_l_Std_Time_instInhabitedDayPeriod_default();
l_Std_Time_instInhabitedDayPeriod = _init_l_Std_Time_instInhabitedDayPeriod();
l_Std_Time_instInhabitedExtendedDayPeriod_default = _init_l_Std_Time_instInhabitedExtendedDayPeriod_default();
l_Std_Time_instInhabitedExtendedDayPeriod = _init_l_Std_Time_instInhabitedExtendedDayPeriod();
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Time_Format_Modifier(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Time_Zoned(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Time_Format_Modifier(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Time_Zoned(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Time_Format_Modifier(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Time_Format_Modifier(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Time_Format_Modifier(builtin);
}
#ifdef __cplusplus
}
#endif
