// Lean compiler output
// Module: Std.Time.Format.Basic
// Imports: public import Std.Time.Zoned public import Std.Time.Format.Modifier public import Std.Time.Format.DateFormat import Init.Data.String.TakeDrop import Init.Data.String.Search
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Std_Time_parseModifier(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Std_Internal_Parsec_String_Parser_run___redArg(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Std_Time_DateFormat_enUS;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Std_Internal_Parsec_String_pstring(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Int_repr(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* l_Rat_ofInt(lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
extern lean_object* l_Std_Time_TimeZone_Offset_zero;
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_usize_to_nat(size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_String_Slice_toNatImpl_x21(lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
uint8_t l_Std_Time_Weekday_ofOrdinal(lean_object*);
lean_object* l_Std_Time_Weekday_toOrdinal(uint8_t);
lean_object* lean_int_sub(lean_object*, lean_object*);
lean_object* lean_int_emod(lean_object*, lean_object*);
extern lean_object* l_Std_Time_TimeZone_GMT;
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* l_Int_toNat(lean_object*);
lean_object* l_String_Slice_Pos_nextn(lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
lean_object* l_Std_Time_PlainTime_ofNanoseconds(lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* l_Std_Time_TimeZone_Offset_toIsoString(lean_object*, uint8_t);
lean_object* lean_int_div(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_prevn(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Std_Time_HourMarker_toAbsolute(uint8_t, lean_object*);
lean_object* l_Std_Time_PlainDateTime_toWallTime(lean_object*);
lean_object* l_Std_Time_TimeZone_ZoneRules_findLocalTimeTypeForWallTime(lean_object*, lean_object*);
lean_object* l_Std_Time_TimeZone_LocalTimeType_getTimeZone(lean_object*);
lean_object* lean_mk_thunk(lean_object*);
lean_object* l_Std_Time_Duration_ofNanoseconds(lean_object*);
lean_object* l_Std_Time_Second_instOfNatOrdinal(uint8_t, lean_object*);
lean_object* l_Std_Time_ValidDate_ofOrdinal(uint8_t, lean_object*);
lean_object* lean_int_mod(lean_object*, lean_object*);
lean_object* l_Std_Time_PlainDate_startOfWeekBasedYear(lean_object*, uint8_t, lean_object*);
lean_object* l_Std_Time_PlainDate_toEpochDay(lean_object*);
lean_object* l_Std_Time_PlainDate_ofEpochDay(lean_object*);
lean_object* l_Std_Time_PlainDate_weekYear(lean_object*, uint8_t, lean_object*);
lean_object* l_Std_Time_Month_Ordinal_days(uint8_t, lean_object*);
extern lean_object* l_Std_Time_instInhabitedDateTime;
lean_object* l_Std_Time_PlainDateTime_ofWallTime(lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Std_Time_Year_Offset_era(lean_object*);
lean_object* l_Std_Time_PlainDate_dayOfYear(lean_object*);
lean_object* l_Std_Time_PlainDate_quarter(lean_object*);
lean_object* l_Std_Time_PlainDate_weekOfYear(lean_object*, uint8_t, lean_object*);
lean_object* l_Std_Time_PlainDate_weekOfMonth(lean_object*, uint8_t);
uint8_t l_Std_Time_PlainDate_weekday(lean_object*);
lean_object* l_Std_Time_PlainDate_alignedWeekOfMonth(lean_object*);
uint8_t l_Std_Time_HourMarker_ofOrdinal(lean_object*);
lean_object* l_Std_Time_Hour_Ordinal_toRelative(lean_object*);
lean_object* l_Std_Time_Hour_Ordinal_shiftTo1BasedHour(lean_object*);
lean_object* l_Std_Time_PlainTime_toMilliseconds(lean_object*);
lean_object* l_Std_Time_PlainTime_toNanoseconds(lean_object*);
lean_object* l_Std_Time_TimeZone_ZoneRules_timezoneAt(lean_object*, lean_object*);
lean_object* lean_thunk_get_own(lean_object*);
lean_object* l_String_quote(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* l_Std_Time_instReprModifier_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_FormatPart_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_FormatPart_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_FormatPart_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_FormatPart_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_FormatPart_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_FormatPart_string_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_FormatPart_string_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_FormatPart_modifier_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_FormatPart_modifier_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Time_instReprFormatPart_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Std.Time.FormatPart.string"};
static const lean_object* l_Std_Time_instReprFormatPart_repr___closed__0 = (const lean_object*)&l_Std_Time_instReprFormatPart_repr___closed__0_value;
static const lean_ctor_object l_Std_Time_instReprFormatPart_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprFormatPart_repr___closed__0_value)}};
static const lean_object* l_Std_Time_instReprFormatPart_repr___closed__1 = (const lean_object*)&l_Std_Time_instReprFormatPart_repr___closed__1_value;
static const lean_ctor_object l_Std_Time_instReprFormatPart_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprFormatPart_repr___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprFormatPart_repr___closed__2 = (const lean_object*)&l_Std_Time_instReprFormatPart_repr___closed__2_value;
static lean_once_cell_t l_Std_Time_instReprFormatPart_repr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instReprFormatPart_repr___closed__3;
static lean_once_cell_t l_Std_Time_instReprFormatPart_repr___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instReprFormatPart_repr___closed__4;
static const lean_string_object l_Std_Time_instReprFormatPart_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Std.Time.FormatPart.modifier"};
static const lean_object* l_Std_Time_instReprFormatPart_repr___closed__5 = (const lean_object*)&l_Std_Time_instReprFormatPart_repr___closed__5_value;
static const lean_ctor_object l_Std_Time_instReprFormatPart_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Time_instReprFormatPart_repr___closed__5_value)}};
static const lean_object* l_Std_Time_instReprFormatPart_repr___closed__6 = (const lean_object*)&l_Std_Time_instReprFormatPart_repr___closed__6_value;
static const lean_ctor_object l_Std_Time_instReprFormatPart_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Time_instReprFormatPart_repr___closed__6_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Time_instReprFormatPart_repr___closed__7 = (const lean_object*)&l_Std_Time_instReprFormatPart_repr___closed__7_value;
LEAN_EXPORT lean_object* l_Std_Time_instReprFormatPart_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instReprFormatPart_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Time_instReprFormatPart___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_instReprFormatPart_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_instReprFormatPart___closed__0 = (const lean_object*)&l_Std_Time_instReprFormatPart___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Time_instReprFormatPart = (const lean_object*)&l_Std_Time_instReprFormatPart___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Time_instCoeStringFormatPart___lam__0(lean_object*);
static const lean_closure_object l_Std_Time_instCoeStringFormatPart___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_instCoeStringFormatPart___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_instCoeStringFormatPart___closed__0 = (const lean_object*)&l_Std_Time_instCoeStringFormatPart___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Time_instCoeStringFormatPart = (const lean_object*)&l_Std_Time_instCoeStringFormatPart___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Time_instCoeModifierFormatPart___lam__0(lean_object*);
static const lean_closure_object l_Std_Time_instCoeModifierFormatPart___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_instCoeModifierFormatPart___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_instCoeModifierFormatPart___closed__0 = (const lean_object*)&l_Std_Time_instCoeModifierFormatPart___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Time_instCoeModifierFormatPart = (const lean_object*)&l_Std_Time_instCoeModifierFormatPart___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Time_Awareness_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Awareness_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Awareness_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Awareness_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Awareness_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Awareness_only_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Awareness_only_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Awareness_any_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Awareness_any_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Awareness_instCoeTimeZone___lam__0(lean_object*);
static const lean_closure_object l_Std_Time_Awareness_instCoeTimeZone___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_Awareness_instCoeTimeZone___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_Awareness_instCoeTimeZone___closed__0 = (const lean_object*)&l_Std_Time_Awareness_instCoeTimeZone___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Time_Awareness_instCoeTimeZone = (const lean_object*)&l_Std_Time_Awareness_instCoeTimeZone___closed__0_value;
static lean_once_cell_t l_Std_Time_instInhabitedFormatConfig_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instInhabitedFormatConfig_default___closed__0;
LEAN_EXPORT lean_object* l_Std_Time_instInhabitedFormatConfig_default;
LEAN_EXPORT lean_object* l_Std_Time_instInhabitedFormatConfig;
static lean_once_cell_t l_Std_Time_instInhabitedGenericFormat_default___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instInhabitedGenericFormat_default___redArg___closed__0;
LEAN_EXPORT lean_object* l_Std_Time_instInhabitedGenericFormat_default___redArg();
LEAN_EXPORT lean_object* l_Std_Time_instInhabitedGenericFormat_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_Time_instInhabitedGenericFormat_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_instInhabitedGenericFormat_default___closed__0;
LEAN_EXPORT lean_object* l_Std_Time_instInhabitedGenericFormat_default(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instInhabitedGenericFormat_default___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instInhabitedGenericFormat___redArg();
LEAN_EXPORT lean_object* l_Std_Time_instInhabitedGenericFormat___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instInhabitedGenericFormat(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_instInhabitedGenericFormat___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Functor_mapRev___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Functor_mapRev___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "condition not satisfied"};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0_spec__0___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0_spec__0___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0_spec__0___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0_spec__0___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0(lean_object*, lean_object*);
static const lean_string_object l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: '\"'"};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___closed__0_value;
static const lean_ctor_object l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___closed__0_value)}};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___closed__1 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___closed__1_value;
static const lean_string_object l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___closed__2 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___closed__2_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1(uint32_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__2_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__2(lean_object*, lean_object*);
static const lean_string_object l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: '''"};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__0___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__0___closed__0_value;
static const lean_ctor_object l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__0___closed__0_value)}};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__0___closed__1 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__0(uint32_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__2(uint32_t, uint32_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__3(uint32_t);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__3___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__4(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__0___boxed__const__1;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__0;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__1___boxed__const__1;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__1;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__2;
static const lean_string_object l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: '\\'"};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__3 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__3_value;
static const lean_ctor_object l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__3_value)}};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__4 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__4_value;
static const lean_closure_object l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__3___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__5 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__5_value;
static const lean_closure_object l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__4, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__6 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__6_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_specParser_spec__0(lean_object*, lean_object*);
static const lean_array_object l___private_Std_Time_Format_Basic_0__Std_Time_specParser___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_specParser___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_specParser___closed__0_value;
static const lean_string_object l___private_Std_Time_Format_Basic_0__Std_Time_specParser___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "expected end of input"};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_specParser___closed__1 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_specParser___closed__1_value;
static const lean_ctor_object l___private_Std_Time_Format_Basic_0__Std_Time_specParser___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_specParser___closed__1_value)}};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_specParser___closed__2 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_specParser___closed__2_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_specParser(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii_spec__1(uint32_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii(lean_object*, uint32_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_rightPadAscii(lean_object*, uint32_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_rightPadAscii___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Std_Time_Format_Basic_0__Std_Time_pad_spec__0(lean_object*, lean_object*);
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0;
static const lean_string_object l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "-"};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__1 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_pad(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_pad___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_padFourDigitYear___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_padFourDigitYear___closed__0;
static const lean_string_object l___private_Std_Time_Format_Basic_0__Std_Time_padFourDigitYear___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "+"};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_padFourDigitYear___closed__1 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_padFourDigitYear___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_padFourDigitYear(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_padFourDigitYear___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_monthNames(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_monthNames___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_weekdayNames(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_weekdayNames___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_eraNames(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_eraNames___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_quarterNames(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_quarterNames___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_markerNames(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_markerNames___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_dayPeriodNames(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_dayPeriodNames___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_extendedDayPeriodNames(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_extendedDayPeriodNames___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_monthIndex___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_monthIndex___closed__0;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_monthIndex(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_monthIndex___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Std_Time_Format_Basic_0__Std_Time_monthOfIndex_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_monthOfIndex(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_weekdayIndex(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_weekdayIndex___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Time_Format_Basic_0__Std_Time_weekdayOfIndex(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_weekdayOfIndex___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_eraIndex(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_eraIndex___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Time_Format_Basic_0__Std_Time_eraOfIndex(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_eraOfIndex___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_quarterIndex(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_quarterIndex___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_quarterOfIndex(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_markerIndex(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_markerIndex___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Time_Format_Basic_0__Std_Time_markerOfIndex(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_markerOfIndex___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_dayPeriodIndex(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_dayPeriodIndex___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Time_Format_Basic_0__Std_Time_dayPeriodOfIndex(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_dayPeriodOfIndex___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_extendedDayPeriodIndex(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_extendedDayPeriodIndex___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Time_Format_Basic_0__Std_Time_extendedDayPeriodOfIndex(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_extendedDayPeriodOfIndex___boxed(lean_object*);
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_dropSeconds___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_dropSeconds___closed__0;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_dropSeconds(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_dropSeconds___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Std_Time_Format_Basic_0__Std_Time_dropSeconds_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_formatOffsetX(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_formatOffsetX___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Std_Time_Format_Basic_0__Std_Time_formatGmtOffset___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "GMT"};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_formatGmtOffset___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_formatGmtOffset___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_formatGmtOffset(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_zoneLabel(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_zoneLabel___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Time_classifyDayPeriod___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_classifyDayPeriod___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Std_Time_classifyDayPeriod___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_classifyDayPeriod___closed__0;
LEAN_EXPORT uint8_t l_Std_Time_classifyDayPeriod(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_classifyDayPeriod___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Std_Time_classifyExtendedDayPeriod___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_classifyExtendedDayPeriod___closed__0;
static lean_once_cell_t l_Std_Time_classifyExtendedDayPeriod___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_classifyExtendedDayPeriod___closed__1;
static lean_once_cell_t l_Std_Time_classifyExtendedDayPeriod___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_classifyExtendedDayPeriod___closed__2;
LEAN_EXPORT uint8_t l_Std_Time_classifyExtendedDayPeriod(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_classifyExtendedDayPeriod___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_cast___at___00__private_Std_Time_Format_Basic_0__Std_Time_formatWith_spec__0(lean_object*);
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__1;
static const lean_string_object l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "unk"};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__2 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__2_value;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__3;
static const lean_string_object l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__4 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__4_value;
static const lean_string_object l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "Z"};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__5 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__5_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_formatWith(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__0;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__1;
static const lean_ctor_object l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__2_value)}};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__2 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__2_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "no match"};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols___redArg___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols___redArg___closed__0_value;
static const lean_ctor_object l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols___redArg___closed__0_value)}};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols___redArg___closed__1 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols___redArg___closed__1_value;
static const lean_closure_object l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols___redArg___lam__0, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols___redArg___closed__0_value)} };
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols___redArg___closed__2 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols___redArg___closed__2_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseName_spec__0___redArg(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseName_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseName(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseName___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseName_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseName_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_parseMonthShort(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_exactlyChars_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_exactlyChars_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_exactlyChars(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_exactlyChars___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseSigned(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseNum_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseNum(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseAtLeastNum___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseAtLeastNum_spec__0(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Time_Format_Basic_0__Std_Time_parseAtLeastNum___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Time_Format_Basic_0__Std_Time_parseAtLeastNum___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseAtLeastNum___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseAtLeastNum___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseAtLeastNum(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseAtLeastNum___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFlexibleNum(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_digitRunLength(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseVarWidthNum(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseVarWidthNum___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "expected: +"};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___closed__0_value;
static const lean_ctor_object l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___closed__0_value)}};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___closed__1 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___closed__1_value;
static const lean_string_object l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: '-'"};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___closed__2 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___closed__2_value;
static const lean_ctor_object l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___closed__2_value)}};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___closed__3 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___closed__3_value;
static const lean_string_object l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: '+'"};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___closed__4 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___closed__4_value;
static const lean_ctor_object l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___closed__4_value)}};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___closed__5 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___closed__5_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFractionNum(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFractionNum___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseIdentifier_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseIdentifier_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseIdentifier(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseZoneId(lean_object*);
static const lean_string_object l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "need a natural number in the interval of "};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded___closed__0_value;
static const lean_string_object l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " to "};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded___closed__1 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOneOrTwoNum(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_yes_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_yes_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_yes_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_yes_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_no_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_no_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_no_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_no_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_optional_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_optional_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_optional_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_optional_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "expected: ':'"};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__0___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__0___closed__0_value;
static const lean_ctor_object l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__0___closed__0_value)}};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__0___closed__1 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__0___boxed__const__1;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__2(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "invalid hour offset: "};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__0_value;
static const lean_string_object l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = ". Must be between 0 and 23."};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__1 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__1_value;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__2;
static const lean_closure_object l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__1, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__3 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__3_value;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__4;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__5;
static const lean_string_object l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "invalid second offset: "};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__6 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__6_value;
static const lean_string_object l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = ". Must be between 0 and 59."};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__7 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__7_value;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__8;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__9;
static const lean_string_object l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "invalid minute offset: "};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__10 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__10_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset(uint8_t, uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffsetX(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffsetX___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseGmtOffset(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseGmtOffset___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Time_Format_Basic_0__Std_Time_isNumericModifier(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_isNumericModifier___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_fixedDigits_covering(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_fixedDigits_covering___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Time_Format_Basic_0__Std_Time_fixedDigits___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_fixedDigits___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_fixedDigits___closed__0_value;
static const lean_ctor_object l___private_Std_Time_Format_Basic_0__Std_Time_fixedDigits___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1))}};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_fixedDigits___closed__1 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_fixedDigits___closed__1_value;
static const lean_ctor_object l___private_Std_Time_Format_Basic_0__Std_Time_fixedDigits___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(9) << 1) | 1))}};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_fixedDigits___closed__2 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_fixedDigits___closed__2_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_fixedDigits(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseField(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseField___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Time_Format_Basic_0__Std_Time_reservedDigits___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_reservedDigits___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_reservedDigits___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_reservedDigits(lean_object*);
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__0;
static const lean_string_object l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "need a natural number in the interval of 1 to 7"};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__1 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__1_value;
static const lean_ctor_object l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__1_value)}};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__2 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__2_value;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__3;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__4;
static const lean_closure_object l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Time_Format_Basic_0__Std_Time_parseFlexibleNum, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(9) << 1) | 1))} };
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__5 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__5_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseWith(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_FormatType_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_FormatType_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_insert(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_convertYearAndEra(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_convertYearAndEra___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_markerOfDayPeriod(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_markerOfDayPeriod___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_markerOfExtendedDayPeriod(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_markerOfExtendedDayPeriod___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_offsetOfZoneId_x3f___lam__0(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_offsetOfZoneId_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_offsetOfZoneId_x3f___lam__0, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_formatGmtOffset___closed__0_value)} };
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_offsetOfZoneId_x3f___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_offsetOfZoneId_x3f___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_offsetOfZoneId_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_ofWeekDate(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_ofWeekDate___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findSome_x3f___at___00__private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_ofWeekYearMonthDay_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findSome_x3f___at___00__private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_ofWeekYearMonthDay_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_ofWeekYearMonthDay(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_ofWeekYearMonthDay___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__0;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__1;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__2;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__3;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__4;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__5;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__6;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__7;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__8;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__9;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__10;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__11;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__12;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__13;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__14;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__15;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__16;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__2(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__3(lean_object*, lean_object*);
static const lean_array_object l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__0_value;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__1;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__2;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__3;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__4;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__5;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__6;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__7;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__8;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__9;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__10;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__11;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__12;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__13;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__14;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__15;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__16;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__17;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__18;
static lean_once_cell_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__19;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_parseWithDate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_spec___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_spec(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_spec___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_Time_GenericFormat_spec_x21_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_Time_GenericFormat_spec_x21_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_Time_GenericFormat_spec_x21_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_Time_GenericFormat_spec_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Std.Time.Format.Basic"};
static const lean_object* l_Std_Time_GenericFormat_spec_x21___closed__0 = (const lean_object*)&l_Std_Time_GenericFormat_spec_x21___closed__0_value;
static const lean_string_object l_Std_Time_GenericFormat_spec_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Std.Time.GenericFormat.spec!"};
static const lean_object* l_Std_Time_GenericFormat_spec_x21___closed__1 = (const lean_object*)&l_Std_Time_GenericFormat_spec_x21___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_spec_x21(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_spec_x21___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_parser_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "could not parse the date"};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_parser_go___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_parser_go___closed__0_value;
static const lean_ctor_object l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_parser_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_parser_go___closed__0_value)}};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_parser_go___closed__1 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_parser_go___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_parser_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_parser___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*37 + 0, .m_other = 37, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_parser___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_parser___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_parser(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_builderParser_go___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "invalid date."};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_builderParser_go___redArg___closed__0 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_builderParser_go___redArg___closed__0_value;
static const lean_ctor_object l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_builderParser_go___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_builderParser_go___redArg___closed__0_value)}};
static const lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_builderParser_go___redArg___closed__1 = (const lean_object*)&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_builderParser_go___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_builderParser_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_builderParser_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_builderParser___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_builderParser(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_parse___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_parse(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_Time_GenericFormat_parse_x21_spec__0(lean_object*);
static const lean_string_object l_Std_Time_GenericFormat_parse_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Std.Time.GenericFormat.parse!"};
static const lean_object* l_Std_Time_GenericFormat_parse_x21___closed__0 = (const lean_object*)&l_Std_Time_GenericFormat_parse_x21___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_parse_x21(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_parseBuilder___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_parseBuilder___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_parseBuilder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_parseBuilder___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Time_GenericFormat_parseBuilder_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.Time.GenericFormat.parseBuilder!"};
static const lean_object* l_Std_Time_GenericFormat_parseBuilder_x21___redArg___closed__0 = (const lean_object*)&l_Std_Time_GenericFormat_parseBuilder_x21___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_parseBuilder_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_parseBuilder_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_parseBuilder_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_parseBuilder_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_formatGeneric_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_formatGeneric___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_formatGeneric(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_formatGeneric___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_formatParts___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_formatParts(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_formatParts___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_format___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_format___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_format(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_formatBuilder_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_formatBuilder_go___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_formatBuilder___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_formatBuilder(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_formatBuilder___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_FormatPart_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_FormatPart_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Std_Time_FormatPart_ctorIdx___impl(v_x_3_);
lean_dec_ref(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_FormatPart_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
lean_object* v_val_7_; lean_object* v___x_8_; 
v_val_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc_ref(v_val_7_);
lean_dec_ref(v_t_5_);
v___x_8_ = lean_apply_1(v_k_6_, v_val_7_);
return v___x_8_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_FormatPart_ctorElim(lean_object* v_motive_9_, lean_object* v_ctorIdx_10_, lean_object* v_t_11_, lean_object* v_h_12_, lean_object* v_k_13_){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = l_Std_Time_FormatPart_ctorElim___redArg(v_t_11_, v_k_13_);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_FormatPart_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
lean_object* v_res_20_; 
v_res_20_ = l_Std_Time_FormatPart_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_17_, v_h_18_, v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_20_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_FormatPart_string_elim___redArg(lean_object* v_t_21_, lean_object* v_string_22_){
_start:
{
lean_object* v___x_23_; 
v___x_23_ = l_Std_Time_FormatPart_ctorElim___redArg(v_t_21_, v_string_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_FormatPart_string_elim(lean_object* v_motive_24_, lean_object* v_t_25_, lean_object* v_h_26_, lean_object* v_string_27_){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = l_Std_Time_FormatPart_ctorElim___redArg(v_t_25_, v_string_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_FormatPart_modifier_elim___redArg(lean_object* v_t_29_, lean_object* v_modifier_30_){
_start:
{
lean_object* v___x_31_; 
v___x_31_ = l_Std_Time_FormatPart_ctorElim___redArg(v_t_29_, v_modifier_30_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_FormatPart_modifier_elim(lean_object* v_motive_32_, lean_object* v_t_33_, lean_object* v_h_34_, lean_object* v_modifier_35_){
_start:
{
lean_object* v___x_36_; 
v___x_36_ = l_Std_Time_FormatPart_ctorElim___redArg(v_t_33_, v_modifier_35_);
return v___x_36_;
}
}
static lean_object* _init_l_Std_Time_instReprFormatPart_repr___closed__3(void){
_start:
{
lean_object* v___x_43_; lean_object* v___x_44_; 
v___x_43_ = lean_unsigned_to_nat(2u);
v___x_44_ = lean_nat_to_int(v___x_43_);
return v___x_44_;
}
}
static lean_object* _init_l_Std_Time_instReprFormatPart_repr___closed__4(void){
_start:
{
lean_object* v___x_45_; lean_object* v___x_46_; 
v___x_45_ = lean_unsigned_to_nat(1u);
v___x_46_ = lean_nat_to_int(v___x_45_);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprFormatPart_repr(lean_object* v_x_53_, lean_object* v_prec_54_){
_start:
{
if (lean_obj_tag(v_x_53_) == 0)
{
lean_object* v_val_55_; lean_object* v___x_57_; uint8_t v_isShared_58_; uint8_t v_isSharedCheck_75_; 
v_val_55_ = lean_ctor_get(v_x_53_, 0);
v_isSharedCheck_75_ = !lean_is_exclusive(v_x_53_);
if (v_isSharedCheck_75_ == 0)
{
v___x_57_ = v_x_53_;
v_isShared_58_ = v_isSharedCheck_75_;
goto v_resetjp_56_;
}
else
{
lean_inc(v_val_55_);
lean_dec(v_x_53_);
v___x_57_ = lean_box(0);
v_isShared_58_ = v_isSharedCheck_75_;
goto v_resetjp_56_;
}
v_resetjp_56_:
{
lean_object* v___y_60_; lean_object* v___x_71_; uint8_t v___x_72_; 
v___x_71_ = lean_unsigned_to_nat(1024u);
v___x_72_ = lean_nat_dec_le(v___x_71_, v_prec_54_);
if (v___x_72_ == 0)
{
lean_object* v___x_73_; 
v___x_73_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__3, &l_Std_Time_instReprFormatPart_repr___closed__3_once, _init_l_Std_Time_instReprFormatPart_repr___closed__3);
v___y_60_ = v___x_73_;
goto v___jp_59_;
}
else
{
lean_object* v___x_74_; 
v___x_74_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___y_60_ = v___x_74_;
goto v___jp_59_;
}
v___jp_59_:
{
lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_64_; 
v___x_61_ = ((lean_object*)(l_Std_Time_instReprFormatPart_repr___closed__2));
v___x_62_ = l_String_quote(v_val_55_);
if (v_isShared_58_ == 0)
{
lean_ctor_set_tag(v___x_57_, 3);
lean_ctor_set(v___x_57_, 0, v___x_62_);
v___x_64_ = v___x_57_;
goto v_reusejp_63_;
}
else
{
lean_object* v_reuseFailAlloc_70_; 
v_reuseFailAlloc_70_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_70_, 0, v___x_62_);
v___x_64_ = v_reuseFailAlloc_70_;
goto v_reusejp_63_;
}
v_reusejp_63_:
{
lean_object* v___x_65_; lean_object* v___x_66_; uint8_t v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; 
v___x_65_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_65_, 0, v___x_61_);
lean_ctor_set(v___x_65_, 1, v___x_64_);
lean_inc(v___y_60_);
v___x_66_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_66_, 0, v___y_60_);
lean_ctor_set(v___x_66_, 1, v___x_65_);
v___x_67_ = 0;
v___x_68_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_68_, 0, v___x_66_);
lean_ctor_set_uint8(v___x_68_, sizeof(void*)*1, v___x_67_);
v___x_69_ = l_Repr_addAppParen(v___x_68_, v_prec_54_);
return v___x_69_;
}
}
}
}
else
{
lean_object* v_modifier_76_; lean_object* v___y_78_; lean_object* v___x_87_; uint8_t v___x_88_; 
v_modifier_76_ = lean_ctor_get(v_x_53_, 0);
lean_inc_ref(v_modifier_76_);
lean_dec_ref_known(v_x_53_, 1);
v___x_87_ = lean_unsigned_to_nat(1024u);
v___x_88_ = lean_nat_dec_le(v___x_87_, v_prec_54_);
if (v___x_88_ == 0)
{
lean_object* v___x_89_; 
v___x_89_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__3, &l_Std_Time_instReprFormatPart_repr___closed__3_once, _init_l_Std_Time_instReprFormatPart_repr___closed__3);
v___y_78_ = v___x_89_;
goto v___jp_77_;
}
else
{
lean_object* v___x_90_; 
v___x_90_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___y_78_ = v___x_90_;
goto v___jp_77_;
}
v___jp_77_:
{
lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; uint8_t v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; 
v___x_79_ = ((lean_object*)(l_Std_Time_instReprFormatPart_repr___closed__7));
v___x_80_ = lean_unsigned_to_nat(1024u);
v___x_81_ = l_Std_Time_instReprModifier_repr(v_modifier_76_, v___x_80_);
v___x_82_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_82_, 0, v___x_79_);
lean_ctor_set(v___x_82_, 1, v___x_81_);
lean_inc(v___y_78_);
v___x_83_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_83_, 0, v___y_78_);
lean_ctor_set(v___x_83_, 1, v___x_82_);
v___x_84_ = 0;
v___x_85_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_85_, 0, v___x_83_);
lean_ctor_set_uint8(v___x_85_, sizeof(void*)*1, v___x_84_);
v___x_86_ = l_Repr_addAppParen(v___x_85_, v_prec_54_);
return v___x_86_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_instReprFormatPart_repr___boxed(lean_object* v_x_91_, lean_object* v_prec_92_){
_start:
{
lean_object* v_res_93_; 
v_res_93_ = l_Std_Time_instReprFormatPart_repr(v_x_91_, v_prec_92_);
lean_dec(v_prec_92_);
return v_res_93_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instCoeStringFormatPart___lam__0(lean_object* v_val_96_){
_start:
{
lean_object* v___x_97_; 
v___x_97_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_97_, 0, v_val_96_);
return v___x_97_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instCoeModifierFormatPart___lam__0(lean_object* v_modifier_100_){
_start:
{
lean_object* v___x_101_; 
v___x_101_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_101_, 0, v_modifier_100_);
return v___x_101_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Awareness_ctorIdx___impl(lean_object* v_x_104_){
_start:
{
lean_object* v___x_105_; 
v___x_105_ = lean_obj_tag_nat(v_x_104_);
return v___x_105_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Awareness_ctorIdx___impl___boxed(lean_object* v_x_106_){
_start:
{
lean_object* v_res_107_; 
v_res_107_ = l_Std_Time_Awareness_ctorIdx___impl(v_x_106_);
lean_dec(v_x_106_);
return v_res_107_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Awareness_ctorElim___redArg(lean_object* v_t_108_, lean_object* v_k_109_){
_start:
{
if (lean_obj_tag(v_t_108_) == 0)
{
lean_object* v_a_110_; lean_object* v___x_111_; 
v_a_110_ = lean_ctor_get(v_t_108_, 0);
lean_inc_ref(v_a_110_);
lean_dec_ref_known(v_t_108_, 1);
v___x_111_ = lean_apply_1(v_k_109_, v_a_110_);
return v___x_111_;
}
else
{
return v_k_109_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Awareness_ctorElim(lean_object* v_motive_112_, lean_object* v_ctorIdx_113_, lean_object* v_t_114_, lean_object* v_h_115_, lean_object* v_k_116_){
_start:
{
lean_object* v___x_117_; 
v___x_117_ = l_Std_Time_Awareness_ctorElim___redArg(v_t_114_, v_k_116_);
return v___x_117_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Awareness_ctorElim___boxed(lean_object* v_motive_118_, lean_object* v_ctorIdx_119_, lean_object* v_t_120_, lean_object* v_h_121_, lean_object* v_k_122_){
_start:
{
lean_object* v_res_123_; 
v_res_123_ = l_Std_Time_Awareness_ctorElim(v_motive_118_, v_ctorIdx_119_, v_t_120_, v_h_121_, v_k_122_);
lean_dec(v_ctorIdx_119_);
return v_res_123_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Awareness_only_elim___redArg(lean_object* v_t_124_, lean_object* v_only_125_){
_start:
{
lean_object* v___x_126_; 
v___x_126_ = l_Std_Time_Awareness_ctorElim___redArg(v_t_124_, v_only_125_);
return v___x_126_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Awareness_only_elim(lean_object* v_motive_127_, lean_object* v_t_128_, lean_object* v_h_129_, lean_object* v_only_130_){
_start:
{
lean_object* v___x_131_; 
v___x_131_ = l_Std_Time_Awareness_ctorElim___redArg(v_t_128_, v_only_130_);
return v___x_131_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Awareness_any_elim___redArg(lean_object* v_t_132_, lean_object* v_any_133_){
_start:
{
lean_object* v___x_134_; 
v___x_134_ = l_Std_Time_Awareness_ctorElim___redArg(v_t_132_, v_any_133_);
return v___x_134_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Awareness_any_elim(lean_object* v_motive_135_, lean_object* v_t_136_, lean_object* v_h_137_, lean_object* v_any_138_){
_start:
{
lean_object* v___x_139_; 
v___x_139_ = l_Std_Time_Awareness_ctorElim___redArg(v_t_136_, v_any_138_);
return v___x_139_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Awareness_instCoeTimeZone___lam__0(lean_object* v_a_140_){
_start:
{
lean_object* v___x_141_; 
v___x_141_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_141_, 0, v_a_140_);
return v___x_141_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedFormatConfig_default___closed__0(void){
_start:
{
lean_object* v___x_144_; uint8_t v___x_145_; lean_object* v___x_146_; 
v___x_144_ = l_Std_Time_DateFormat_enUS;
v___x_145_ = 0;
v___x_146_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_146_, 0, v___x_144_);
lean_ctor_set_uint8(v___x_146_, sizeof(void*)*1, v___x_145_);
return v___x_146_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedFormatConfig_default(void){
_start:
{
lean_object* v___x_147_; 
v___x_147_ = lean_obj_once(&l_Std_Time_instInhabitedFormatConfig_default___closed__0, &l_Std_Time_instInhabitedFormatConfig_default___closed__0_once, _init_l_Std_Time_instInhabitedFormatConfig_default___closed__0);
return v___x_147_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedFormatConfig(void){
_start:
{
lean_object* v___x_148_; 
v___x_148_ = l_Std_Time_instInhabitedFormatConfig_default;
return v___x_148_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedGenericFormat_default___redArg___closed__0(void){
_start:
{
lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; 
v___x_149_ = lean_box(0);
v___x_150_ = l_Std_Time_instInhabitedFormatConfig_default;
v___x_151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_151_, 0, v___x_150_);
lean_ctor_set(v___x_151_, 1, v___x_149_);
return v___x_151_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instInhabitedGenericFormat_default___redArg(){
_start:
{
lean_object* v___x_153_; 
v___x_153_ = lean_obj_once(&l_Std_Time_instInhabitedGenericFormat_default___redArg___closed__0, &l_Std_Time_instInhabitedGenericFormat_default___redArg___closed__0_once, _init_l_Std_Time_instInhabitedGenericFormat_default___redArg___closed__0);
return v___x_153_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instInhabitedGenericFormat_default___redArg___boxed(lean_object* v___dummy_154_){
_start:
{
lean_object* v_res_155_; 
v_res_155_ = l_Std_Time_instInhabitedGenericFormat_default___redArg();
return v_res_155_;
}
}
static lean_object* _init_l_Std_Time_instInhabitedGenericFormat_default___closed__0(void){
_start:
{
lean_object* v___x_156_; 
v___x_156_ = l_Std_Time_instInhabitedGenericFormat_default___redArg();
return v___x_156_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instInhabitedGenericFormat_default(lean_object* v_awareness_157_){
_start:
{
lean_object* v___x_158_; 
v___x_158_ = lean_obj_once(&l_Std_Time_instInhabitedGenericFormat_default___closed__0, &l_Std_Time_instInhabitedGenericFormat_default___closed__0_once, _init_l_Std_Time_instInhabitedGenericFormat_default___closed__0);
return v___x_158_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instInhabitedGenericFormat_default___boxed(lean_object* v_awareness_159_){
_start:
{
lean_object* v_res_160_; 
v_res_160_ = l_Std_Time_instInhabitedGenericFormat_default(v_awareness_159_);
lean_dec(v_awareness_159_);
return v_res_160_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instInhabitedGenericFormat___redArg(){
_start:
{
lean_object* v___x_162_; 
v___x_162_ = lean_obj_once(&l_Std_Time_instInhabitedGenericFormat_default___closed__0, &l_Std_Time_instInhabitedGenericFormat_default___closed__0_once, _init_l_Std_Time_instInhabitedGenericFormat_default___closed__0);
return v___x_162_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instInhabitedGenericFormat___redArg___boxed(lean_object* v___dummy_163_){
_start:
{
lean_object* v_res_164_; 
v_res_164_ = l_Std_Time_instInhabitedGenericFormat___redArg();
return v_res_164_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instInhabitedGenericFormat(lean_object* v_a_165_){
_start:
{
lean_object* v___x_166_; 
v___x_166_ = lean_obj_once(&l_Std_Time_instInhabitedGenericFormat_default___closed__0, &l_Std_Time_instInhabitedGenericFormat_default___closed__0_once, _init_l_Std_Time_instInhabitedGenericFormat_default___closed__0);
return v___x_166_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_instInhabitedGenericFormat___boxed(lean_object* v_a_167_){
_start:
{
lean_object* v_res_168_; 
v_res_168_ = l_Std_Time_instInhabitedGenericFormat(v_a_167_);
lean_dec(v_a_167_);
return v_res_168_;
}
}
LEAN_EXPORT lean_object* l_Functor_mapRev___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__1___redArg(lean_object* v_a_169_, lean_object* v_f_170_, lean_object* v___y_171_){
_start:
{
lean_object* v___x_172_; 
v___x_172_ = lean_apply_1(v_a_169_, v___y_171_);
if (lean_obj_tag(v___x_172_) == 0)
{
lean_object* v_pos_173_; lean_object* v_res_174_; lean_object* v___x_176_; uint8_t v_isShared_177_; uint8_t v_isSharedCheck_182_; 
v_pos_173_ = lean_ctor_get(v___x_172_, 0);
v_res_174_ = lean_ctor_get(v___x_172_, 1);
v_isSharedCheck_182_ = !lean_is_exclusive(v___x_172_);
if (v_isSharedCheck_182_ == 0)
{
v___x_176_ = v___x_172_;
v_isShared_177_ = v_isSharedCheck_182_;
goto v_resetjp_175_;
}
else
{
lean_inc(v_res_174_);
lean_inc(v_pos_173_);
lean_dec(v___x_172_);
v___x_176_ = lean_box(0);
v_isShared_177_ = v_isSharedCheck_182_;
goto v_resetjp_175_;
}
v_resetjp_175_:
{
lean_object* v___x_178_; lean_object* v___x_180_; 
v___x_178_ = lean_apply_1(v_f_170_, v_res_174_);
if (v_isShared_177_ == 0)
{
lean_ctor_set(v___x_176_, 1, v___x_178_);
v___x_180_ = v___x_176_;
goto v_reusejp_179_;
}
else
{
lean_object* v_reuseFailAlloc_181_; 
v_reuseFailAlloc_181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_181_, 0, v_pos_173_);
lean_ctor_set(v_reuseFailAlloc_181_, 1, v___x_178_);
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
lean_object* v_pos_183_; lean_object* v_err_184_; lean_object* v___x_186_; uint8_t v_isShared_187_; uint8_t v_isSharedCheck_191_; 
lean_dec(v_f_170_);
v_pos_183_ = lean_ctor_get(v___x_172_, 0);
v_err_184_ = lean_ctor_get(v___x_172_, 1);
v_isSharedCheck_191_ = !lean_is_exclusive(v___x_172_);
if (v_isSharedCheck_191_ == 0)
{
v___x_186_ = v___x_172_;
v_isShared_187_ = v_isSharedCheck_191_;
goto v_resetjp_185_;
}
else
{
lean_inc(v_err_184_);
lean_inc(v_pos_183_);
lean_dec(v___x_172_);
v___x_186_ = lean_box(0);
v_isShared_187_ = v_isSharedCheck_191_;
goto v_resetjp_185_;
}
v_resetjp_185_:
{
lean_object* v___x_189_; 
if (v_isShared_187_ == 0)
{
v___x_189_ = v___x_186_;
goto v_reusejp_188_;
}
else
{
lean_object* v_reuseFailAlloc_190_; 
v_reuseFailAlloc_190_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_190_, 0, v_pos_183_);
lean_ctor_set(v_reuseFailAlloc_190_, 1, v_err_184_);
v___x_189_ = v_reuseFailAlloc_190_;
goto v_reusejp_188_;
}
v_reusejp_188_:
{
return v___x_189_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Functor_mapRev___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__1(lean_object* v_00_u03b1_192_, lean_object* v_00_u03b2_193_, lean_object* v_a_194_, lean_object* v_f_195_, lean_object* v___y_196_){
_start:
{
lean_object* v___x_197_; 
v___x_197_ = l_Functor_mapRev___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__1___redArg(v_a_194_, v_f_195_, v___y_196_);
return v___x_197_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0_spec__0(lean_object* v_acc_201_, lean_object* v_a_202_){
_start:
{
lean_object* v_fst_203_; lean_object* v_snd_204_; lean_object* v_pos_206_; lean_object* v_snd_207_; lean_object* v_err_208_; lean_object* v___x_212_; uint8_t v_decide_213_; 
v_fst_203_ = lean_ctor_get(v_a_202_, 0);
v_snd_204_ = lean_ctor_get(v_a_202_, 1);
lean_inc(v_snd_204_);
v___x_212_ = lean_string_utf8_byte_size(v_fst_203_);
v_decide_213_ = lean_nat_dec_eq(v_snd_204_, v___x_212_);
if (v_decide_213_ == 0)
{
uint32_t v___x_214_; uint32_t v_c_215_; uint8_t v___x_216_; 
v___x_214_ = 34;
v_c_215_ = lean_string_utf8_get_fast(v_fst_203_, v_snd_204_);
v___x_216_ = lean_uint32_dec_eq(v_c_215_, v___x_214_);
if (v___x_216_ == 0)
{
lean_object* v___x_218_; uint8_t v_isShared_219_; uint8_t v_isSharedCheck_226_; 
lean_inc(v_fst_203_);
v_isSharedCheck_226_ = !lean_is_exclusive(v_a_202_);
if (v_isSharedCheck_226_ == 0)
{
lean_object* v_unused_227_; lean_object* v_unused_228_; 
v_unused_227_ = lean_ctor_get(v_a_202_, 1);
lean_dec(v_unused_227_);
v_unused_228_ = lean_ctor_get(v_a_202_, 0);
lean_dec(v_unused_228_);
v___x_218_ = v_a_202_;
v_isShared_219_ = v_isSharedCheck_226_;
goto v_resetjp_217_;
}
else
{
lean_dec(v_a_202_);
v___x_218_ = lean_box(0);
v_isShared_219_ = v_isSharedCheck_226_;
goto v_resetjp_217_;
}
v_resetjp_217_:
{
lean_object* v___x_220_; lean_object* v_it_x27_222_; 
v___x_220_ = lean_string_utf8_next_fast(v_fst_203_, v_snd_204_);
lean_dec(v_snd_204_);
if (v_isShared_219_ == 0)
{
lean_ctor_set(v___x_218_, 1, v___x_220_);
v_it_x27_222_ = v___x_218_;
goto v_reusejp_221_;
}
else
{
lean_object* v_reuseFailAlloc_225_; 
v_reuseFailAlloc_225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_225_, 0, v_fst_203_);
lean_ctor_set(v_reuseFailAlloc_225_, 1, v___x_220_);
v_it_x27_222_ = v_reuseFailAlloc_225_;
goto v_reusejp_221_;
}
v_reusejp_221_:
{
lean_object* v___x_223_; 
v___x_223_ = lean_string_push(v_acc_201_, v_c_215_);
v_acc_201_ = v___x_223_;
v_a_202_ = v_it_x27_222_;
goto _start;
}
}
}
else
{
lean_object* v___x_229_; 
v___x_229_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0_spec__0___closed__1));
lean_inc(v_snd_204_);
v_pos_206_ = v_a_202_;
v_snd_207_ = v_snd_204_;
v_err_208_ = v___x_229_;
goto v___jp_205_;
}
}
else
{
lean_object* v___x_230_; 
v___x_230_ = lean_box(0);
lean_inc(v_snd_204_);
v_pos_206_ = v_a_202_;
v_snd_207_ = v_snd_204_;
v_err_208_ = v___x_230_;
goto v___jp_205_;
}
v___jp_205_:
{
uint8_t v_decide_209_; 
v_decide_209_ = lean_nat_dec_eq(v_snd_204_, v_snd_207_);
lean_dec(v_snd_207_);
lean_dec(v_snd_204_);
if (v_decide_209_ == 0)
{
lean_object* v___x_210_; 
lean_dec_ref(v_acc_201_);
lean_inc(v_err_208_);
v___x_210_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_210_, 0, v_pos_206_);
lean_ctor_set(v___x_210_, 1, v_err_208_);
return v___x_210_;
}
else
{
lean_object* v___x_211_; 
v___x_211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_211_, 0, v_pos_206_);
lean_ctor_set(v___x_211_, 1, v_acc_201_);
return v___x_211_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0(lean_object* v_acc_231_, lean_object* v_a_232_){
_start:
{
lean_object* v_fst_233_; lean_object* v_snd_234_; lean_object* v_pos_236_; lean_object* v_snd_237_; lean_object* v_err_238_; lean_object* v___x_242_; uint8_t v_decide_243_; 
v_fst_233_ = lean_ctor_get(v_a_232_, 0);
v_snd_234_ = lean_ctor_get(v_a_232_, 1);
lean_inc(v_snd_234_);
v___x_242_ = lean_string_utf8_byte_size(v_fst_233_);
v_decide_243_ = lean_nat_dec_eq(v_snd_234_, v___x_242_);
if (v_decide_243_ == 0)
{
uint32_t v___x_244_; uint32_t v_c_245_; uint8_t v___x_246_; 
v___x_244_ = 34;
v_c_245_ = lean_string_utf8_get_fast(v_fst_233_, v_snd_234_);
v___x_246_ = lean_uint32_dec_eq(v_c_245_, v___x_244_);
if (v___x_246_ == 0)
{
lean_object* v___x_248_; uint8_t v_isShared_249_; uint8_t v_isSharedCheck_256_; 
lean_inc(v_fst_233_);
v_isSharedCheck_256_ = !lean_is_exclusive(v_a_232_);
if (v_isSharedCheck_256_ == 0)
{
lean_object* v_unused_257_; lean_object* v_unused_258_; 
v_unused_257_ = lean_ctor_get(v_a_232_, 1);
lean_dec(v_unused_257_);
v_unused_258_ = lean_ctor_get(v_a_232_, 0);
lean_dec(v_unused_258_);
v___x_248_ = v_a_232_;
v_isShared_249_ = v_isSharedCheck_256_;
goto v_resetjp_247_;
}
else
{
lean_dec(v_a_232_);
v___x_248_ = lean_box(0);
v_isShared_249_ = v_isSharedCheck_256_;
goto v_resetjp_247_;
}
v_resetjp_247_:
{
lean_object* v___x_250_; lean_object* v_it_x27_252_; 
v___x_250_ = lean_string_utf8_next_fast(v_fst_233_, v_snd_234_);
lean_dec(v_snd_234_);
if (v_isShared_249_ == 0)
{
lean_ctor_set(v___x_248_, 1, v___x_250_);
v_it_x27_252_ = v___x_248_;
goto v_reusejp_251_;
}
else
{
lean_object* v_reuseFailAlloc_255_; 
v_reuseFailAlloc_255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_255_, 0, v_fst_233_);
lean_ctor_set(v_reuseFailAlloc_255_, 1, v___x_250_);
v_it_x27_252_ = v_reuseFailAlloc_255_;
goto v_reusejp_251_;
}
v_reusejp_251_:
{
lean_object* v___x_253_; lean_object* v___x_254_; 
v___x_253_ = lean_string_push(v_acc_231_, v_c_245_);
v___x_254_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0_spec__0(v___x_253_, v_it_x27_252_);
return v___x_254_;
}
}
}
else
{
lean_object* v___x_259_; 
v___x_259_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0_spec__0___closed__1));
lean_inc(v_snd_234_);
v_pos_236_ = v_a_232_;
v_snd_237_ = v_snd_234_;
v_err_238_ = v___x_259_;
goto v___jp_235_;
}
}
else
{
lean_object* v___x_260_; 
v___x_260_ = lean_box(0);
lean_inc(v_snd_234_);
v_pos_236_ = v_a_232_;
v_snd_237_ = v_snd_234_;
v_err_238_ = v___x_260_;
goto v___jp_235_;
}
v___jp_235_:
{
uint8_t v_decide_239_; 
v_decide_239_ = lean_nat_dec_eq(v_snd_234_, v_snd_237_);
lean_dec(v_snd_237_);
lean_dec(v_snd_234_);
if (v_decide_239_ == 0)
{
lean_object* v___x_240_; 
lean_dec_ref(v_acc_231_);
lean_inc(v_err_238_);
v___x_240_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_240_, 0, v_pos_236_);
lean_ctor_set(v___x_240_, 1, v_err_238_);
return v___x_240_;
}
else
{
lean_object* v___x_241_; 
v___x_241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_241_, 0, v_pos_236_);
lean_ctor_set(v___x_241_, 1, v_acc_231_);
return v___x_241_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1(uint32_t v___x_265_, lean_object* v___y_266_){
_start:
{
lean_object* v_fst_267_; lean_object* v_snd_268_; lean_object* v___x_269_; uint8_t v_decide_270_; 
v_fst_267_ = lean_ctor_get(v___y_266_, 0);
v_snd_268_ = lean_ctor_get(v___y_266_, 1);
v___x_269_ = lean_string_utf8_byte_size(v_fst_267_);
v_decide_270_ = lean_nat_dec_eq(v_snd_268_, v___x_269_);
if (v_decide_270_ == 0)
{
uint32_t v_c_271_; uint8_t v___x_272_; 
v_c_271_ = lean_string_utf8_get_fast(v_fst_267_, v_snd_268_);
v___x_272_ = lean_uint32_dec_eq(v_c_271_, v___x_265_);
if (v___x_272_ == 0)
{
lean_object* v___x_273_; lean_object* v___x_274_; 
v___x_273_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___closed__1));
v___x_274_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_274_, 0, v___y_266_);
lean_ctor_set(v___x_274_, 1, v___x_273_);
return v___x_274_;
}
else
{
lean_object* v___x_276_; uint8_t v_isShared_277_; uint8_t v_isSharedCheck_327_; 
lean_inc(v_snd_268_);
lean_inc(v_fst_267_);
v_isSharedCheck_327_ = !lean_is_exclusive(v___y_266_);
if (v_isSharedCheck_327_ == 0)
{
lean_object* v_unused_328_; lean_object* v_unused_329_; 
v_unused_328_ = lean_ctor_get(v___y_266_, 1);
lean_dec(v_unused_328_);
v_unused_329_ = lean_ctor_get(v___y_266_, 0);
lean_dec(v_unused_329_);
v___x_276_ = v___y_266_;
v_isShared_277_ = v_isSharedCheck_327_;
goto v_resetjp_275_;
}
else
{
lean_dec(v___y_266_);
v___x_276_ = lean_box(0);
v_isShared_277_ = v_isSharedCheck_327_;
goto v_resetjp_275_;
}
v_resetjp_275_:
{
lean_object* v___x_278_; lean_object* v_it_x27_280_; 
v___x_278_ = lean_string_utf8_next_fast(v_fst_267_, v_snd_268_);
lean_dec(v_snd_268_);
lean_inc(v_fst_267_);
if (v_isShared_277_ == 0)
{
lean_ctor_set(v___x_276_, 1, v___x_278_);
v_it_x27_280_ = v___x_276_;
goto v_reusejp_279_;
}
else
{
lean_object* v_reuseFailAlloc_326_; 
v_reuseFailAlloc_326_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_326_, 0, v_fst_267_);
lean_ctor_set(v_reuseFailAlloc_326_, 1, v___x_278_);
v_it_x27_280_ = v_reuseFailAlloc_326_;
goto v_reusejp_279_;
}
v_reusejp_279_:
{
uint8_t v_decide_281_; 
v_decide_281_ = lean_nat_dec_eq(v___x_278_, v___x_269_);
if (v_decide_281_ == 0)
{
uint32_t v___x_282_; uint8_t v___x_283_; 
v___x_282_ = lean_string_utf8_get_fast(v_fst_267_, v___x_278_);
v___x_283_ = lean_uint32_dec_eq(v___x_282_, v___x_265_);
if (v___x_283_ == 0)
{
lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; 
lean_dec_ref(v_it_x27_280_);
v___x_284_ = lean_string_utf8_next_fast(v_fst_267_, v___x_278_);
v___x_285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_285_, 0, v_fst_267_);
lean_ctor_set(v___x_285_, 1, v___x_284_);
v___x_286_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___closed__2));
v___x_287_ = lean_string_push(v___x_286_, v___x_282_);
v___x_288_ = l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0(v___x_287_, v___x_285_);
if (lean_obj_tag(v___x_288_) == 0)
{
lean_object* v_pos_289_; lean_object* v_res_290_; lean_object* v___x_292_; uint8_t v_isShared_293_; uint8_t v_isSharedCheck_321_; 
v_pos_289_ = lean_ctor_get(v___x_288_, 0);
v_res_290_ = lean_ctor_get(v___x_288_, 1);
v_isSharedCheck_321_ = !lean_is_exclusive(v___x_288_);
if (v_isSharedCheck_321_ == 0)
{
v___x_292_ = v___x_288_;
v_isShared_293_ = v_isSharedCheck_321_;
goto v_resetjp_291_;
}
else
{
lean_inc(v_res_290_);
lean_inc(v_pos_289_);
lean_dec(v___x_288_);
v___x_292_ = lean_box(0);
v_isShared_293_ = v_isSharedCheck_321_;
goto v_resetjp_291_;
}
v_resetjp_291_:
{
lean_object* v_fst_294_; lean_object* v_snd_295_; lean_object* v___x_296_; uint8_t v_decide_297_; 
v_fst_294_ = lean_ctor_get(v_pos_289_, 0);
v_snd_295_ = lean_ctor_get(v_pos_289_, 1);
v___x_296_ = lean_string_utf8_byte_size(v_fst_294_);
v_decide_297_ = lean_nat_dec_eq(v_snd_295_, v___x_296_);
if (v_decide_297_ == 0)
{
uint32_t v_c_298_; uint8_t v___x_299_; 
v_c_298_ = lean_string_utf8_get_fast(v_fst_294_, v_snd_295_);
v___x_299_ = lean_uint32_dec_eq(v_c_298_, v___x_265_);
if (v___x_299_ == 0)
{
lean_object* v___x_300_; lean_object* v___x_302_; 
lean_dec(v_res_290_);
v___x_300_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___closed__1));
if (v_isShared_293_ == 0)
{
lean_ctor_set_tag(v___x_292_, 1);
lean_ctor_set(v___x_292_, 1, v___x_300_);
v___x_302_ = v___x_292_;
goto v_reusejp_301_;
}
else
{
lean_object* v_reuseFailAlloc_303_; 
v_reuseFailAlloc_303_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_303_, 0, v_pos_289_);
lean_ctor_set(v_reuseFailAlloc_303_, 1, v___x_300_);
v___x_302_ = v_reuseFailAlloc_303_;
goto v_reusejp_301_;
}
v_reusejp_301_:
{
return v___x_302_;
}
}
else
{
lean_object* v___x_305_; uint8_t v_isShared_306_; uint8_t v_isSharedCheck_314_; 
lean_inc(v_snd_295_);
lean_inc(v_fst_294_);
v_isSharedCheck_314_ = !lean_is_exclusive(v_pos_289_);
if (v_isSharedCheck_314_ == 0)
{
lean_object* v_unused_315_; lean_object* v_unused_316_; 
v_unused_315_ = lean_ctor_get(v_pos_289_, 1);
lean_dec(v_unused_315_);
v_unused_316_ = lean_ctor_get(v_pos_289_, 0);
lean_dec(v_unused_316_);
v___x_305_ = v_pos_289_;
v_isShared_306_ = v_isSharedCheck_314_;
goto v_resetjp_304_;
}
else
{
lean_dec(v_pos_289_);
v___x_305_ = lean_box(0);
v_isShared_306_ = v_isSharedCheck_314_;
goto v_resetjp_304_;
}
v_resetjp_304_:
{
lean_object* v___x_307_; lean_object* v_it_x27_309_; 
v___x_307_ = lean_string_utf8_next_fast(v_fst_294_, v_snd_295_);
lean_dec(v_snd_295_);
if (v_isShared_306_ == 0)
{
lean_ctor_set(v___x_305_, 1, v___x_307_);
v_it_x27_309_ = v___x_305_;
goto v_reusejp_308_;
}
else
{
lean_object* v_reuseFailAlloc_313_; 
v_reuseFailAlloc_313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_313_, 0, v_fst_294_);
lean_ctor_set(v_reuseFailAlloc_313_, 1, v___x_307_);
v_it_x27_309_ = v_reuseFailAlloc_313_;
goto v_reusejp_308_;
}
v_reusejp_308_:
{
lean_object* v___x_311_; 
if (v_isShared_293_ == 0)
{
lean_ctor_set(v___x_292_, 0, v_it_x27_309_);
v___x_311_ = v___x_292_;
goto v_reusejp_310_;
}
else
{
lean_object* v_reuseFailAlloc_312_; 
v_reuseFailAlloc_312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_312_, 0, v_it_x27_309_);
lean_ctor_set(v_reuseFailAlloc_312_, 1, v_res_290_);
v___x_311_ = v_reuseFailAlloc_312_;
goto v_reusejp_310_;
}
v_reusejp_310_:
{
return v___x_311_;
}
}
}
}
}
else
{
lean_object* v___x_317_; lean_object* v___x_319_; 
lean_dec(v_res_290_);
v___x_317_ = lean_box(0);
if (v_isShared_293_ == 0)
{
lean_ctor_set_tag(v___x_292_, 1);
lean_ctor_set(v___x_292_, 1, v___x_317_);
v___x_319_ = v___x_292_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_320_; 
v_reuseFailAlloc_320_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_320_, 0, v_pos_289_);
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
else
{
return v___x_288_;
}
}
else
{
lean_object* v___x_322_; lean_object* v___x_323_; 
lean_dec(v_fst_267_);
v___x_322_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0_spec__0___closed__1));
v___x_323_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_323_, 0, v_it_x27_280_);
lean_ctor_set(v___x_323_, 1, v___x_322_);
return v___x_323_;
}
}
else
{
lean_object* v___x_324_; lean_object* v___x_325_; 
lean_dec(v_fst_267_);
v___x_324_ = lean_box(0);
v___x_325_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_325_, 0, v_it_x27_280_);
lean_ctor_set(v___x_325_, 1, v___x_324_);
return v___x_325_;
}
}
}
}
}
else
{
lean_object* v___x_330_; lean_object* v___x_331_; 
v___x_330_ = lean_box(0);
v___x_331_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_331_, 0, v___y_266_);
lean_ctor_set(v___x_331_, 1, v___x_330_);
return v___x_331_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___boxed(lean_object* v___x_332_, lean_object* v___y_333_){
_start:
{
uint32_t v___x_11507__boxed_334_; lean_object* v_res_335_; 
v___x_11507__boxed_334_ = lean_unbox_uint32(v___x_332_);
lean_dec(v___x_332_);
v_res_335_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1(v___x_11507__boxed_334_, v___y_333_);
return v_res_335_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__2_spec__3(lean_object* v_acc_336_, lean_object* v_a_337_){
_start:
{
lean_object* v_fst_338_; lean_object* v_snd_339_; lean_object* v_pos_341_; lean_object* v_snd_342_; lean_object* v_err_343_; lean_object* v___x_347_; uint8_t v_decide_348_; 
v_fst_338_ = lean_ctor_get(v_a_337_, 0);
v_snd_339_ = lean_ctor_get(v_a_337_, 1);
lean_inc(v_snd_339_);
v___x_347_ = lean_string_utf8_byte_size(v_fst_338_);
v_decide_348_ = lean_nat_dec_eq(v_snd_339_, v___x_347_);
if (v_decide_348_ == 0)
{
uint32_t v___x_349_; uint32_t v_c_350_; uint8_t v___x_351_; 
v___x_349_ = 39;
v_c_350_ = lean_string_utf8_get_fast(v_fst_338_, v_snd_339_);
v___x_351_ = lean_uint32_dec_eq(v_c_350_, v___x_349_);
if (v___x_351_ == 0)
{
lean_object* v___x_353_; uint8_t v_isShared_354_; uint8_t v_isSharedCheck_361_; 
lean_inc(v_fst_338_);
v_isSharedCheck_361_ = !lean_is_exclusive(v_a_337_);
if (v_isSharedCheck_361_ == 0)
{
lean_object* v_unused_362_; lean_object* v_unused_363_; 
v_unused_362_ = lean_ctor_get(v_a_337_, 1);
lean_dec(v_unused_362_);
v_unused_363_ = lean_ctor_get(v_a_337_, 0);
lean_dec(v_unused_363_);
v___x_353_ = v_a_337_;
v_isShared_354_ = v_isSharedCheck_361_;
goto v_resetjp_352_;
}
else
{
lean_dec(v_a_337_);
v___x_353_ = lean_box(0);
v_isShared_354_ = v_isSharedCheck_361_;
goto v_resetjp_352_;
}
v_resetjp_352_:
{
lean_object* v___x_355_; lean_object* v_it_x27_357_; 
v___x_355_ = lean_string_utf8_next_fast(v_fst_338_, v_snd_339_);
lean_dec(v_snd_339_);
if (v_isShared_354_ == 0)
{
lean_ctor_set(v___x_353_, 1, v___x_355_);
v_it_x27_357_ = v___x_353_;
goto v_reusejp_356_;
}
else
{
lean_object* v_reuseFailAlloc_360_; 
v_reuseFailAlloc_360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_360_, 0, v_fst_338_);
lean_ctor_set(v_reuseFailAlloc_360_, 1, v___x_355_);
v_it_x27_357_ = v_reuseFailAlloc_360_;
goto v_reusejp_356_;
}
v_reusejp_356_:
{
lean_object* v___x_358_; 
v___x_358_ = lean_string_push(v_acc_336_, v_c_350_);
v_acc_336_ = v___x_358_;
v_a_337_ = v_it_x27_357_;
goto _start;
}
}
}
else
{
lean_object* v___x_364_; 
v___x_364_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0_spec__0___closed__1));
lean_inc(v_snd_339_);
v_pos_341_ = v_a_337_;
v_snd_342_ = v_snd_339_;
v_err_343_ = v___x_364_;
goto v___jp_340_;
}
}
else
{
lean_object* v___x_365_; 
v___x_365_ = lean_box(0);
lean_inc(v_snd_339_);
v_pos_341_ = v_a_337_;
v_snd_342_ = v_snd_339_;
v_err_343_ = v___x_365_;
goto v___jp_340_;
}
v___jp_340_:
{
uint8_t v_decide_344_; 
v_decide_344_ = lean_nat_dec_eq(v_snd_339_, v_snd_342_);
lean_dec(v_snd_342_);
lean_dec(v_snd_339_);
if (v_decide_344_ == 0)
{
lean_object* v___x_345_; 
lean_dec_ref(v_acc_336_);
lean_inc(v_err_343_);
v___x_345_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_345_, 0, v_pos_341_);
lean_ctor_set(v___x_345_, 1, v_err_343_);
return v___x_345_;
}
else
{
lean_object* v___x_346_; 
v___x_346_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_346_, 0, v_pos_341_);
lean_ctor_set(v___x_346_, 1, v_acc_336_);
return v___x_346_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__2(lean_object* v_acc_366_, lean_object* v_a_367_){
_start:
{
lean_object* v_fst_368_; lean_object* v_snd_369_; lean_object* v_pos_371_; lean_object* v_snd_372_; lean_object* v_err_373_; lean_object* v___x_377_; uint8_t v_decide_378_; 
v_fst_368_ = lean_ctor_get(v_a_367_, 0);
v_snd_369_ = lean_ctor_get(v_a_367_, 1);
lean_inc(v_snd_369_);
v___x_377_ = lean_string_utf8_byte_size(v_fst_368_);
v_decide_378_ = lean_nat_dec_eq(v_snd_369_, v___x_377_);
if (v_decide_378_ == 0)
{
uint32_t v___x_379_; uint32_t v_c_380_; uint8_t v___x_381_; 
v___x_379_ = 39;
v_c_380_ = lean_string_utf8_get_fast(v_fst_368_, v_snd_369_);
v___x_381_ = lean_uint32_dec_eq(v_c_380_, v___x_379_);
if (v___x_381_ == 0)
{
lean_object* v___x_383_; uint8_t v_isShared_384_; uint8_t v_isSharedCheck_391_; 
lean_inc(v_fst_368_);
v_isSharedCheck_391_ = !lean_is_exclusive(v_a_367_);
if (v_isSharedCheck_391_ == 0)
{
lean_object* v_unused_392_; lean_object* v_unused_393_; 
v_unused_392_ = lean_ctor_get(v_a_367_, 1);
lean_dec(v_unused_392_);
v_unused_393_ = lean_ctor_get(v_a_367_, 0);
lean_dec(v_unused_393_);
v___x_383_ = v_a_367_;
v_isShared_384_ = v_isSharedCheck_391_;
goto v_resetjp_382_;
}
else
{
lean_dec(v_a_367_);
v___x_383_ = lean_box(0);
v_isShared_384_ = v_isSharedCheck_391_;
goto v_resetjp_382_;
}
v_resetjp_382_:
{
lean_object* v___x_385_; lean_object* v_it_x27_387_; 
v___x_385_ = lean_string_utf8_next_fast(v_fst_368_, v_snd_369_);
lean_dec(v_snd_369_);
if (v_isShared_384_ == 0)
{
lean_ctor_set(v___x_383_, 1, v___x_385_);
v_it_x27_387_ = v___x_383_;
goto v_reusejp_386_;
}
else
{
lean_object* v_reuseFailAlloc_390_; 
v_reuseFailAlloc_390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_390_, 0, v_fst_368_);
lean_ctor_set(v_reuseFailAlloc_390_, 1, v___x_385_);
v_it_x27_387_ = v_reuseFailAlloc_390_;
goto v_reusejp_386_;
}
v_reusejp_386_:
{
lean_object* v___x_388_; lean_object* v___x_389_; 
v___x_388_ = lean_string_push(v_acc_366_, v_c_380_);
v___x_389_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__2_spec__3(v___x_388_, v_it_x27_387_);
return v___x_389_;
}
}
}
else
{
lean_object* v___x_394_; 
v___x_394_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0_spec__0___closed__1));
lean_inc(v_snd_369_);
v_pos_371_ = v_a_367_;
v_snd_372_ = v_snd_369_;
v_err_373_ = v___x_394_;
goto v___jp_370_;
}
}
else
{
lean_object* v___x_395_; 
v___x_395_ = lean_box(0);
lean_inc(v_snd_369_);
v_pos_371_ = v_a_367_;
v_snd_372_ = v_snd_369_;
v_err_373_ = v___x_395_;
goto v___jp_370_;
}
v___jp_370_:
{
uint8_t v_decide_374_; 
v_decide_374_ = lean_nat_dec_eq(v_snd_369_, v_snd_372_);
lean_dec(v_snd_372_);
lean_dec(v_snd_369_);
if (v_decide_374_ == 0)
{
lean_object* v___x_375_; 
lean_dec_ref(v_acc_366_);
lean_inc(v_err_373_);
v___x_375_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_375_, 0, v_pos_371_);
lean_ctor_set(v___x_375_, 1, v_err_373_);
return v___x_375_;
}
else
{
lean_object* v___x_376_; 
v___x_376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_376_, 0, v_pos_371_);
lean_ctor_set(v___x_376_, 1, v_acc_366_);
return v___x_376_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__0(uint32_t v___x_399_, lean_object* v___y_400_){
_start:
{
lean_object* v_fst_401_; lean_object* v_snd_402_; lean_object* v___x_403_; uint8_t v_decide_404_; 
v_fst_401_ = lean_ctor_get(v___y_400_, 0);
v_snd_402_ = lean_ctor_get(v___y_400_, 1);
v___x_403_ = lean_string_utf8_byte_size(v_fst_401_);
v_decide_404_ = lean_nat_dec_eq(v_snd_402_, v___x_403_);
if (v_decide_404_ == 0)
{
uint32_t v_c_405_; uint8_t v___x_406_; 
v_c_405_ = lean_string_utf8_get_fast(v_fst_401_, v_snd_402_);
v___x_406_ = lean_uint32_dec_eq(v_c_405_, v___x_399_);
if (v___x_406_ == 0)
{
lean_object* v___x_407_; lean_object* v___x_408_; 
v___x_407_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__0___closed__1));
v___x_408_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_408_, 0, v___y_400_);
lean_ctor_set(v___x_408_, 1, v___x_407_);
return v___x_408_;
}
else
{
lean_object* v___x_410_; uint8_t v_isShared_411_; uint8_t v_isSharedCheck_461_; 
lean_inc(v_snd_402_);
lean_inc(v_fst_401_);
v_isSharedCheck_461_ = !lean_is_exclusive(v___y_400_);
if (v_isSharedCheck_461_ == 0)
{
lean_object* v_unused_462_; lean_object* v_unused_463_; 
v_unused_462_ = lean_ctor_get(v___y_400_, 1);
lean_dec(v_unused_462_);
v_unused_463_ = lean_ctor_get(v___y_400_, 0);
lean_dec(v_unused_463_);
v___x_410_ = v___y_400_;
v_isShared_411_ = v_isSharedCheck_461_;
goto v_resetjp_409_;
}
else
{
lean_dec(v___y_400_);
v___x_410_ = lean_box(0);
v_isShared_411_ = v_isSharedCheck_461_;
goto v_resetjp_409_;
}
v_resetjp_409_:
{
lean_object* v___x_412_; lean_object* v_it_x27_414_; 
v___x_412_ = lean_string_utf8_next_fast(v_fst_401_, v_snd_402_);
lean_dec(v_snd_402_);
lean_inc(v_fst_401_);
if (v_isShared_411_ == 0)
{
lean_ctor_set(v___x_410_, 1, v___x_412_);
v_it_x27_414_ = v___x_410_;
goto v_reusejp_413_;
}
else
{
lean_object* v_reuseFailAlloc_460_; 
v_reuseFailAlloc_460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_460_, 0, v_fst_401_);
lean_ctor_set(v_reuseFailAlloc_460_, 1, v___x_412_);
v_it_x27_414_ = v_reuseFailAlloc_460_;
goto v_reusejp_413_;
}
v_reusejp_413_:
{
uint8_t v_decide_415_; 
v_decide_415_ = lean_nat_dec_eq(v___x_412_, v___x_403_);
if (v_decide_415_ == 0)
{
uint32_t v___x_416_; uint8_t v___x_417_; 
v___x_416_ = lean_string_utf8_get_fast(v_fst_401_, v___x_412_);
v___x_417_ = lean_uint32_dec_eq(v___x_416_, v___x_399_);
if (v___x_417_ == 0)
{
lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; 
lean_dec_ref(v_it_x27_414_);
v___x_418_ = lean_string_utf8_next_fast(v_fst_401_, v___x_412_);
v___x_419_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_419_, 0, v_fst_401_);
lean_ctor_set(v___x_419_, 1, v___x_418_);
v___x_420_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___closed__2));
v___x_421_ = lean_string_push(v___x_420_, v___x_416_);
v___x_422_ = l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__2(v___x_421_, v___x_419_);
if (lean_obj_tag(v___x_422_) == 0)
{
lean_object* v_pos_423_; lean_object* v_res_424_; lean_object* v___x_426_; uint8_t v_isShared_427_; uint8_t v_isSharedCheck_455_; 
v_pos_423_ = lean_ctor_get(v___x_422_, 0);
v_res_424_ = lean_ctor_get(v___x_422_, 1);
v_isSharedCheck_455_ = !lean_is_exclusive(v___x_422_);
if (v_isSharedCheck_455_ == 0)
{
v___x_426_ = v___x_422_;
v_isShared_427_ = v_isSharedCheck_455_;
goto v_resetjp_425_;
}
else
{
lean_inc(v_res_424_);
lean_inc(v_pos_423_);
lean_dec(v___x_422_);
v___x_426_ = lean_box(0);
v_isShared_427_ = v_isSharedCheck_455_;
goto v_resetjp_425_;
}
v_resetjp_425_:
{
lean_object* v_fst_428_; lean_object* v_snd_429_; lean_object* v___x_430_; uint8_t v_decide_431_; 
v_fst_428_ = lean_ctor_get(v_pos_423_, 0);
v_snd_429_ = lean_ctor_get(v_pos_423_, 1);
v___x_430_ = lean_string_utf8_byte_size(v_fst_428_);
v_decide_431_ = lean_nat_dec_eq(v_snd_429_, v___x_430_);
if (v_decide_431_ == 0)
{
uint32_t v_c_432_; uint8_t v___x_433_; 
v_c_432_ = lean_string_utf8_get_fast(v_fst_428_, v_snd_429_);
v___x_433_ = lean_uint32_dec_eq(v_c_432_, v___x_399_);
if (v___x_433_ == 0)
{
lean_object* v___x_434_; lean_object* v___x_436_; 
lean_dec(v_res_424_);
v___x_434_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__0___closed__1));
if (v_isShared_427_ == 0)
{
lean_ctor_set_tag(v___x_426_, 1);
lean_ctor_set(v___x_426_, 1, v___x_434_);
v___x_436_ = v___x_426_;
goto v_reusejp_435_;
}
else
{
lean_object* v_reuseFailAlloc_437_; 
v_reuseFailAlloc_437_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_437_, 0, v_pos_423_);
lean_ctor_set(v_reuseFailAlloc_437_, 1, v___x_434_);
v___x_436_ = v_reuseFailAlloc_437_;
goto v_reusejp_435_;
}
v_reusejp_435_:
{
return v___x_436_;
}
}
else
{
lean_object* v___x_439_; uint8_t v_isShared_440_; uint8_t v_isSharedCheck_448_; 
lean_inc(v_snd_429_);
lean_inc(v_fst_428_);
v_isSharedCheck_448_ = !lean_is_exclusive(v_pos_423_);
if (v_isSharedCheck_448_ == 0)
{
lean_object* v_unused_449_; lean_object* v_unused_450_; 
v_unused_449_ = lean_ctor_get(v_pos_423_, 1);
lean_dec(v_unused_449_);
v_unused_450_ = lean_ctor_get(v_pos_423_, 0);
lean_dec(v_unused_450_);
v___x_439_ = v_pos_423_;
v_isShared_440_ = v_isSharedCheck_448_;
goto v_resetjp_438_;
}
else
{
lean_dec(v_pos_423_);
v___x_439_ = lean_box(0);
v_isShared_440_ = v_isSharedCheck_448_;
goto v_resetjp_438_;
}
v_resetjp_438_:
{
lean_object* v___x_441_; lean_object* v_it_x27_443_; 
v___x_441_ = lean_string_utf8_next_fast(v_fst_428_, v_snd_429_);
lean_dec(v_snd_429_);
if (v_isShared_440_ == 0)
{
lean_ctor_set(v___x_439_, 1, v___x_441_);
v_it_x27_443_ = v___x_439_;
goto v_reusejp_442_;
}
else
{
lean_object* v_reuseFailAlloc_447_; 
v_reuseFailAlloc_447_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_447_, 0, v_fst_428_);
lean_ctor_set(v_reuseFailAlloc_447_, 1, v___x_441_);
v_it_x27_443_ = v_reuseFailAlloc_447_;
goto v_reusejp_442_;
}
v_reusejp_442_:
{
lean_object* v___x_445_; 
if (v_isShared_427_ == 0)
{
lean_ctor_set(v___x_426_, 0, v_it_x27_443_);
v___x_445_ = v___x_426_;
goto v_reusejp_444_;
}
else
{
lean_object* v_reuseFailAlloc_446_; 
v_reuseFailAlloc_446_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_446_, 0, v_it_x27_443_);
lean_ctor_set(v_reuseFailAlloc_446_, 1, v_res_424_);
v___x_445_ = v_reuseFailAlloc_446_;
goto v_reusejp_444_;
}
v_reusejp_444_:
{
return v___x_445_;
}
}
}
}
}
else
{
lean_object* v___x_451_; lean_object* v___x_453_; 
lean_dec(v_res_424_);
v___x_451_ = lean_box(0);
if (v_isShared_427_ == 0)
{
lean_ctor_set_tag(v___x_426_, 1);
lean_ctor_set(v___x_426_, 1, v___x_451_);
v___x_453_ = v___x_426_;
goto v_reusejp_452_;
}
else
{
lean_object* v_reuseFailAlloc_454_; 
v_reuseFailAlloc_454_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_454_, 0, v_pos_423_);
lean_ctor_set(v_reuseFailAlloc_454_, 1, v___x_451_);
v___x_453_ = v_reuseFailAlloc_454_;
goto v_reusejp_452_;
}
v_reusejp_452_:
{
return v___x_453_;
}
}
}
}
else
{
return v___x_422_;
}
}
else
{
lean_object* v___x_456_; lean_object* v___x_457_; 
lean_dec(v_fst_401_);
v___x_456_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0_spec__0___closed__1));
v___x_457_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_457_, 0, v_it_x27_414_);
lean_ctor_set(v___x_457_, 1, v___x_456_);
return v___x_457_;
}
}
else
{
lean_object* v___x_458_; lean_object* v___x_459_; 
lean_dec(v_fst_401_);
v___x_458_ = lean_box(0);
v___x_459_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_459_, 0, v_it_x27_414_);
lean_ctor_set(v___x_459_, 1, v___x_458_);
return v___x_459_;
}
}
}
}
}
else
{
lean_object* v___x_464_; lean_object* v___x_465_; 
v___x_464_ = lean_box(0);
v___x_465_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_465_, 0, v___y_400_);
lean_ctor_set(v___x_465_, 1, v___x_464_);
return v___x_465_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__0___boxed(lean_object* v___x_466_, lean_object* v___y_467_){
_start:
{
uint32_t v___x_11750__boxed_468_; lean_object* v_res_469_; 
v___x_11750__boxed_468_ = lean_unbox_uint32(v___x_466_);
lean_dec(v___x_466_);
v_res_469_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__0(v___x_11750__boxed_468_, v___y_467_);
return v_res_469_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__3(lean_object* v_acc_470_, lean_object* v_a_471_){
_start:
{
lean_object* v_fst_472_; lean_object* v_snd_473_; lean_object* v_pos_475_; lean_object* v_snd_476_; lean_object* v_err_477_; lean_object* v___x_483_; uint8_t v_decide_484_; 
v_fst_472_ = lean_ctor_get(v_a_471_, 0);
v_snd_473_ = lean_ctor_get(v_a_471_, 1);
lean_inc(v_snd_473_);
v___x_483_ = lean_string_utf8_byte_size(v_fst_472_);
v_decide_484_ = lean_nat_dec_eq(v_snd_473_, v___x_483_);
if (v_decide_484_ == 0)
{
uint32_t v___x_485_; uint32_t v___x_486_; uint32_t v_c_487_; lean_object* v___x_488_; lean_object* v_it_x27_489_; uint32_t v___x_500_; uint8_t v___x_501_; 
v___x_485_ = 39;
v___x_486_ = 34;
v_c_487_ = lean_string_utf8_get_fast(v_fst_472_, v_snd_473_);
v___x_488_ = lean_string_utf8_next_fast(v_fst_472_, v_snd_473_);
lean_inc(v_fst_472_);
v_it_x27_489_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_489_, 0, v_fst_472_);
lean_ctor_set(v_it_x27_489_, 1, v___x_488_);
v___x_500_ = 65;
v___x_501_ = lean_uint32_dec_le(v___x_500_, v_c_487_);
if (v___x_501_ == 0)
{
goto v___jp_495_;
}
else
{
uint32_t v___x_502_; uint8_t v___x_503_; 
v___x_502_ = 90;
v___x_503_ = lean_uint32_dec_le(v_c_487_, v___x_502_);
if (v___x_503_ == 0)
{
goto v___jp_495_;
}
else
{
lean_dec_ref_known(v_it_x27_489_, 2);
goto v___jp_481_;
}
}
v___jp_490_:
{
uint8_t v___x_491_; 
v___x_491_ = lean_uint32_dec_eq(v_c_487_, v___x_485_);
if (v___x_491_ == 0)
{
uint8_t v___x_492_; 
v___x_492_ = lean_uint32_dec_eq(v_c_487_, v___x_486_);
if (v___x_492_ == 0)
{
lean_object* v___x_493_; 
lean_dec(v_snd_473_);
lean_dec_ref(v_a_471_);
v___x_493_ = lean_string_push(v_acc_470_, v_c_487_);
v_acc_470_ = v___x_493_;
v_a_471_ = v_it_x27_489_;
goto _start;
}
else
{
lean_dec_ref_known(v_it_x27_489_, 2);
goto v___jp_481_;
}
}
else
{
lean_dec_ref_known(v_it_x27_489_, 2);
goto v___jp_481_;
}
}
v___jp_495_:
{
uint32_t v___x_496_; uint8_t v___x_497_; 
v___x_496_ = 97;
v___x_497_ = lean_uint32_dec_le(v___x_496_, v_c_487_);
if (v___x_497_ == 0)
{
goto v___jp_490_;
}
else
{
uint32_t v___x_498_; uint8_t v___x_499_; 
v___x_498_ = 122;
v___x_499_ = lean_uint32_dec_le(v_c_487_, v___x_498_);
if (v___x_499_ == 0)
{
goto v___jp_490_;
}
else
{
lean_dec_ref_known(v_it_x27_489_, 2);
goto v___jp_481_;
}
}
}
}
else
{
lean_object* v___x_504_; 
v___x_504_ = lean_box(0);
lean_inc(v_snd_473_);
v_pos_475_ = v_a_471_;
v_snd_476_ = v_snd_473_;
v_err_477_ = v___x_504_;
goto v___jp_474_;
}
v___jp_474_:
{
uint8_t v_decide_478_; 
v_decide_478_ = lean_nat_dec_eq(v_snd_473_, v_snd_476_);
lean_dec(v_snd_476_);
lean_dec(v_snd_473_);
if (v_decide_478_ == 0)
{
lean_object* v___x_479_; 
lean_dec_ref(v_acc_470_);
lean_inc(v_err_477_);
v___x_479_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_479_, 0, v_pos_475_);
lean_ctor_set(v___x_479_, 1, v_err_477_);
return v___x_479_;
}
else
{
lean_object* v___x_480_; 
v___x_480_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_480_, 0, v_pos_475_);
lean_ctor_set(v___x_480_, 1, v_acc_470_);
return v___x_480_;
}
}
v___jp_481_:
{
lean_object* v___x_482_; 
v___x_482_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0_spec__0___closed__1));
lean_inc(v_snd_473_);
v_pos_475_ = v_a_471_;
v_snd_476_ = v_snd_473_;
v_err_477_ = v___x_482_;
goto v___jp_474_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__2(uint32_t v___x_505_, uint32_t v___x_506_, lean_object* v___y_507_){
_start:
{
lean_object* v_fst_511_; lean_object* v_snd_512_; lean_object* v___x_513_; uint8_t v_decide_514_; 
v_fst_511_ = lean_ctor_get(v___y_507_, 0);
v_snd_512_ = lean_ctor_get(v___y_507_, 1);
v___x_513_ = lean_string_utf8_byte_size(v_fst_511_);
v_decide_514_ = lean_nat_dec_eq(v_snd_512_, v___x_513_);
if (v_decide_514_ == 0)
{
uint32_t v_c_515_; lean_object* v___x_516_; lean_object* v_it_x27_517_; uint32_t v___x_529_; uint8_t v___x_530_; 
v_c_515_ = lean_string_utf8_get_fast(v_fst_511_, v_snd_512_);
v___x_516_ = lean_string_utf8_next_fast(v_fst_511_, v_snd_512_);
lean_inc(v_fst_511_);
v_it_x27_517_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_517_, 0, v_fst_511_);
lean_ctor_set(v_it_x27_517_, 1, v___x_516_);
v___x_529_ = 65;
v___x_530_ = lean_uint32_dec_le(v___x_529_, v_c_515_);
if (v___x_530_ == 0)
{
goto v___jp_524_;
}
else
{
uint32_t v___x_531_; uint8_t v___x_532_; 
v___x_531_ = 90;
v___x_532_ = lean_uint32_dec_le(v_c_515_, v___x_531_);
if (v___x_532_ == 0)
{
goto v___jp_524_;
}
else
{
lean_dec_ref_known(v_it_x27_517_, 2);
goto v___jp_508_;
}
}
v___jp_518_:
{
uint8_t v___x_519_; 
v___x_519_ = lean_uint32_dec_eq(v_c_515_, v___x_505_);
if (v___x_519_ == 0)
{
uint8_t v___x_520_; 
v___x_520_ = lean_uint32_dec_eq(v_c_515_, v___x_506_);
if (v___x_520_ == 0)
{
lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; 
lean_dec_ref(v___y_507_);
v___x_521_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___closed__2));
v___x_522_ = lean_string_push(v___x_521_, v_c_515_);
v___x_523_ = l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__3(v___x_522_, v_it_x27_517_);
return v___x_523_;
}
else
{
lean_dec_ref_known(v_it_x27_517_, 2);
goto v___jp_508_;
}
}
else
{
lean_dec_ref_known(v_it_x27_517_, 2);
goto v___jp_508_;
}
}
v___jp_524_:
{
uint32_t v___x_525_; uint8_t v___x_526_; 
v___x_525_ = 97;
v___x_526_ = lean_uint32_dec_le(v___x_525_, v_c_515_);
if (v___x_526_ == 0)
{
goto v___jp_518_;
}
else
{
uint32_t v___x_527_; uint8_t v___x_528_; 
v___x_527_ = 122;
v___x_528_ = lean_uint32_dec_le(v_c_515_, v___x_527_);
if (v___x_528_ == 0)
{
goto v___jp_518_;
}
else
{
lean_dec_ref_known(v_it_x27_517_, 2);
goto v___jp_508_;
}
}
}
}
else
{
lean_object* v___x_533_; lean_object* v___x_534_; 
v___x_533_ = lean_box(0);
v___x_534_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_534_, 0, v___y_507_);
lean_ctor_set(v___x_534_, 1, v___x_533_);
return v___x_534_;
}
v___jp_508_:
{
lean_object* v___x_509_; lean_object* v___x_510_; 
v___x_509_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0_spec__0___closed__1));
v___x_510_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_510_, 0, v___y_507_);
lean_ctor_set(v___x_510_, 1, v___x_509_);
return v___x_510_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__2___boxed(lean_object* v___x_535_, lean_object* v___x_536_, lean_object* v___y_537_){
_start:
{
uint32_t v___x_11941__boxed_538_; uint32_t v___x_11942__boxed_539_; lean_object* v_res_540_; 
v___x_11941__boxed_538_ = lean_unbox_uint32(v___x_535_);
lean_dec(v___x_535_);
v___x_11942__boxed_539_ = lean_unbox_uint32(v___x_536_);
lean_dec(v___x_536_);
v_res_540_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__2(v___x_11941__boxed_538_, v___x_11942__boxed_539_, v___y_537_);
return v_res_540_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__3(uint32_t v___y_541_){
_start:
{
lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; 
v___x_542_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___closed__2));
v___x_543_ = lean_string_push(v___x_542_, v___y_541_);
v___x_544_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_544_, 0, v___x_543_);
return v___x_544_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__3___boxed(lean_object* v___y_545_){
_start:
{
uint32_t v___y_11998__boxed_546_; lean_object* v_res_547_; 
v___y_11998__boxed_546_ = lean_unbox_uint32(v___y_545_);
lean_dec(v___y_545_);
v_res_547_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__3(v___y_11998__boxed_546_);
return v_res_547_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__4(lean_object* v___y_548_){
_start:
{
lean_object* v_fst_549_; lean_object* v_snd_550_; lean_object* v___x_551_; uint8_t v_decide_552_; 
v_fst_549_ = lean_ctor_get(v___y_548_, 0);
v_snd_550_ = lean_ctor_get(v___y_548_, 1);
v___x_551_ = lean_string_utf8_byte_size(v_fst_549_);
v_decide_552_ = lean_nat_dec_eq(v_snd_550_, v___x_551_);
if (v_decide_552_ == 0)
{
lean_object* v___x_554_; uint8_t v_isShared_555_; uint8_t v_isSharedCheck_563_; 
lean_inc(v_snd_550_);
lean_inc(v_fst_549_);
v_isSharedCheck_563_ = !lean_is_exclusive(v___y_548_);
if (v_isSharedCheck_563_ == 0)
{
lean_object* v_unused_564_; lean_object* v_unused_565_; 
v_unused_564_ = lean_ctor_get(v___y_548_, 1);
lean_dec(v_unused_564_);
v_unused_565_ = lean_ctor_get(v___y_548_, 0);
lean_dec(v_unused_565_);
v___x_554_ = v___y_548_;
v_isShared_555_ = v_isSharedCheck_563_;
goto v_resetjp_553_;
}
else
{
lean_dec(v___y_548_);
v___x_554_ = lean_box(0);
v_isShared_555_ = v_isSharedCheck_563_;
goto v_resetjp_553_;
}
v_resetjp_553_:
{
uint32_t v_c_556_; lean_object* v___x_557_; lean_object* v_it_x27_559_; 
v_c_556_ = lean_string_utf8_get_fast(v_fst_549_, v_snd_550_);
v___x_557_ = lean_string_utf8_next_fast(v_fst_549_, v_snd_550_);
lean_dec(v_snd_550_);
if (v_isShared_555_ == 0)
{
lean_ctor_set(v___x_554_, 1, v___x_557_);
v_it_x27_559_ = v___x_554_;
goto v_reusejp_558_;
}
else
{
lean_object* v_reuseFailAlloc_562_; 
v_reuseFailAlloc_562_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_562_, 0, v_fst_549_);
lean_ctor_set(v_reuseFailAlloc_562_, 1, v___x_557_);
v_it_x27_559_ = v_reuseFailAlloc_562_;
goto v_reusejp_558_;
}
v_reusejp_558_:
{
lean_object* v___x_560_; lean_object* v___x_561_; 
v___x_560_ = lean_box_uint32(v_c_556_);
v___x_561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_561_, 0, v_it_x27_559_);
lean_ctor_set(v___x_561_, 1, v___x_560_);
return v___x_561_;
}
}
}
else
{
lean_object* v___x_566_; lean_object* v___x_567_; 
v___x_566_ = lean_box(0);
v___x_567_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_567_, 0, v___y_548_);
lean_ctor_set(v___x_567_, 1, v___x_566_);
return v___x_567_;
}
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_568_; lean_object* v___x_569_; 
v___x_568_ = 34;
v___x_569_ = lean_box_uint32(v___x_568_);
return v___x_569_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__0(void){
_start:
{
lean_object* v___x_570_; lean_object* v___f_571_; 
v___x_570_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__0___boxed__const__1;
v___f_571_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___boxed), 2, 1);
lean_closure_set(v___f_571_, 0, v___x_570_);
return v___f_571_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__1___boxed__const__1(void){
_start:
{
uint32_t v___x_572_; lean_object* v___x_573_; 
v___x_572_ = 39;
v___x_573_ = lean_box_uint32(v___x_572_);
return v___x_573_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__1(void){
_start:
{
lean_object* v___x_574_; lean_object* v___f_575_; 
v___x_574_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__1___boxed__const__1;
v___f_575_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__0___boxed), 2, 1);
lean_closure_set(v___f_575_, 0, v___x_574_);
return v___f_575_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__2(void){
_start:
{
lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___f_578_; 
v___x_576_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__1___boxed__const__1;
v___x_577_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__0___boxed__const__1;
v___f_578_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__2___boxed), 3, 2);
lean_closure_set(v___f_578_, 0, v___x_576_);
lean_closure_set(v___f_578_, 1, v___x_577_);
return v___f_578_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart(lean_object* v_a_584_){
_start:
{
lean_object* v___x_585_; 
lean_inc_ref(v_a_584_);
v___x_585_ = l_Std_Time_parseModifier(v_a_584_);
if (lean_obj_tag(v___x_585_) == 0)
{
lean_object* v_pos_586_; lean_object* v_res_587_; lean_object* v___x_589_; uint8_t v_isShared_590_; uint8_t v_isSharedCheck_595_; 
lean_dec_ref(v_a_584_);
v_pos_586_ = lean_ctor_get(v___x_585_, 0);
v_res_587_ = lean_ctor_get(v___x_585_, 1);
v_isSharedCheck_595_ = !lean_is_exclusive(v___x_585_);
if (v_isSharedCheck_595_ == 0)
{
v___x_589_ = v___x_585_;
v_isShared_590_ = v_isSharedCheck_595_;
goto v_resetjp_588_;
}
else
{
lean_inc(v_res_587_);
lean_inc(v_pos_586_);
lean_dec(v___x_585_);
v___x_589_ = lean_box(0);
v_isShared_590_ = v_isSharedCheck_595_;
goto v_resetjp_588_;
}
v_resetjp_588_:
{
lean_object* v___x_591_; lean_object* v___x_593_; 
v___x_591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_591_, 0, v_res_587_);
if (v_isShared_590_ == 0)
{
lean_ctor_set(v___x_589_, 1, v___x_591_);
v___x_593_ = v___x_589_;
goto v_reusejp_592_;
}
else
{
lean_object* v_reuseFailAlloc_594_; 
v_reuseFailAlloc_594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_594_, 0, v_pos_586_);
lean_ctor_set(v_reuseFailAlloc_594_, 1, v___x_591_);
v___x_593_ = v_reuseFailAlloc_594_;
goto v_reusejp_592_;
}
v_reusejp_592_:
{
return v___x_593_;
}
}
}
else
{
lean_object* v_pos_596_; lean_object* v_err_597_; lean_object* v___x_599_; uint8_t v_isShared_600_; uint8_t v_isSharedCheck_654_; 
v_pos_596_ = lean_ctor_get(v___x_585_, 0);
v_err_597_ = lean_ctor_get(v___x_585_, 1);
v_isSharedCheck_654_ = !lean_is_exclusive(v___x_585_);
if (v_isSharedCheck_654_ == 0)
{
v___x_599_ = v___x_585_;
v_isShared_600_ = v_isSharedCheck_654_;
goto v_resetjp_598_;
}
else
{
lean_inc(v_err_597_);
lean_inc(v_pos_596_);
lean_dec(v___x_585_);
v___x_599_ = lean_box(0);
v_isShared_600_ = v_isSharedCheck_654_;
goto v_resetjp_598_;
}
v_resetjp_598_:
{
lean_object* v_snd_601_; lean_object* v_fst_602_; lean_object* v_snd_603_; uint8_t v_decide_604_; 
v_snd_601_ = lean_ctor_get(v_a_584_, 1);
lean_inc(v_snd_601_);
lean_dec_ref(v_a_584_);
v_fst_602_ = lean_ctor_get(v_pos_596_, 0);
v_snd_603_ = lean_ctor_get(v_pos_596_, 1);
v_decide_604_ = lean_nat_dec_eq(v_snd_601_, v_snd_603_);
lean_dec(v_snd_601_);
if (v_decide_604_ == 0)
{
lean_object* v___x_606_; 
if (v_isShared_600_ == 0)
{
v___x_606_ = v___x_599_;
goto v_reusejp_605_;
}
else
{
lean_object* v_reuseFailAlloc_607_; 
v_reuseFailAlloc_607_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_607_, 0, v_pos_596_);
lean_ctor_set(v_reuseFailAlloc_607_, 1, v_err_597_);
v___x_606_ = v_reuseFailAlloc_607_;
goto v_reusejp_605_;
}
v_reusejp_605_:
{
return v___x_606_;
}
}
else
{
lean_object* v___f_608_; lean_object* v___y_610_; lean_object* v_pos_611_; lean_object* v_snd_612_; lean_object* v___x_626_; uint8_t v_decide_627_; 
lean_inc(v_snd_603_);
lean_dec(v_err_597_);
v___f_608_ = ((lean_object*)(l_Std_Time_instCoeStringFormatPart___closed__0));
v___x_626_ = lean_string_utf8_byte_size(v_fst_602_);
v_decide_627_ = lean_nat_dec_eq(v_snd_603_, v___x_626_);
if (v_decide_627_ == 0)
{
uint32_t v___x_628_; uint32_t v_c_629_; uint8_t v___x_630_; 
v___x_628_ = 92;
v_c_629_ = lean_string_utf8_get_fast(v_fst_602_, v_snd_603_);
v___x_630_ = lean_uint32_dec_eq(v_c_629_, v___x_628_);
if (v___x_630_ == 0)
{
lean_object* v___x_631_; lean_object* v___x_633_; 
v___x_631_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__4));
lean_inc(v_pos_596_);
if (v_isShared_600_ == 0)
{
lean_ctor_set(v___x_599_, 1, v___x_631_);
v___x_633_ = v___x_599_;
goto v_reusejp_632_;
}
else
{
lean_object* v_reuseFailAlloc_634_; 
v_reuseFailAlloc_634_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_634_, 0, v_pos_596_);
lean_ctor_set(v_reuseFailAlloc_634_, 1, v___x_631_);
v___x_633_ = v_reuseFailAlloc_634_;
goto v_reusejp_632_;
}
v_reusejp_632_:
{
lean_inc(v_snd_603_);
v___y_610_ = v___x_633_;
v_pos_611_ = v_pos_596_;
v_snd_612_ = v_snd_603_;
goto v___jp_609_;
}
}
else
{
lean_object* v___x_636_; uint8_t v_isShared_637_; uint8_t v_isSharedCheck_647_; 
lean_inc(v_fst_602_);
lean_del_object(v___x_599_);
v_isSharedCheck_647_ = !lean_is_exclusive(v_pos_596_);
if (v_isSharedCheck_647_ == 0)
{
lean_object* v_unused_648_; lean_object* v_unused_649_; 
v_unused_648_ = lean_ctor_get(v_pos_596_, 1);
lean_dec(v_unused_648_);
v_unused_649_ = lean_ctor_get(v_pos_596_, 0);
lean_dec(v_unused_649_);
v___x_636_ = v_pos_596_;
v_isShared_637_ = v_isSharedCheck_647_;
goto v_resetjp_635_;
}
else
{
lean_dec(v_pos_596_);
v___x_636_ = lean_box(0);
v_isShared_637_ = v_isSharedCheck_647_;
goto v_resetjp_635_;
}
v_resetjp_635_:
{
lean_object* v___f_638_; lean_object* v___f_639_; lean_object* v___x_640_; lean_object* v_it_x27_642_; 
v___f_638_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__5));
v___f_639_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__6));
v___x_640_ = lean_string_utf8_next_fast(v_fst_602_, v_snd_603_);
if (v_isShared_637_ == 0)
{
lean_ctor_set(v___x_636_, 1, v___x_640_);
v_it_x27_642_ = v___x_636_;
goto v_reusejp_641_;
}
else
{
lean_object* v_reuseFailAlloc_646_; 
v_reuseFailAlloc_646_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_646_, 0, v_fst_602_);
lean_ctor_set(v_reuseFailAlloc_646_, 1, v___x_640_);
v_it_x27_642_ = v_reuseFailAlloc_646_;
goto v_reusejp_641_;
}
v_reusejp_641_:
{
lean_object* v___x_643_; 
v___x_643_ = l_Functor_mapRev___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__1___redArg(v___f_639_, v___f_638_, v_it_x27_642_);
if (lean_obj_tag(v___x_643_) == 0)
{
lean_dec(v_snd_603_);
return v___x_643_;
}
else
{
lean_object* v_pos_644_; lean_object* v_snd_645_; 
v_pos_644_ = lean_ctor_get(v___x_643_, 0);
lean_inc(v_pos_644_);
v_snd_645_ = lean_ctor_get(v_pos_644_, 1);
lean_inc(v_snd_645_);
v___y_610_ = v___x_643_;
v_pos_611_ = v_pos_644_;
v_snd_612_ = v_snd_645_;
goto v___jp_609_;
}
}
}
}
}
else
{
lean_object* v___x_650_; lean_object* v___x_652_; 
v___x_650_ = lean_box(0);
lean_inc(v_pos_596_);
if (v_isShared_600_ == 0)
{
lean_ctor_set(v___x_599_, 1, v___x_650_);
v___x_652_ = v___x_599_;
goto v_reusejp_651_;
}
else
{
lean_object* v_reuseFailAlloc_653_; 
v_reuseFailAlloc_653_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_653_, 0, v_pos_596_);
lean_ctor_set(v_reuseFailAlloc_653_, 1, v___x_650_);
v___x_652_ = v_reuseFailAlloc_653_;
goto v_reusejp_651_;
}
v_reusejp_651_:
{
lean_inc(v_snd_603_);
v___y_610_ = v___x_652_;
v_pos_611_ = v_pos_596_;
v_snd_612_ = v_snd_603_;
goto v___jp_609_;
}
}
v___jp_609_:
{
uint8_t v_decide_613_; 
v_decide_613_ = lean_nat_dec_eq(v_snd_603_, v_snd_612_);
lean_dec(v_snd_603_);
if (v_decide_613_ == 0)
{
lean_dec(v_snd_612_);
lean_dec_ref(v_pos_611_);
return v___y_610_;
}
else
{
lean_object* v___f_614_; lean_object* v___x_615_; 
lean_dec_ref(v___y_610_);
v___f_614_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__0);
v___x_615_ = l_Functor_mapRev___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__1___redArg(v___f_614_, v___f_608_, v_pos_611_);
if (lean_obj_tag(v___x_615_) == 0)
{
lean_dec(v_snd_612_);
return v___x_615_;
}
else
{
lean_object* v_pos_616_; lean_object* v_snd_617_; uint8_t v_decide_618_; 
v_pos_616_ = lean_ctor_get(v___x_615_, 0);
v_snd_617_ = lean_ctor_get(v_pos_616_, 1);
v_decide_618_ = lean_nat_dec_eq(v_snd_612_, v_snd_617_);
lean_dec(v_snd_612_);
if (v_decide_618_ == 0)
{
return v___x_615_;
}
else
{
lean_object* v___f_619_; lean_object* v___x_620_; 
lean_inc(v_snd_617_);
lean_inc(v_pos_616_);
lean_dec_ref_known(v___x_615_, 2);
v___f_619_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__1, &l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__1_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__1);
v___x_620_ = l_Functor_mapRev___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__1___redArg(v___f_619_, v___f_608_, v_pos_616_);
if (lean_obj_tag(v___x_620_) == 0)
{
lean_dec(v_snd_617_);
return v___x_620_;
}
else
{
lean_object* v_pos_621_; lean_object* v_snd_622_; uint8_t v_decide_623_; 
v_pos_621_ = lean_ctor_get(v___x_620_, 0);
v_snd_622_ = lean_ctor_get(v_pos_621_, 1);
v_decide_623_ = lean_nat_dec_eq(v_snd_617_, v_snd_622_);
lean_dec(v_snd_617_);
if (v_decide_623_ == 0)
{
return v___x_620_;
}
else
{
lean_object* v___f_624_; lean_object* v___x_625_; 
lean_inc(v_pos_621_);
lean_dec_ref_known(v___x_620_, 2);
v___f_624_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__2, &l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__2_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__2);
v___x_625_ = l_Functor_mapRev___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__1___redArg(v___f_624_, v___f_608_, v_pos_621_);
return v___x_625_;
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
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_specParser_spec__0(lean_object* v_acc_655_, lean_object* v_a_656_){
_start:
{
lean_object* v___x_657_; 
lean_inc_ref(v_a_656_);
v___x_657_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart(v_a_656_);
if (lean_obj_tag(v___x_657_) == 0)
{
lean_object* v_pos_658_; lean_object* v_res_659_; lean_object* v___x_660_; 
lean_dec_ref(v_a_656_);
v_pos_658_ = lean_ctor_get(v___x_657_, 0);
lean_inc(v_pos_658_);
v_res_659_ = lean_ctor_get(v___x_657_, 1);
lean_inc(v_res_659_);
lean_dec_ref_known(v___x_657_, 2);
v___x_660_ = lean_array_push(v_acc_655_, v_res_659_);
v_acc_655_ = v___x_660_;
v_a_656_ = v_pos_658_;
goto _start;
}
else
{
lean_object* v_pos_662_; lean_object* v_err_663_; lean_object* v___x_665_; uint8_t v_isShared_666_; uint8_t v_isSharedCheck_676_; 
v_pos_662_ = lean_ctor_get(v___x_657_, 0);
v_err_663_ = lean_ctor_get(v___x_657_, 1);
v_isSharedCheck_676_ = !lean_is_exclusive(v___x_657_);
if (v_isSharedCheck_676_ == 0)
{
v___x_665_ = v___x_657_;
v_isShared_666_ = v_isSharedCheck_676_;
goto v_resetjp_664_;
}
else
{
lean_inc(v_err_663_);
lean_inc(v_pos_662_);
lean_dec(v___x_657_);
v___x_665_ = lean_box(0);
v_isShared_666_ = v_isSharedCheck_676_;
goto v_resetjp_664_;
}
v_resetjp_664_:
{
lean_object* v_snd_667_; lean_object* v_snd_668_; uint8_t v_decide_669_; 
v_snd_667_ = lean_ctor_get(v_a_656_, 1);
lean_inc(v_snd_667_);
lean_dec_ref(v_a_656_);
v_snd_668_ = lean_ctor_get(v_pos_662_, 1);
v_decide_669_ = lean_nat_dec_eq(v_snd_667_, v_snd_668_);
lean_dec(v_snd_667_);
if (v_decide_669_ == 0)
{
lean_object* v___x_671_; 
lean_dec_ref(v_acc_655_);
if (v_isShared_666_ == 0)
{
v___x_671_ = v___x_665_;
goto v_reusejp_670_;
}
else
{
lean_object* v_reuseFailAlloc_672_; 
v_reuseFailAlloc_672_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_672_, 0, v_pos_662_);
lean_ctor_set(v_reuseFailAlloc_672_, 1, v_err_663_);
v___x_671_ = v_reuseFailAlloc_672_;
goto v_reusejp_670_;
}
v_reusejp_670_:
{
return v___x_671_;
}
}
else
{
lean_object* v___x_674_; 
lean_dec(v_err_663_);
if (v_isShared_666_ == 0)
{
lean_ctor_set_tag(v___x_665_, 0);
lean_ctor_set(v___x_665_, 1, v_acc_655_);
v___x_674_ = v___x_665_;
goto v_reusejp_673_;
}
else
{
lean_object* v_reuseFailAlloc_675_; 
v_reuseFailAlloc_675_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_675_, 0, v_pos_662_);
lean_ctor_set(v_reuseFailAlloc_675_, 1, v_acc_655_);
v___x_674_ = v_reuseFailAlloc_675_;
goto v_reusejp_673_;
}
v_reusejp_673_:
{
return v___x_674_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_specParser(lean_object* v_a_682_){
_start:
{
lean_object* v___x_683_; lean_object* v___x_684_; 
v___x_683_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_specParser___closed__0));
v___x_684_ = l_Std_Internal_Parsec_manyCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_specParser_spec__0(v___x_683_, v_a_682_);
if (lean_obj_tag(v___x_684_) == 0)
{
lean_object* v_pos_685_; lean_object* v_res_686_; lean_object* v___x_688_; uint8_t v_isShared_689_; uint8_t v_isSharedCheck_702_; 
v_pos_685_ = lean_ctor_get(v___x_684_, 0);
v_res_686_ = lean_ctor_get(v___x_684_, 1);
v_isSharedCheck_702_ = !lean_is_exclusive(v___x_684_);
if (v_isSharedCheck_702_ == 0)
{
v___x_688_ = v___x_684_;
v_isShared_689_ = v_isSharedCheck_702_;
goto v_resetjp_687_;
}
else
{
lean_inc(v_res_686_);
lean_inc(v_pos_685_);
lean_dec(v___x_684_);
v___x_688_ = lean_box(0);
v_isShared_689_ = v_isSharedCheck_702_;
goto v_resetjp_687_;
}
v_resetjp_687_:
{
lean_object* v_fst_690_; lean_object* v_snd_691_; lean_object* v___x_692_; uint8_t v_decide_693_; 
v_fst_690_ = lean_ctor_get(v_pos_685_, 0);
v_snd_691_ = lean_ctor_get(v_pos_685_, 1);
v___x_692_ = lean_string_utf8_byte_size(v_fst_690_);
v_decide_693_ = lean_nat_dec_eq(v_snd_691_, v___x_692_);
if (v_decide_693_ == 0)
{
lean_object* v___x_694_; lean_object* v___x_696_; 
lean_dec(v_res_686_);
v___x_694_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_specParser___closed__2));
if (v_isShared_689_ == 0)
{
lean_ctor_set_tag(v___x_688_, 1);
lean_ctor_set(v___x_688_, 1, v___x_694_);
v___x_696_ = v___x_688_;
goto v_reusejp_695_;
}
else
{
lean_object* v_reuseFailAlloc_697_; 
v_reuseFailAlloc_697_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_697_, 0, v_pos_685_);
lean_ctor_set(v_reuseFailAlloc_697_, 1, v___x_694_);
v___x_696_ = v_reuseFailAlloc_697_;
goto v_reusejp_695_;
}
v_reusejp_695_:
{
return v___x_696_;
}
}
else
{
lean_object* v___x_698_; lean_object* v___x_700_; 
v___x_698_ = lean_array_to_list(v_res_686_);
if (v_isShared_689_ == 0)
{
lean_ctor_set(v___x_688_, 1, v___x_698_);
v___x_700_ = v___x_688_;
goto v_reusejp_699_;
}
else
{
lean_object* v_reuseFailAlloc_701_; 
v_reuseFailAlloc_701_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_701_, 0, v_pos_685_);
lean_ctor_set(v_reuseFailAlloc_701_, 1, v___x_698_);
v___x_700_ = v_reuseFailAlloc_701_;
goto v_reusejp_699_;
}
v_reusejp_699_:
{
return v___x_700_;
}
}
}
}
else
{
lean_object* v_pos_703_; lean_object* v_err_704_; lean_object* v___x_706_; uint8_t v_isShared_707_; uint8_t v_isSharedCheck_711_; 
v_pos_703_ = lean_ctor_get(v___x_684_, 0);
v_err_704_ = lean_ctor_get(v___x_684_, 1);
v_isSharedCheck_711_ = !lean_is_exclusive(v___x_684_);
if (v_isSharedCheck_711_ == 0)
{
v___x_706_ = v___x_684_;
v_isShared_707_ = v_isSharedCheck_711_;
goto v_resetjp_705_;
}
else
{
lean_inc(v_err_704_);
lean_inc(v_pos_703_);
lean_dec(v___x_684_);
v___x_706_ = lean_box(0);
v_isShared_707_ = v_isSharedCheck_711_;
goto v_resetjp_705_;
}
v_resetjp_705_:
{
lean_object* v___x_709_; 
if (v_isShared_707_ == 0)
{
v___x_709_ = v___x_706_;
goto v_reusejp_708_;
}
else
{
lean_object* v_reuseFailAlloc_710_; 
v_reuseFailAlloc_710_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_710_, 0, v_pos_703_);
lean_ctor_set(v_reuseFailAlloc_710_, 1, v_err_704_);
v___x_709_ = v_reuseFailAlloc_710_;
goto v_reusejp_708_;
}
v_reusejp_708_:
{
return v___x_709_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii_spec__1(uint32_t v_a_712_, lean_object* v_x_713_, lean_object* v_x_714_){
_start:
{
lean_object* v_zero_715_; uint8_t v_isZero_716_; 
v_zero_715_ = lean_unsigned_to_nat(0u);
v_isZero_716_ = lean_nat_dec_eq(v_x_713_, v_zero_715_);
if (v_isZero_716_ == 1)
{
lean_dec(v_x_713_);
return v_x_714_;
}
else
{
lean_object* v_one_717_; lean_object* v_n_718_; lean_object* v___x_719_; 
v_one_717_ = lean_unsigned_to_nat(1u);
v_n_718_ = lean_nat_sub(v_x_713_, v_one_717_);
lean_dec(v_x_713_);
v___x_719_ = lean_string_push(v_x_714_, v_a_712_);
v_x_713_ = v_n_718_;
v_x_714_ = v___x_719_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii_spec__1___boxed(lean_object* v_a_721_, lean_object* v_x_722_, lean_object* v_x_723_){
_start:
{
uint32_t v_a_boxed_724_; lean_object* v_res_725_; 
v_a_boxed_724_ = lean_unbox_uint32(v_a_721_);
lean_dec(v_a_721_);
v_res_725_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii_spec__1(v_a_boxed_724_, v_x_722_, v_x_723_);
return v_res_725_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii_spec__0___redArg(lean_object* v___x_726_, lean_object* v_s_727_, lean_object* v_a_728_, lean_object* v_b_729_){
_start:
{
uint8_t v_decide_730_; 
v_decide_730_ = lean_nat_dec_eq(v_a_728_, v___x_726_);
if (v_decide_730_ == 0)
{
lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; 
v___x_731_ = lean_string_utf8_next_fast(v_s_727_, v_a_728_);
lean_dec(v_a_728_);
v___x_732_ = lean_unsigned_to_nat(1u);
v___x_733_ = lean_nat_add(v_b_729_, v___x_732_);
lean_dec(v_b_729_);
v_a_728_ = v___x_731_;
v_b_729_ = v___x_733_;
goto _start;
}
else
{
lean_dec(v_a_728_);
return v_b_729_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii_spec__0___redArg___boxed(lean_object* v___x_735_, lean_object* v_s_736_, lean_object* v_a_737_, lean_object* v_b_738_){
_start:
{
lean_object* v_res_739_; 
v_res_739_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii_spec__0___redArg(v___x_735_, v_s_736_, v_a_737_, v_b_738_);
lean_dec_ref(v_s_736_);
lean_dec(v___x_735_);
return v_res_739_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii(lean_object* v_n_740_, uint32_t v_a_741_, lean_object* v_s_742_){
_start:
{
lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; 
v___x_743_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___closed__2));
v___x_744_ = lean_unsigned_to_nat(0u);
v___x_745_ = lean_string_utf8_byte_size(v_s_742_);
v___x_746_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii_spec__0___redArg(v___x_745_, v_s_742_, v___x_744_, v___x_744_);
v___x_747_ = lean_nat_sub(v_n_740_, v___x_746_);
lean_dec(v___x_746_);
v___x_748_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii_spec__1(v_a_741_, v___x_747_, v___x_743_);
v___x_749_ = lean_string_append(v___x_748_, v_s_742_);
return v___x_749_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii___boxed(lean_object* v_n_750_, lean_object* v_a_751_, lean_object* v_s_752_){
_start:
{
uint32_t v_a_boxed_753_; lean_object* v_res_754_; 
v_a_boxed_753_ = lean_unbox_uint32(v_a_751_);
lean_dec(v_a_751_);
v_res_754_ = l___private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii(v_n_750_, v_a_boxed_753_, v_s_752_);
lean_dec_ref(v_s_752_);
lean_dec(v_n_750_);
return v_res_754_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii_spec__0(lean_object* v___x_755_, lean_object* v___x_756_, lean_object* v_s_757_, lean_object* v_inst_758_, lean_object* v_R_759_, lean_object* v_a_760_, lean_object* v_b_761_, lean_object* v_c_762_){
_start:
{
lean_object* v___x_763_; 
v___x_763_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii_spec__0___redArg(v___x_755_, v_s_757_, v_a_760_, v_b_761_);
return v___x_763_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii_spec__0___boxed(lean_object* v___x_764_, lean_object* v___x_765_, lean_object* v_s_766_, lean_object* v_inst_767_, lean_object* v_R_768_, lean_object* v_a_769_, lean_object* v_b_770_, lean_object* v_c_771_){
_start:
{
lean_object* v_res_772_; 
v_res_772_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii_spec__0(v___x_764_, v___x_765_, v_s_766_, v_inst_767_, v_R_768_, v_a_769_, v_b_770_, v_c_771_);
lean_dec_ref(v_s_766_);
lean_dec_ref(v___x_765_);
lean_dec(v___x_764_);
return v_res_772_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_rightPadAscii(lean_object* v_n_773_, uint32_t v_a_774_, lean_object* v_s_775_){
_start:
{
lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; 
v___x_776_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___closed__2));
v___x_777_ = lean_unsigned_to_nat(0u);
v___x_778_ = lean_string_utf8_byte_size(v_s_775_);
v___x_779_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii_spec__0___redArg(v___x_778_, v_s_775_, v___x_777_, v___x_777_);
v___x_780_ = lean_nat_sub(v_n_773_, v___x_779_);
lean_dec(v___x_779_);
v___x_781_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii_spec__1(v_a_774_, v___x_780_, v___x_776_);
v___x_782_ = lean_string_append(v_s_775_, v___x_781_);
lean_dec_ref(v___x_781_);
return v___x_782_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_rightPadAscii___boxed(lean_object* v_n_783_, lean_object* v_a_784_, lean_object* v_s_785_){
_start:
{
uint32_t v_a_boxed_786_; lean_object* v_res_787_; 
v_a_boxed_786_ = lean_unbox_uint32(v_a_784_);
lean_dec(v_a_784_);
v_res_787_ = l___private_Std_Time_Format_Basic_0__Std_Time_rightPadAscii(v_n_783_, v_a_boxed_786_, v_s_785_);
lean_dec(v_n_783_);
return v_res_787_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Std_Time_Format_Basic_0__Std_Time_pad_spec__0(lean_object* v_x_788_, lean_object* v_x_789_){
_start:
{
lean_object* v_zero_790_; uint8_t v_isZero_791_; 
v_zero_790_ = lean_unsigned_to_nat(0u);
v_isZero_791_ = lean_nat_dec_eq(v_x_788_, v_zero_790_);
if (v_isZero_791_ == 1)
{
lean_dec(v_x_788_);
return v_x_789_;
}
else
{
uint32_t v___x_792_; lean_object* v_one_793_; lean_object* v_n_794_; lean_object* v___x_795_; 
v___x_792_ = 48;
v_one_793_ = lean_unsigned_to_nat(1u);
v_n_794_ = lean_nat_sub(v_x_788_, v_one_793_);
lean_dec(v_x_788_);
v___x_795_ = lean_string_push(v_x_789_, v___x_792_);
v_x_788_ = v_n_794_;
v_x_789_ = v___x_795_;
goto _start;
}
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0(void){
_start:
{
lean_object* v___x_797_; lean_object* v___x_798_; 
v___x_797_ = lean_unsigned_to_nat(0u);
v___x_798_ = lean_nat_to_int(v___x_797_);
return v___x_798_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_pad(lean_object* v_size_800_, lean_object* v_n_801_){
_start:
{
lean_object* v___x_802_; lean_object* v_digits_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v_padded_808_; lean_object* v___x_809_; uint8_t v___x_810_; 
v___x_802_ = lean_nat_abs(v_n_801_);
v_digits_803_ = l_Nat_reprFast(v___x_802_);
lean_dec(v___x_802_);
v___x_804_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___closed__2));
v___x_805_ = lean_string_length(v_digits_803_);
v___x_806_ = lean_nat_sub(v_size_800_, v___x_805_);
v___x_807_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Std_Time_Format_Basic_0__Std_Time_pad_spec__0(v___x_806_, v___x_804_);
v_padded_808_ = lean_string_append(v___x_807_, v_digits_803_);
lean_dec_ref(v_digits_803_);
v___x_809_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___x_810_ = lean_int_dec_lt(v_n_801_, v___x_809_);
if (v___x_810_ == 0)
{
return v_padded_808_;
}
else
{
lean_object* v___x_811_; lean_object* v___x_812_; 
v___x_811_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__1));
v___x_812_ = lean_string_append(v___x_811_, v_padded_808_);
lean_dec_ref(v_padded_808_);
return v___x_812_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_pad___boxed(lean_object* v_size_813_, lean_object* v_n_814_){
_start:
{
lean_object* v_res_815_; 
v_res_815_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v_size_813_, v_n_814_);
lean_dec(v_n_814_);
lean_dec(v_size_813_);
return v_res_815_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_padFourDigitYear___closed__0(void){
_start:
{
lean_object* v___x_816_; lean_object* v___x_817_; 
v___x_816_ = lean_unsigned_to_nat(9999u);
v___x_817_ = lean_nat_to_int(v___x_816_);
return v___x_817_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_padFourDigitYear(lean_object* v_n_819_){
_start:
{
lean_object* v___x_820_; uint8_t v___x_821_; 
v___x_820_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_padFourDigitYear___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_padFourDigitYear___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_padFourDigitYear___closed__0);
v___x_821_ = lean_int_dec_lt(v___x_820_, v_n_819_);
if (v___x_821_ == 0)
{
lean_object* v___x_822_; lean_object* v___x_823_; 
v___x_822_ = lean_unsigned_to_nat(4u);
v___x_823_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v___x_822_, v_n_819_);
return v___x_823_;
}
else
{
lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; 
v___x_824_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_padFourDigitYear___closed__1));
v___x_825_ = l_Int_repr(v_n_819_);
v___x_826_ = lean_string_append(v___x_824_, v___x_825_);
lean_dec_ref(v___x_825_);
return v___x_826_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_padFourDigitYear___boxed(lean_object* v_n_827_){
_start:
{
lean_object* v_res_828_; 
v_res_828_ = l___private_Std_Time_Format_Basic_0__Std_Time_padFourDigitYear(v_n_827_);
lean_dec(v_n_827_);
return v_res_828_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_monthNames(lean_object* v_symbols_829_, uint8_t v_x_830_){
_start:
{
switch(v_x_830_)
{
case 1:
{
lean_object* v_monthLong_831_; 
v_monthLong_831_ = lean_ctor_get(v_symbols_829_, 0);
lean_inc_ref(v_monthLong_831_);
return v_monthLong_831_;
}
case 2:
{
lean_object* v_monthNarrow_832_; 
v_monthNarrow_832_ = lean_ctor_get(v_symbols_829_, 2);
lean_inc_ref(v_monthNarrow_832_);
return v_monthNarrow_832_;
}
default: 
{
lean_object* v_monthShort_833_; 
v_monthShort_833_ = lean_ctor_get(v_symbols_829_, 1);
lean_inc_ref(v_monthShort_833_);
return v_monthShort_833_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_monthNames___boxed(lean_object* v_symbols_834_, lean_object* v_x_835_){
_start:
{
uint8_t v_x_30__boxed_836_; lean_object* v_res_837_; 
v_x_30__boxed_836_ = lean_unbox(v_x_835_);
v_res_837_ = l___private_Std_Time_Format_Basic_0__Std_Time_monthNames(v_symbols_834_, v_x_30__boxed_836_);
lean_dec_ref(v_symbols_834_);
return v_res_837_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_weekdayNames(lean_object* v_symbols_838_, uint8_t v_x_839_){
_start:
{
switch(v_x_839_)
{
case 0:
{
lean_object* v_weekdayShort_840_; 
v_weekdayShort_840_ = lean_ctor_get(v_symbols_838_, 4);
lean_inc_ref(v_weekdayShort_840_);
return v_weekdayShort_840_;
}
case 1:
{
lean_object* v_weekdayLong_841_; 
v_weekdayLong_841_ = lean_ctor_get(v_symbols_838_, 3);
lean_inc_ref(v_weekdayLong_841_);
return v_weekdayLong_841_;
}
case 2:
{
lean_object* v_weekdayNarrow_842_; 
v_weekdayNarrow_842_ = lean_ctor_get(v_symbols_838_, 5);
lean_inc_ref(v_weekdayNarrow_842_);
return v_weekdayNarrow_842_;
}
default: 
{
lean_object* v_weekdayTwoLetter_843_; 
v_weekdayTwoLetter_843_ = lean_ctor_get(v_symbols_838_, 6);
lean_inc_ref(v_weekdayTwoLetter_843_);
return v_weekdayTwoLetter_843_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_weekdayNames___boxed(lean_object* v_symbols_844_, lean_object* v_x_845_){
_start:
{
uint8_t v_x_32__boxed_846_; lean_object* v_res_847_; 
v_x_32__boxed_846_ = lean_unbox(v_x_845_);
v_res_847_ = l___private_Std_Time_Format_Basic_0__Std_Time_weekdayNames(v_symbols_844_, v_x_32__boxed_846_);
lean_dec_ref(v_symbols_844_);
return v_res_847_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_eraNames(lean_object* v_symbols_848_, uint8_t v_x_849_){
_start:
{
switch(v_x_849_)
{
case 1:
{
lean_object* v_eraLong_850_; 
v_eraLong_850_ = lean_ctor_get(v_symbols_848_, 8);
lean_inc_ref(v_eraLong_850_);
return v_eraLong_850_;
}
case 2:
{
lean_object* v_eraNarrow_851_; 
v_eraNarrow_851_ = lean_ctor_get(v_symbols_848_, 9);
lean_inc_ref(v_eraNarrow_851_);
return v_eraNarrow_851_;
}
default: 
{
lean_object* v_eraShort_852_; 
v_eraShort_852_ = lean_ctor_get(v_symbols_848_, 7);
lean_inc_ref(v_eraShort_852_);
return v_eraShort_852_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_eraNames___boxed(lean_object* v_symbols_853_, lean_object* v_x_854_){
_start:
{
uint8_t v_x_30__boxed_855_; lean_object* v_res_856_; 
v_x_30__boxed_855_ = lean_unbox(v_x_854_);
v_res_856_ = l___private_Std_Time_Format_Basic_0__Std_Time_eraNames(v_symbols_853_, v_x_30__boxed_855_);
lean_dec_ref(v_symbols_853_);
return v_res_856_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_quarterNames(lean_object* v_symbols_857_, uint8_t v_x_858_){
_start:
{
switch(v_x_858_)
{
case 0:
{
lean_object* v_quarterShort_859_; 
v_quarterShort_859_ = lean_ctor_get(v_symbols_857_, 10);
lean_inc_ref(v_quarterShort_859_);
return v_quarterShort_859_;
}
case 1:
{
lean_object* v_quarterLong_860_; 
v_quarterLong_860_ = lean_ctor_get(v_symbols_857_, 11);
lean_inc_ref(v_quarterLong_860_);
return v_quarterLong_860_;
}
default: 
{
lean_object* v_quarterNarrow_861_; 
v_quarterNarrow_861_ = lean_ctor_get(v_symbols_857_, 12);
lean_inc_ref(v_quarterNarrow_861_);
return v_quarterNarrow_861_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_quarterNames___boxed(lean_object* v_symbols_862_, lean_object* v_x_863_){
_start:
{
uint8_t v_x_30__boxed_864_; lean_object* v_res_865_; 
v_x_30__boxed_864_ = lean_unbox(v_x_863_);
v_res_865_ = l___private_Std_Time_Format_Basic_0__Std_Time_quarterNames(v_symbols_862_, v_x_30__boxed_864_);
lean_dec_ref(v_symbols_862_);
return v_res_865_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_markerNames(lean_object* v_symbols_866_, uint8_t v_x_867_){
_start:
{
switch(v_x_867_)
{
case 1:
{
lean_object* v_amLong_868_; lean_object* v_pmLong_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; 
v_amLong_868_ = lean_ctor_get(v_symbols_866_, 15);
lean_inc_ref(v_amLong_868_);
v_pmLong_869_ = lean_ctor_get(v_symbols_866_, 16);
lean_inc_ref(v_pmLong_869_);
lean_dec_ref(v_symbols_866_);
v___x_870_ = lean_unsigned_to_nat(2u);
v___x_871_ = lean_mk_empty_array_with_capacity(v___x_870_);
v___x_872_ = lean_array_push(v___x_871_, v_amLong_868_);
v___x_873_ = lean_array_push(v___x_872_, v_pmLong_869_);
return v___x_873_;
}
case 2:
{
lean_object* v_amNarrow_874_; lean_object* v_pmNarrow_875_; lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; 
v_amNarrow_874_ = lean_ctor_get(v_symbols_866_, 17);
lean_inc_ref(v_amNarrow_874_);
v_pmNarrow_875_ = lean_ctor_get(v_symbols_866_, 18);
lean_inc_ref(v_pmNarrow_875_);
lean_dec_ref(v_symbols_866_);
v___x_876_ = lean_unsigned_to_nat(2u);
v___x_877_ = lean_mk_empty_array_with_capacity(v___x_876_);
v___x_878_ = lean_array_push(v___x_877_, v_amNarrow_874_);
v___x_879_ = lean_array_push(v___x_878_, v_pmNarrow_875_);
return v___x_879_;
}
default: 
{
lean_object* v_amShort_880_; lean_object* v_pmShort_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; 
v_amShort_880_ = lean_ctor_get(v_symbols_866_, 13);
lean_inc_ref(v_amShort_880_);
v_pmShort_881_ = lean_ctor_get(v_symbols_866_, 14);
lean_inc_ref(v_pmShort_881_);
lean_dec_ref(v_symbols_866_);
v___x_882_ = lean_unsigned_to_nat(2u);
v___x_883_ = lean_mk_empty_array_with_capacity(v___x_882_);
v___x_884_ = lean_array_push(v___x_883_, v_amShort_880_);
v___x_885_ = lean_array_push(v___x_884_, v_pmShort_881_);
return v___x_885_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_markerNames___boxed(lean_object* v_symbols_886_, lean_object* v_x_887_){
_start:
{
uint8_t v_x_95__boxed_888_; lean_object* v_res_889_; 
v_x_95__boxed_888_ = lean_unbox(v_x_887_);
v_res_889_ = l___private_Std_Time_Format_Basic_0__Std_Time_markerNames(v_symbols_886_, v_x_95__boxed_888_);
return v_res_889_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_dayPeriodNames(lean_object* v_symbols_890_, uint8_t v_text_891_){
_start:
{
lean_object* v___y_893_; 
switch(v_text_891_)
{
case 1:
{
lean_object* v_dayPeriodLong_904_; 
v_dayPeriodLong_904_ = lean_ctor_get(v_symbols_890_, 20);
lean_inc_ref(v_dayPeriodLong_904_);
lean_dec_ref(v_symbols_890_);
v___y_893_ = v_dayPeriodLong_904_;
goto v___jp_892_;
}
case 2:
{
lean_object* v_dayPeriodNarrow_905_; 
v_dayPeriodNarrow_905_ = lean_ctor_get(v_symbols_890_, 21);
lean_inc_ref(v_dayPeriodNarrow_905_);
lean_dec_ref(v_symbols_890_);
v___y_893_ = v_dayPeriodNarrow_905_;
goto v___jp_892_;
}
default: 
{
lean_object* v_dayPeriodShort_906_; 
v_dayPeriodShort_906_ = lean_ctor_get(v_symbols_890_, 19);
lean_inc_ref(v_dayPeriodShort_906_);
lean_dec_ref(v_symbols_890_);
v___y_893_ = v_dayPeriodShort_906_;
goto v___jp_892_;
}
}
v___jp_892_:
{
lean_object* v_am_894_; lean_object* v_pm_895_; lean_object* v_noon_896_; lean_object* v_midnight_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; 
v_am_894_ = lean_ctor_get(v___y_893_, 0);
lean_inc_ref(v_am_894_);
v_pm_895_ = lean_ctor_get(v___y_893_, 1);
lean_inc_ref(v_pm_895_);
v_noon_896_ = lean_ctor_get(v___y_893_, 2);
lean_inc_ref(v_noon_896_);
v_midnight_897_ = lean_ctor_get(v___y_893_, 3);
lean_inc_ref(v_midnight_897_);
lean_dec_ref(v___y_893_);
v___x_898_ = lean_unsigned_to_nat(4u);
v___x_899_ = lean_mk_empty_array_with_capacity(v___x_898_);
v___x_900_ = lean_array_push(v___x_899_, v_midnight_897_);
v___x_901_ = lean_array_push(v___x_900_, v_noon_896_);
v___x_902_ = lean_array_push(v___x_901_, v_am_894_);
v___x_903_ = lean_array_push(v___x_902_, v_pm_895_);
return v___x_903_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_dayPeriodNames___boxed(lean_object* v_symbols_907_, lean_object* v_text_908_){
_start:
{
uint8_t v_text_boxed_909_; lean_object* v_res_910_; 
v_text_boxed_909_ = lean_unbox(v_text_908_);
v_res_910_ = l___private_Std_Time_Format_Basic_0__Std_Time_dayPeriodNames(v_symbols_907_, v_text_boxed_909_);
return v_res_910_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_extendedDayPeriodNames(lean_object* v_symbols_911_, uint8_t v_x_912_){
_start:
{
switch(v_x_912_)
{
case 1:
{
lean_object* v_extendedDayPeriodLong_913_; 
v_extendedDayPeriodLong_913_ = lean_ctor_get(v_symbols_911_, 23);
lean_inc_ref(v_extendedDayPeriodLong_913_);
return v_extendedDayPeriodLong_913_;
}
case 2:
{
lean_object* v_extendedDayPeriodNarrow_914_; 
v_extendedDayPeriodNarrow_914_ = lean_ctor_get(v_symbols_911_, 24);
lean_inc_ref(v_extendedDayPeriodNarrow_914_);
return v_extendedDayPeriodNarrow_914_;
}
default: 
{
lean_object* v_extendedDayPeriodShort_915_; 
v_extendedDayPeriodShort_915_ = lean_ctor_get(v_symbols_911_, 22);
lean_inc_ref(v_extendedDayPeriodShort_915_);
return v_extendedDayPeriodShort_915_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_extendedDayPeriodNames___boxed(lean_object* v_symbols_916_, lean_object* v_x_917_){
_start:
{
uint8_t v_x_30__boxed_918_; lean_object* v_res_919_; 
v_x_30__boxed_918_ = lean_unbox(v_x_917_);
v_res_919_ = l___private_Std_Time_Format_Basic_0__Std_Time_extendedDayPeriodNames(v_symbols_916_, v_x_30__boxed_918_);
lean_dec_ref(v_symbols_916_);
return v_res_919_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_monthIndex___closed__0(void){
_start:
{
lean_object* v___x_920_; lean_object* v___x_921_; 
v___x_920_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_921_ = lean_int_neg(v___x_920_);
return v___x_921_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_monthIndex(lean_object* v_month_922_){
_start:
{
lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; 
v___x_923_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_monthIndex___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_monthIndex___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_monthIndex___closed__0);
v___x_924_ = lean_int_add(v_month_922_, v___x_923_);
v___x_925_ = l_Int_toNat(v___x_924_);
lean_dec(v___x_924_);
return v___x_925_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_monthIndex___boxed(lean_object* v_month_926_){
_start:
{
lean_object* v_res_927_; 
v_res_927_ = l___private_Std_Time_Format_Basic_0__Std_Time_monthIndex(v_month_926_);
lean_dec(v_month_926_);
return v_res_927_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Std_Time_Format_Basic_0__Std_Time_monthOfIndex_spec__0(lean_object* v_a_928_){
_start:
{
lean_object* v___x_929_; 
v___x_929_ = lean_nat_to_int(v_a_928_);
return v___x_929_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_monthOfIndex(lean_object* v_i_930_){
_start:
{
lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; 
v___x_931_ = lean_nat_to_int(v_i_930_);
v___x_932_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_933_ = lean_int_add(v___x_931_, v___x_932_);
lean_dec(v___x_931_);
return v___x_933_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_weekdayIndex(uint8_t v_weekday_934_){
_start:
{
lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; 
v___x_935_ = l_Std_Time_Weekday_toOrdinal(v_weekday_934_);
v___x_936_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_monthIndex___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_monthIndex___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_monthIndex___closed__0);
v___x_937_ = lean_int_add(v___x_935_, v___x_936_);
lean_dec(v___x_935_);
v___x_938_ = l_Int_toNat(v___x_937_);
lean_dec(v___x_937_);
return v___x_938_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_weekdayIndex___boxed(lean_object* v_weekday_939_){
_start:
{
uint8_t v_weekday_boxed_940_; lean_object* v_res_941_; 
v_weekday_boxed_940_ = lean_unbox(v_weekday_939_);
v_res_941_ = l___private_Std_Time_Format_Basic_0__Std_Time_weekdayIndex(v_weekday_boxed_940_);
return v_res_941_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Time_Format_Basic_0__Std_Time_weekdayOfIndex(lean_object* v_i_942_){
_start:
{
lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; uint8_t v___x_946_; 
v___x_943_ = lean_nat_to_int(v_i_942_);
v___x_944_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_945_ = lean_int_add(v___x_943_, v___x_944_);
lean_dec(v___x_943_);
v___x_946_ = l_Std_Time_Weekday_ofOrdinal(v___x_945_);
lean_dec(v___x_945_);
return v___x_946_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_weekdayOfIndex___boxed(lean_object* v_i_947_){
_start:
{
uint8_t v_res_948_; lean_object* v_r_949_; 
v_res_948_ = l___private_Std_Time_Format_Basic_0__Std_Time_weekdayOfIndex(v_i_947_);
v_r_949_ = lean_box(v_res_948_);
return v_r_949_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_eraIndex(uint8_t v_x_950_){
_start:
{
if (v_x_950_ == 0)
{
lean_object* v___x_951_; 
v___x_951_ = lean_unsigned_to_nat(0u);
return v___x_951_;
}
else
{
lean_object* v___x_952_; 
v___x_952_ = lean_unsigned_to_nat(1u);
return v___x_952_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_eraIndex___boxed(lean_object* v_x_953_){
_start:
{
uint8_t v_x_40__boxed_954_; lean_object* v_res_955_; 
v_x_40__boxed_954_ = lean_unbox(v_x_953_);
v_res_955_ = l___private_Std_Time_Format_Basic_0__Std_Time_eraIndex(v_x_40__boxed_954_);
return v_res_955_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Time_Format_Basic_0__Std_Time_eraOfIndex(lean_object* v_i_956_){
_start:
{
lean_object* v___x_957_; uint8_t v___x_958_; 
v___x_957_ = lean_unsigned_to_nat(0u);
v___x_958_ = lean_nat_dec_eq(v_i_956_, v___x_957_);
if (v___x_958_ == 0)
{
uint8_t v___x_959_; 
v___x_959_ = 1;
return v___x_959_;
}
else
{
uint8_t v___x_960_; 
v___x_960_ = 0;
return v___x_960_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_eraOfIndex___boxed(lean_object* v_i_961_){
_start:
{
uint8_t v_res_962_; lean_object* v_r_963_; 
v_res_962_ = l___private_Std_Time_Format_Basic_0__Std_Time_eraOfIndex(v_i_961_);
lean_dec(v_i_961_);
v_r_963_ = lean_box(v_res_962_);
return v_r_963_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_quarterIndex(lean_object* v_quarter_964_){
_start:
{
lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; 
v___x_965_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_monthIndex___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_monthIndex___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_monthIndex___closed__0);
v___x_966_ = lean_int_add(v_quarter_964_, v___x_965_);
v___x_967_ = l_Int_toNat(v___x_966_);
lean_dec(v___x_966_);
return v___x_967_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_quarterIndex___boxed(lean_object* v_quarter_968_){
_start:
{
lean_object* v_res_969_; 
v_res_969_ = l___private_Std_Time_Format_Basic_0__Std_Time_quarterIndex(v_quarter_968_);
lean_dec(v_quarter_968_);
return v_res_969_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_quarterOfIndex(lean_object* v_i_970_){
_start:
{
lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; 
v___x_971_ = lean_nat_to_int(v_i_970_);
v___x_972_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_973_ = lean_int_add(v___x_971_, v___x_972_);
lean_dec(v___x_971_);
return v___x_973_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_markerIndex(uint8_t v_x_974_){
_start:
{
if (v_x_974_ == 0)
{
lean_object* v___x_975_; 
v___x_975_ = lean_unsigned_to_nat(0u);
return v___x_975_;
}
else
{
lean_object* v___x_976_; 
v___x_976_ = lean_unsigned_to_nat(1u);
return v___x_976_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_markerIndex___boxed(lean_object* v_x_977_){
_start:
{
uint8_t v_x_40__boxed_978_; lean_object* v_res_979_; 
v_x_40__boxed_978_ = lean_unbox(v_x_977_);
v_res_979_ = l___private_Std_Time_Format_Basic_0__Std_Time_markerIndex(v_x_40__boxed_978_);
return v_res_979_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Time_Format_Basic_0__Std_Time_markerOfIndex(lean_object* v_i_980_){
_start:
{
lean_object* v___x_981_; uint8_t v___x_982_; 
v___x_981_ = lean_unsigned_to_nat(0u);
v___x_982_ = lean_nat_dec_eq(v_i_980_, v___x_981_);
if (v___x_982_ == 0)
{
uint8_t v___x_983_; 
v___x_983_ = 1;
return v___x_983_;
}
else
{
uint8_t v___x_984_; 
v___x_984_ = 0;
return v___x_984_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_markerOfIndex___boxed(lean_object* v_i_985_){
_start:
{
uint8_t v_res_986_; lean_object* v_r_987_; 
v_res_986_ = l___private_Std_Time_Format_Basic_0__Std_Time_markerOfIndex(v_i_985_);
lean_dec(v_i_985_);
v_r_987_ = lean_box(v_res_986_);
return v_r_987_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_dayPeriodIndex(uint8_t v_x_988_){
_start:
{
switch(v_x_988_)
{
case 0:
{
lean_object* v___x_989_; 
v___x_989_ = lean_unsigned_to_nat(2u);
return v___x_989_;
}
case 1:
{
lean_object* v___x_990_; 
v___x_990_ = lean_unsigned_to_nat(3u);
return v___x_990_;
}
case 2:
{
lean_object* v___x_991_; 
v___x_991_ = lean_unsigned_to_nat(1u);
return v___x_991_;
}
default: 
{
lean_object* v___x_992_; 
v___x_992_ = lean_unsigned_to_nat(0u);
return v___x_992_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_dayPeriodIndex___boxed(lean_object* v_x_993_){
_start:
{
uint8_t v_x_76__boxed_994_; lean_object* v_res_995_; 
v_x_76__boxed_994_ = lean_unbox(v_x_993_);
v_res_995_ = l___private_Std_Time_Format_Basic_0__Std_Time_dayPeriodIndex(v_x_76__boxed_994_);
return v_res_995_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Time_Format_Basic_0__Std_Time_dayPeriodOfIndex(lean_object* v_x_996_){
_start:
{
lean_object* v___x_997_; uint8_t v___x_998_; 
v___x_997_ = lean_unsigned_to_nat(0u);
v___x_998_ = lean_nat_dec_eq(v_x_996_, v___x_997_);
if (v___x_998_ == 0)
{
lean_object* v___x_999_; uint8_t v___x_1000_; 
v___x_999_ = lean_unsigned_to_nat(1u);
v___x_1000_ = lean_nat_dec_eq(v_x_996_, v___x_999_);
if (v___x_1000_ == 0)
{
lean_object* v___x_1001_; uint8_t v___x_1002_; 
v___x_1001_ = lean_unsigned_to_nat(2u);
v___x_1002_ = lean_nat_dec_eq(v_x_996_, v___x_1001_);
if (v___x_1002_ == 0)
{
uint8_t v___x_1003_; 
v___x_1003_ = 1;
return v___x_1003_;
}
else
{
uint8_t v___x_1004_; 
v___x_1004_ = 0;
return v___x_1004_;
}
}
else
{
uint8_t v___x_1005_; 
v___x_1005_ = 2;
return v___x_1005_;
}
}
else
{
uint8_t v___x_1006_; 
v___x_1006_ = 3;
return v___x_1006_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_dayPeriodOfIndex___boxed(lean_object* v_x_1007_){
_start:
{
uint8_t v_res_1008_; lean_object* v_r_1009_; 
v_res_1008_ = l___private_Std_Time_Format_Basic_0__Std_Time_dayPeriodOfIndex(v_x_1007_);
lean_dec(v_x_1007_);
v_r_1009_ = lean_box(v_res_1008_);
return v_r_1009_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_extendedDayPeriodIndex(uint8_t v_x_1010_){
_start:
{
switch(v_x_1010_)
{
case 0:
{
lean_object* v___x_1011_; 
v___x_1011_ = lean_unsigned_to_nat(0u);
return v___x_1011_;
}
case 1:
{
lean_object* v___x_1012_; 
v___x_1012_ = lean_unsigned_to_nat(1u);
return v___x_1012_;
}
case 2:
{
lean_object* v___x_1013_; 
v___x_1013_ = lean_unsigned_to_nat(2u);
return v___x_1013_;
}
case 3:
{
lean_object* v___x_1014_; 
v___x_1014_ = lean_unsigned_to_nat(3u);
return v___x_1014_;
}
case 4:
{
lean_object* v___x_1015_; 
v___x_1015_ = lean_unsigned_to_nat(4u);
return v___x_1015_;
}
default: 
{
lean_object* v___x_1016_; 
v___x_1016_ = lean_unsigned_to_nat(5u);
return v___x_1016_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_extendedDayPeriodIndex___boxed(lean_object* v_x_1017_){
_start:
{
uint8_t v_x_112__boxed_1018_; lean_object* v_res_1019_; 
v_x_112__boxed_1018_ = lean_unbox(v_x_1017_);
v_res_1019_ = l___private_Std_Time_Format_Basic_0__Std_Time_extendedDayPeriodIndex(v_x_112__boxed_1018_);
return v_res_1019_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Time_Format_Basic_0__Std_Time_extendedDayPeriodOfIndex(lean_object* v_x_1020_){
_start:
{
lean_object* v___x_1021_; uint8_t v___x_1022_; 
v___x_1021_ = lean_unsigned_to_nat(0u);
v___x_1022_ = lean_nat_dec_eq(v_x_1020_, v___x_1021_);
if (v___x_1022_ == 0)
{
lean_object* v___x_1023_; uint8_t v___x_1024_; 
v___x_1023_ = lean_unsigned_to_nat(1u);
v___x_1024_ = lean_nat_dec_eq(v_x_1020_, v___x_1023_);
if (v___x_1024_ == 0)
{
lean_object* v___x_1025_; uint8_t v___x_1026_; 
v___x_1025_ = lean_unsigned_to_nat(2u);
v___x_1026_ = lean_nat_dec_eq(v_x_1020_, v___x_1025_);
if (v___x_1026_ == 0)
{
lean_object* v___x_1027_; uint8_t v___x_1028_; 
v___x_1027_ = lean_unsigned_to_nat(3u);
v___x_1028_ = lean_nat_dec_eq(v_x_1020_, v___x_1027_);
if (v___x_1028_ == 0)
{
lean_object* v___x_1029_; uint8_t v___x_1030_; 
v___x_1029_ = lean_unsigned_to_nat(4u);
v___x_1030_ = lean_nat_dec_eq(v_x_1020_, v___x_1029_);
if (v___x_1030_ == 0)
{
uint8_t v___x_1031_; 
v___x_1031_ = 5;
return v___x_1031_;
}
else
{
uint8_t v___x_1032_; 
v___x_1032_ = 4;
return v___x_1032_;
}
}
else
{
uint8_t v___x_1033_; 
v___x_1033_ = 3;
return v___x_1033_;
}
}
else
{
uint8_t v___x_1034_; 
v___x_1034_ = 2;
return v___x_1034_;
}
}
else
{
uint8_t v___x_1035_; 
v___x_1035_ = 1;
return v___x_1035_;
}
}
else
{
uint8_t v___x_1036_; 
v___x_1036_ = 0;
return v___x_1036_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_extendedDayPeriodOfIndex___boxed(lean_object* v_x_1037_){
_start:
{
uint8_t v_res_1038_; lean_object* v_r_1039_; 
v_res_1038_ = l___private_Std_Time_Format_Basic_0__Std_Time_extendedDayPeriodOfIndex(v_x_1037_);
lean_dec(v_x_1037_);
v_r_1039_ = lean_box(v_res_1038_);
return v_r_1039_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_dropSeconds___closed__0(void){
_start:
{
lean_object* v___x_1040_; lean_object* v___x_1041_; 
v___x_1040_ = lean_unsigned_to_nat(60u);
v___x_1041_ = lean_nat_to_int(v___x_1040_);
return v___x_1041_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_dropSeconds(lean_object* v_offset_1042_){
_start:
{
lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; 
v___x_1043_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_dropSeconds___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_dropSeconds___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_dropSeconds___closed__0);
v___x_1044_ = lean_int_div(v_offset_1042_, v___x_1043_);
v___x_1045_ = lean_int_mul(v___x_1044_, v___x_1043_);
lean_dec(v___x_1044_);
return v___x_1045_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_dropSeconds___boxed(lean_object* v_offset_1046_){
_start:
{
lean_object* v_res_1047_; 
v_res_1047_ = l___private_Std_Time_Format_Basic_0__Std_Time_dropSeconds(v_offset_1046_);
lean_dec(v_offset_1046_);
return v_res_1047_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Std_Time_Format_Basic_0__Std_Time_dropSeconds_spec__0(lean_object* v_a_1048_){
_start:
{
lean_object* v___x_1049_; lean_object* v___x_1050_; 
v___x_1049_ = lean_nat_to_int(v_a_1048_);
v___x_1050_ = l_Rat_ofInt(v___x_1049_);
return v___x_1050_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_formatOffsetX(lean_object* v_offset_1051_, uint8_t v_x_1052_){
_start:
{
switch(v_x_1052_)
{
case 0:
{
lean_object* v___x_1053_; uint8_t v___x_1054_; lean_object* v_hourMinute_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; uint8_t v___x_1061_; 
v___x_1053_ = l___private_Std_Time_Format_Basic_0__Std_Time_dropSeconds(v_offset_1051_);
v___x_1054_ = 0;
v_hourMinute_1055_ = l_Std_Time_TimeZone_Offset_toIsoString(v___x_1053_, v___x_1054_);
v___x_1056_ = lean_nat_abs(v_offset_1051_);
lean_dec(v_offset_1051_);
v___x_1057_ = lean_unsigned_to_nat(60u);
v___x_1058_ = lean_nat_div(v___x_1056_, v___x_1057_);
lean_dec(v___x_1056_);
v___x_1059_ = lean_nat_mod(v___x_1058_, v___x_1057_);
lean_dec(v___x_1058_);
v___x_1060_ = lean_unsigned_to_nat(0u);
v___x_1061_ = lean_nat_dec_eq(v___x_1059_, v___x_1060_);
lean_dec(v___x_1059_);
if (v___x_1061_ == 0)
{
return v_hourMinute_1055_;
}
else
{
lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; 
v___x_1062_ = lean_unsigned_to_nat(2u);
v___x_1063_ = lean_string_utf8_byte_size(v_hourMinute_1055_);
lean_inc_ref(v_hourMinute_1055_);
v___x_1064_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1064_, 0, v_hourMinute_1055_);
lean_ctor_set(v___x_1064_, 1, v___x_1060_);
lean_ctor_set(v___x_1064_, 2, v___x_1063_);
v___x_1065_ = l_String_Slice_Pos_prevn(v___x_1064_, v___x_1063_, v___x_1062_);
lean_dec_ref_known(v___x_1064_, 3);
v___x_1066_ = lean_string_utf8_extract_fast(v_hourMinute_1055_, v___x_1060_, v___x_1065_);
lean_dec(v___x_1065_);
lean_dec_ref(v_hourMinute_1055_);
return v___x_1066_;
}
}
case 1:
{
lean_object* v___x_1067_; uint8_t v___x_1068_; lean_object* v___x_1069_; 
v___x_1067_ = l___private_Std_Time_Format_Basic_0__Std_Time_dropSeconds(v_offset_1051_);
lean_dec(v_offset_1051_);
v___x_1068_ = 0;
v___x_1069_ = l_Std_Time_TimeZone_Offset_toIsoString(v___x_1067_, v___x_1068_);
return v___x_1069_;
}
case 2:
{
lean_object* v___x_1070_; uint8_t v___x_1071_; lean_object* v___x_1072_; 
v___x_1070_ = l___private_Std_Time_Format_Basic_0__Std_Time_dropSeconds(v_offset_1051_);
lean_dec(v_offset_1051_);
v___x_1071_ = 1;
v___x_1072_ = l_Std_Time_TimeZone_Offset_toIsoString(v___x_1070_, v___x_1071_);
return v___x_1072_;
}
case 3:
{
uint8_t v___x_1073_; lean_object* v___x_1074_; 
v___x_1073_ = 0;
v___x_1074_ = l_Std_Time_TimeZone_Offset_toIsoString(v_offset_1051_, v___x_1073_);
return v___x_1074_;
}
default: 
{
uint8_t v___x_1075_; lean_object* v___x_1076_; 
v___x_1075_ = 1;
v___x_1076_ = l_Std_Time_TimeZone_Offset_toIsoString(v_offset_1051_, v___x_1075_);
return v___x_1076_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_formatOffsetX___boxed(lean_object* v_offset_1077_, lean_object* v_x_1078_){
_start:
{
uint8_t v_x_147__boxed_1079_; lean_object* v_res_1080_; 
v_x_147__boxed_1079_ = lean_unbox(v_x_1078_);
v_res_1080_ = l___private_Std_Time_Format_Basic_0__Std_Time_formatOffsetX(v_offset_1077_, v_x_147__boxed_1079_);
return v_res_1080_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_formatGmtOffset(lean_object* v_offset_1082_){
_start:
{
lean_object* v___x_1083_; uint8_t v___x_1084_; 
v___x_1083_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___x_1084_ = lean_int_dec_eq(v_offset_1082_, v___x_1083_);
if (v___x_1084_ == 0)
{
lean_object* v___x_1085_; uint8_t v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; 
v___x_1085_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_formatGmtOffset___closed__0));
v___x_1086_ = 1;
v___x_1087_ = l_Std_Time_TimeZone_Offset_toIsoString(v_offset_1082_, v___x_1086_);
v___x_1088_ = lean_string_append(v___x_1085_, v___x_1087_);
lean_dec_ref(v___x_1087_);
return v___x_1088_;
}
else
{
lean_object* v___x_1089_; 
lean_dec(v_offset_1082_);
v___x_1089_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_formatGmtOffset___closed__0));
return v___x_1089_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_zoneLabel(lean_object* v_label_1090_, lean_object* v_offset_1091_){
_start:
{
lean_object* v___x_1104_; lean_object* v___x_1105_; uint8_t v___x_1106_; 
v___x_1104_ = lean_string_utf8_byte_size(v_label_1090_);
v___x_1105_ = lean_unsigned_to_nat(1u);
v___x_1106_ = lean_nat_dec_le(v___x_1105_, v___x_1104_);
if (v___x_1106_ == 0)
{
goto v___jp_1097_;
}
else
{
lean_object* v___x_1107_; lean_object* v___x_1108_; uint8_t v___x_1109_; 
v___x_1107_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_padFourDigitYear___closed__1));
v___x_1108_ = lean_unsigned_to_nat(0u);
v___x_1109_ = lean_string_memcmp(v_label_1090_, v___x_1107_, v___x_1108_, v___x_1108_, v___x_1105_);
if (v___x_1109_ == 0)
{
goto v___jp_1097_;
}
else
{
goto v___jp_1092_;
}
}
v___jp_1092_:
{
uint8_t v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; 
v___x_1093_ = 1;
v___x_1094_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_formatGmtOffset___closed__0));
v___x_1095_ = l_Std_Time_TimeZone_Offset_toIsoString(v_offset_1091_, v___x_1093_);
v___x_1096_ = lean_string_append(v___x_1094_, v___x_1095_);
lean_dec_ref(v___x_1095_);
return v___x_1096_;
}
v___jp_1097_:
{
lean_object* v___x_1098_; lean_object* v___x_1099_; uint8_t v___x_1100_; 
v___x_1098_ = lean_string_utf8_byte_size(v_label_1090_);
v___x_1099_ = lean_unsigned_to_nat(1u);
v___x_1100_ = lean_nat_dec_le(v___x_1099_, v___x_1098_);
if (v___x_1100_ == 0)
{
lean_dec(v_offset_1091_);
lean_inc_ref(v_label_1090_);
return v_label_1090_;
}
else
{
lean_object* v___x_1101_; lean_object* v___x_1102_; uint8_t v___x_1103_; 
v___x_1101_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__1));
v___x_1102_ = lean_unsigned_to_nat(0u);
v___x_1103_ = lean_string_memcmp(v_label_1090_, v___x_1101_, v___x_1102_, v___x_1102_, v___x_1099_);
if (v___x_1103_ == 0)
{
lean_dec(v_offset_1091_);
lean_inc_ref(v_label_1090_);
return v_label_1090_;
}
else
{
goto v___jp_1092_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_zoneLabel___boxed(lean_object* v_label_1110_, lean_object* v_offset_1111_){
_start:
{
lean_object* v_res_1112_; 
v_res_1112_ = l___private_Std_Time_Format_Basic_0__Std_Time_zoneLabel(v_label_1110_, v_offset_1111_);
lean_dec_ref(v_label_1110_);
return v_res_1112_;
}
}
LEAN_EXPORT uint8_t l_Std_Time_classifyDayPeriod___lam__0(lean_object* v_minute_1113_, lean_object* v_second_1114_, lean_object* v_00___1115_){
_start:
{
lean_object* v___x_1116_; uint8_t v___x_1117_; 
v___x_1116_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___x_1117_ = lean_int_dec_eq(v_minute_1113_, v___x_1116_);
if (v___x_1117_ == 0)
{
return v___x_1117_;
}
else
{
uint8_t v___x_1118_; 
v___x_1118_ = lean_int_dec_eq(v_second_1114_, v___x_1116_);
return v___x_1118_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_classifyDayPeriod___lam__0___boxed(lean_object* v_minute_1119_, lean_object* v_second_1120_, lean_object* v_00___1121_){
_start:
{
uint8_t v_res_1122_; lean_object* v_r_1123_; 
v_res_1122_ = l_Std_Time_classifyDayPeriod___lam__0(v_minute_1119_, v_second_1120_, v_00___1121_);
lean_dec(v_second_1120_);
lean_dec(v_minute_1119_);
v_r_1123_ = lean_box(v_res_1122_);
return v_r_1123_;
}
}
static lean_object* _init_l_Std_Time_classifyDayPeriod___closed__0(void){
_start:
{
lean_object* v___x_1124_; lean_object* v___x_1125_; 
v___x_1124_ = lean_unsigned_to_nat(12u);
v___x_1125_ = lean_nat_to_int(v___x_1124_);
return v___x_1125_;
}
}
LEAN_EXPORT uint8_t l_Std_Time_classifyDayPeriod(lean_object* v_hour_1126_, lean_object* v_minute_1127_, lean_object* v_second_1128_){
_start:
{
lean_object* v___y_1130_; lean_object* v___x_1140_; uint8_t v___x_1141_; 
v___x_1140_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___x_1141_ = lean_int_dec_eq(v_hour_1126_, v___x_1140_);
if (v___x_1141_ == 0)
{
goto v___jp_1134_;
}
else
{
lean_object* v___x_1142_; uint8_t v___x_1143_; 
v___x_1142_ = lean_box(0);
v___x_1143_ = l_Std_Time_classifyDayPeriod___lam__0(v_minute_1127_, v_second_1128_, v___x_1142_);
if (v___x_1143_ == 0)
{
goto v___jp_1134_;
}
else
{
uint8_t v___x_1144_; 
v___x_1144_ = 3;
return v___x_1144_;
}
}
v___jp_1129_:
{
uint8_t v___x_1131_; 
v___x_1131_ = lean_int_dec_lt(v_hour_1126_, v___y_1130_);
if (v___x_1131_ == 0)
{
uint8_t v___x_1132_; 
v___x_1132_ = 1;
return v___x_1132_;
}
else
{
uint8_t v___x_1133_; 
v___x_1133_ = 0;
return v___x_1133_;
}
}
v___jp_1134_:
{
lean_object* v___x_1135_; uint8_t v___x_1136_; 
v___x_1135_ = lean_obj_once(&l_Std_Time_classifyDayPeriod___closed__0, &l_Std_Time_classifyDayPeriod___closed__0_once, _init_l_Std_Time_classifyDayPeriod___closed__0);
v___x_1136_ = lean_int_dec_eq(v_hour_1126_, v___x_1135_);
if (v___x_1136_ == 0)
{
v___y_1130_ = v___x_1135_;
goto v___jp_1129_;
}
else
{
lean_object* v___x_1137_; uint8_t v___x_1138_; 
v___x_1137_ = lean_box(0);
v___x_1138_ = l_Std_Time_classifyDayPeriod___lam__0(v_minute_1127_, v_second_1128_, v___x_1137_);
if (v___x_1138_ == 0)
{
v___y_1130_ = v___x_1135_;
goto v___jp_1129_;
}
else
{
uint8_t v___x_1139_; 
v___x_1139_ = 2;
return v___x_1139_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_classifyDayPeriod___boxed(lean_object* v_hour_1145_, lean_object* v_minute_1146_, lean_object* v_second_1147_){
_start:
{
uint8_t v_res_1148_; lean_object* v_r_1149_; 
v_res_1148_ = l_Std_Time_classifyDayPeriod(v_hour_1145_, v_minute_1146_, v_second_1147_);
lean_dec(v_second_1147_);
lean_dec(v_minute_1146_);
lean_dec(v_hour_1145_);
v_r_1149_ = lean_box(v_res_1148_);
return v_r_1149_;
}
}
static lean_object* _init_l_Std_Time_classifyExtendedDayPeriod___closed__0(void){
_start:
{
lean_object* v___x_1150_; lean_object* v___x_1151_; 
v___x_1150_ = lean_unsigned_to_nat(6u);
v___x_1151_ = lean_nat_to_int(v___x_1150_);
return v___x_1151_;
}
}
static lean_object* _init_l_Std_Time_classifyExtendedDayPeriod___closed__1(void){
_start:
{
lean_object* v___x_1152_; lean_object* v___x_1153_; 
v___x_1152_ = lean_unsigned_to_nat(18u);
v___x_1153_ = lean_nat_to_int(v___x_1152_);
return v___x_1153_;
}
}
static lean_object* _init_l_Std_Time_classifyExtendedDayPeriod___closed__2(void){
_start:
{
lean_object* v___x_1154_; lean_object* v___x_1155_; 
v___x_1154_ = lean_unsigned_to_nat(21u);
v___x_1155_ = lean_nat_to_int(v___x_1154_);
return v___x_1155_;
}
}
LEAN_EXPORT uint8_t l_Std_Time_classifyExtendedDayPeriod(lean_object* v_hour_1156_, lean_object* v_minute_1157_, lean_object* v_second_1158_){
_start:
{
lean_object* v___y_1160_; lean_object* v___x_1179_; uint8_t v___x_1180_; 
v___x_1179_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___x_1180_ = lean_int_dec_eq(v_hour_1156_, v___x_1179_);
if (v___x_1180_ == 0)
{
goto v___jp_1173_;
}
else
{
lean_object* v___x_1181_; uint8_t v___x_1182_; 
v___x_1181_ = lean_box(0);
v___x_1182_ = l_Std_Time_classifyDayPeriod___lam__0(v_minute_1157_, v_second_1158_, v___x_1181_);
if (v___x_1182_ == 0)
{
goto v___jp_1173_;
}
else
{
uint8_t v___x_1183_; 
v___x_1183_ = 0;
return v___x_1183_;
}
}
v___jp_1159_:
{
lean_object* v___x_1161_; uint8_t v___x_1162_; 
v___x_1161_ = lean_obj_once(&l_Std_Time_classifyExtendedDayPeriod___closed__0, &l_Std_Time_classifyExtendedDayPeriod___closed__0_once, _init_l_Std_Time_classifyExtendedDayPeriod___closed__0);
v___x_1162_ = lean_int_dec_lt(v_hour_1156_, v___x_1161_);
if (v___x_1162_ == 0)
{
uint8_t v___x_1163_; 
v___x_1163_ = lean_int_dec_lt(v_hour_1156_, v___y_1160_);
if (v___x_1163_ == 0)
{
lean_object* v___x_1164_; uint8_t v___x_1165_; 
v___x_1164_ = lean_obj_once(&l_Std_Time_classifyExtendedDayPeriod___closed__1, &l_Std_Time_classifyExtendedDayPeriod___closed__1_once, _init_l_Std_Time_classifyExtendedDayPeriod___closed__1);
v___x_1165_ = lean_int_dec_lt(v_hour_1156_, v___x_1164_);
if (v___x_1165_ == 0)
{
lean_object* v___x_1166_; uint8_t v___x_1167_; 
v___x_1166_ = lean_obj_once(&l_Std_Time_classifyExtendedDayPeriod___closed__2, &l_Std_Time_classifyExtendedDayPeriod___closed__2_once, _init_l_Std_Time_classifyExtendedDayPeriod___closed__2);
v___x_1167_ = lean_int_dec_lt(v_hour_1156_, v___x_1166_);
if (v___x_1167_ == 0)
{
uint8_t v___x_1168_; 
v___x_1168_ = 1;
return v___x_1168_;
}
else
{
uint8_t v___x_1169_; 
v___x_1169_ = 5;
return v___x_1169_;
}
}
else
{
uint8_t v___x_1170_; 
v___x_1170_ = 4;
return v___x_1170_;
}
}
else
{
uint8_t v___x_1171_; 
v___x_1171_ = 2;
return v___x_1171_;
}
}
else
{
uint8_t v___x_1172_; 
v___x_1172_ = 1;
return v___x_1172_;
}
}
v___jp_1173_:
{
lean_object* v___x_1174_; uint8_t v___x_1175_; 
v___x_1174_ = lean_obj_once(&l_Std_Time_classifyDayPeriod___closed__0, &l_Std_Time_classifyDayPeriod___closed__0_once, _init_l_Std_Time_classifyDayPeriod___closed__0);
v___x_1175_ = lean_int_dec_eq(v_hour_1156_, v___x_1174_);
if (v___x_1175_ == 0)
{
v___y_1160_ = v___x_1174_;
goto v___jp_1159_;
}
else
{
lean_object* v___x_1176_; uint8_t v___x_1177_; 
v___x_1176_ = lean_box(0);
v___x_1177_ = l_Std_Time_classifyDayPeriod___lam__0(v_minute_1157_, v_second_1158_, v___x_1176_);
if (v___x_1177_ == 0)
{
v___y_1160_ = v___x_1174_;
goto v___jp_1159_;
}
else
{
uint8_t v___x_1178_; 
v___x_1178_ = 3;
return v___x_1178_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_classifyExtendedDayPeriod___boxed(lean_object* v_hour_1184_, lean_object* v_minute_1185_, lean_object* v_second_1186_){
_start:
{
uint8_t v_res_1187_; lean_object* v_r_1188_; 
v_res_1187_ = l_Std_Time_classifyExtendedDayPeriod(v_hour_1184_, v_minute_1185_, v_second_1186_);
lean_dec(v_second_1186_);
lean_dec(v_minute_1185_);
lean_dec(v_hour_1184_);
v_r_1188_ = lean_box(v_res_1187_);
return v_r_1188_;
}
}
LEAN_EXPORT lean_object* l_Int_cast___at___00__private_Std_Time_Format_Basic_0__Std_Time_formatWith_spec__0(lean_object* v_a_1189_){
_start:
{
lean_object* v___x_1190_; 
v___x_1190_ = l_Rat_ofInt(v_a_1189_);
return v___x_1190_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0(void){
_start:
{
lean_object* v___x_1191_; lean_object* v___x_1192_; 
v___x_1191_ = lean_unsigned_to_nat(100u);
v___x_1192_ = lean_nat_to_int(v___x_1191_);
return v___x_1192_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__1(void){
_start:
{
lean_object* v___x_1193_; lean_object* v___x_1194_; 
v___x_1193_ = lean_unsigned_to_nat(7u);
v___x_1194_ = lean_nat_to_int(v___x_1193_);
return v___x_1194_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__3(void){
_start:
{
lean_object* v___x_1196_; lean_object* v___x_1197_; 
v___x_1196_ = lean_unsigned_to_nat(1000000000u);
v___x_1197_ = lean_nat_to_int(v___x_1196_);
return v___x_1197_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_formatWith(lean_object* v_dateformat_1200_, lean_object* v_modifier_1201_, lean_object* v_data_1202_){
_start:
{
switch(lean_obj_tag(v_modifier_1201_))
{
case 0:
{
uint8_t v_presentation_1203_; lean_object* v_symbols_1204_; lean_object* v___x_1205_; uint8_t v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; 
v_presentation_1203_ = lean_ctor_get_uint8(v_modifier_1201_, 0);
lean_dec_ref_known(v_modifier_1201_, 0);
v_symbols_1204_ = lean_ctor_get(v_dateformat_1200_, 1);
lean_inc_ref(v_symbols_1204_);
lean_dec_ref(v_dateformat_1200_);
v___x_1205_ = l___private_Std_Time_Format_Basic_0__Std_Time_eraNames(v_symbols_1204_, v_presentation_1203_);
lean_dec_ref(v_symbols_1204_);
v___x_1206_ = lean_unbox(v_data_1202_);
lean_dec(v_data_1202_);
v___x_1207_ = l___private_Std_Time_Format_Basic_0__Std_Time_eraIndex(v___x_1206_);
v___x_1208_ = lean_array_fget(v___x_1205_, v___x_1207_);
lean_dec(v___x_1207_);
lean_dec_ref(v___x_1205_);
return v___x_1208_;
}
case 1:
{
lean_object* v_presentation_1209_; 
lean_dec_ref(v_dateformat_1200_);
v_presentation_1209_ = lean_ctor_get(v_modifier_1201_, 0);
lean_inc(v_presentation_1209_);
lean_dec_ref_known(v_modifier_1201_, 1);
switch(lean_obj_tag(v_presentation_1209_))
{
case 0:
{
lean_object* v___x_1210_; lean_object* v___x_1211_; 
v___x_1210_ = lean_unsigned_to_nat(0u);
v___x_1211_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v___x_1210_, v_data_1202_);
lean_dec(v_data_1202_);
return v___x_1211_;
}
case 1:
{
lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; 
v___x_1212_ = lean_unsigned_to_nat(2u);
v___x_1213_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0);
v___x_1214_ = lean_int_emod(v_data_1202_, v___x_1213_);
lean_dec(v_data_1202_);
v___x_1215_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v___x_1212_, v___x_1214_);
lean_dec(v___x_1214_);
return v___x_1215_;
}
case 2:
{
lean_object* v___x_1216_; 
v___x_1216_ = l___private_Std_Time_Format_Basic_0__Std_Time_padFourDigitYear(v_data_1202_);
lean_dec(v_data_1202_);
return v___x_1216_;
}
default: 
{
lean_object* v_num_1217_; lean_object* v___x_1218_; 
v_num_1217_ = lean_ctor_get(v_presentation_1209_, 0);
lean_inc(v_num_1217_);
lean_dec_ref_known(v_presentation_1209_, 1);
v___x_1218_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v_num_1217_, v_data_1202_);
lean_dec(v_data_1202_);
lean_dec(v_num_1217_);
return v___x_1218_;
}
}
}
case 2:
{
lean_object* v_presentation_1219_; lean_object* v___x_1220_; lean_object* v___y_1222_; lean_object* v___x_1231_; uint8_t v___x_1232_; 
lean_dec_ref(v_dateformat_1200_);
v_presentation_1219_ = lean_ctor_get(v_modifier_1201_, 0);
lean_inc(v_presentation_1219_);
lean_dec_ref_known(v_modifier_1201_, 1);
v___x_1220_ = lean_unsigned_to_nat(0u);
v___x_1231_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___x_1232_ = lean_int_dec_le(v_data_1202_, v___x_1231_);
if (v___x_1232_ == 0)
{
v___y_1222_ = v_data_1202_;
goto v___jp_1221_;
}
else
{
lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; 
v___x_1233_ = lean_int_neg(v_data_1202_);
lean_dec(v_data_1202_);
v___x_1234_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_1235_ = lean_int_add(v___x_1233_, v___x_1234_);
lean_dec(v___x_1233_);
v___y_1222_ = v___x_1235_;
goto v___jp_1221_;
}
v___jp_1221_:
{
switch(lean_obj_tag(v_presentation_1219_))
{
case 0:
{
lean_object* v___x_1223_; 
v___x_1223_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v___x_1220_, v___y_1222_);
lean_dec(v___y_1222_);
return v___x_1223_;
}
case 1:
{
lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; 
v___x_1224_ = lean_unsigned_to_nat(2u);
v___x_1225_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0);
v___x_1226_ = lean_int_emod(v___y_1222_, v___x_1225_);
lean_dec(v___y_1222_);
v___x_1227_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v___x_1224_, v___x_1226_);
lean_dec(v___x_1226_);
return v___x_1227_;
}
case 2:
{
lean_object* v___x_1228_; 
v___x_1228_ = l___private_Std_Time_Format_Basic_0__Std_Time_padFourDigitYear(v___y_1222_);
lean_dec(v___y_1222_);
return v___x_1228_;
}
default: 
{
lean_object* v_num_1229_; lean_object* v___x_1230_; 
v_num_1229_ = lean_ctor_get(v_presentation_1219_, 0);
lean_inc(v_num_1229_);
lean_dec_ref_known(v_presentation_1219_, 1);
v___x_1230_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v_num_1229_, v___y_1222_);
lean_dec(v___y_1222_);
lean_dec(v_num_1229_);
return v___x_1230_;
}
}
}
}
case 3:
{
lean_object* v_presentation_1236_; lean_object* v_snd_1237_; lean_object* v___x_1238_; 
lean_dec_ref(v_dateformat_1200_);
v_presentation_1236_ = lean_ctor_get(v_modifier_1201_, 0);
lean_inc(v_presentation_1236_);
lean_dec_ref_known(v_modifier_1201_, 1);
v_snd_1237_ = lean_ctor_get(v_data_1202_, 1);
lean_inc(v_snd_1237_);
lean_dec(v_data_1202_);
v___x_1238_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v_presentation_1236_, v_snd_1237_);
lean_dec(v_snd_1237_);
lean_dec(v_presentation_1236_);
return v___x_1238_;
}
case 4:
{
lean_object* v_presentation_1239_; 
v_presentation_1239_ = lean_ctor_get(v_modifier_1201_, 0);
lean_inc_ref(v_presentation_1239_);
lean_dec_ref_known(v_modifier_1201_, 1);
if (lean_obj_tag(v_presentation_1239_) == 0)
{
lean_object* v_val_1240_; lean_object* v___x_1241_; 
lean_dec_ref(v_dateformat_1200_);
v_val_1240_ = lean_ctor_get(v_presentation_1239_, 0);
lean_inc(v_val_1240_);
lean_dec_ref_known(v_presentation_1239_, 1);
v___x_1241_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v_val_1240_, v_data_1202_);
lean_dec(v_data_1202_);
lean_dec(v_val_1240_);
return v___x_1241_;
}
else
{
lean_object* v_val_1242_; lean_object* v_symbols_1243_; uint8_t v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; 
v_val_1242_ = lean_ctor_get(v_presentation_1239_, 0);
lean_inc(v_val_1242_);
lean_dec_ref_known(v_presentation_1239_, 1);
v_symbols_1243_ = lean_ctor_get(v_dateformat_1200_, 1);
lean_inc_ref(v_symbols_1243_);
lean_dec_ref(v_dateformat_1200_);
v___x_1244_ = lean_unbox(v_val_1242_);
lean_dec(v_val_1242_);
v___x_1245_ = l___private_Std_Time_Format_Basic_0__Std_Time_monthNames(v_symbols_1243_, v___x_1244_);
lean_dec_ref(v_symbols_1243_);
v___x_1246_ = l___private_Std_Time_Format_Basic_0__Std_Time_monthIndex(v_data_1202_);
lean_dec(v_data_1202_);
v___x_1247_ = lean_array_fget(v___x_1245_, v___x_1246_);
lean_dec(v___x_1246_);
lean_dec_ref(v___x_1245_);
return v___x_1247_;
}
}
case 5:
{
lean_object* v_presentation_1248_; 
v_presentation_1248_ = lean_ctor_get(v_modifier_1201_, 0);
lean_inc_ref(v_presentation_1248_);
lean_dec_ref_known(v_modifier_1201_, 1);
if (lean_obj_tag(v_presentation_1248_) == 0)
{
lean_object* v_val_1249_; lean_object* v___x_1250_; 
lean_dec_ref(v_dateformat_1200_);
v_val_1249_ = lean_ctor_get(v_presentation_1248_, 0);
lean_inc(v_val_1249_);
lean_dec_ref_known(v_presentation_1248_, 1);
v___x_1250_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v_val_1249_, v_data_1202_);
lean_dec(v_data_1202_);
lean_dec(v_val_1249_);
return v___x_1250_;
}
else
{
lean_object* v_val_1251_; lean_object* v_symbols_1252_; uint8_t v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; 
v_val_1251_ = lean_ctor_get(v_presentation_1248_, 0);
lean_inc(v_val_1251_);
lean_dec_ref_known(v_presentation_1248_, 1);
v_symbols_1252_ = lean_ctor_get(v_dateformat_1200_, 1);
lean_inc_ref(v_symbols_1252_);
lean_dec_ref(v_dateformat_1200_);
v___x_1253_ = lean_unbox(v_val_1251_);
lean_dec(v_val_1251_);
v___x_1254_ = l___private_Std_Time_Format_Basic_0__Std_Time_monthNames(v_symbols_1252_, v___x_1253_);
lean_dec_ref(v_symbols_1252_);
v___x_1255_ = l___private_Std_Time_Format_Basic_0__Std_Time_monthIndex(v_data_1202_);
lean_dec(v_data_1202_);
v___x_1256_ = lean_array_fget(v___x_1254_, v___x_1255_);
lean_dec(v___x_1255_);
lean_dec_ref(v___x_1254_);
return v___x_1256_;
}
}
case 6:
{
lean_object* v_presentation_1257_; lean_object* v___x_1258_; 
lean_dec_ref(v_dateformat_1200_);
v_presentation_1257_ = lean_ctor_get(v_modifier_1201_, 0);
lean_inc(v_presentation_1257_);
lean_dec_ref_known(v_modifier_1201_, 1);
v___x_1258_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v_presentation_1257_, v_data_1202_);
lean_dec(v_data_1202_);
lean_dec(v_presentation_1257_);
return v___x_1258_;
}
case 7:
{
lean_object* v_presentation_1259_; 
v_presentation_1259_ = lean_ctor_get(v_modifier_1201_, 0);
lean_inc_ref(v_presentation_1259_);
lean_dec_ref_known(v_modifier_1201_, 1);
if (lean_obj_tag(v_presentation_1259_) == 0)
{
lean_object* v_val_1260_; lean_object* v___x_1261_; 
lean_dec_ref(v_dateformat_1200_);
v_val_1260_ = lean_ctor_get(v_presentation_1259_, 0);
lean_inc(v_val_1260_);
lean_dec_ref_known(v_presentation_1259_, 1);
v___x_1261_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v_val_1260_, v_data_1202_);
lean_dec(v_data_1202_);
lean_dec(v_val_1260_);
return v___x_1261_;
}
else
{
lean_object* v_val_1262_; lean_object* v_symbols_1263_; uint8_t v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; 
v_val_1262_ = lean_ctor_get(v_presentation_1259_, 0);
lean_inc(v_val_1262_);
lean_dec_ref_known(v_presentation_1259_, 1);
v_symbols_1263_ = lean_ctor_get(v_dateformat_1200_, 1);
lean_inc_ref(v_symbols_1263_);
lean_dec_ref(v_dateformat_1200_);
v___x_1264_ = lean_unbox(v_val_1262_);
lean_dec(v_val_1262_);
v___x_1265_ = l___private_Std_Time_Format_Basic_0__Std_Time_quarterNames(v_symbols_1263_, v___x_1264_);
lean_dec_ref(v_symbols_1263_);
v___x_1266_ = l___private_Std_Time_Format_Basic_0__Std_Time_quarterIndex(v_data_1202_);
lean_dec(v_data_1202_);
v___x_1267_ = lean_array_fget(v___x_1265_, v___x_1266_);
lean_dec(v___x_1266_);
lean_dec_ref(v___x_1265_);
return v___x_1267_;
}
}
case 8:
{
lean_object* v_presentation_1268_; 
v_presentation_1268_ = lean_ctor_get(v_modifier_1201_, 0);
lean_inc_ref(v_presentation_1268_);
lean_dec_ref_known(v_modifier_1201_, 1);
if (lean_obj_tag(v_presentation_1268_) == 0)
{
lean_object* v_val_1269_; lean_object* v___x_1270_; 
lean_dec_ref(v_dateformat_1200_);
v_val_1269_ = lean_ctor_get(v_presentation_1268_, 0);
lean_inc(v_val_1269_);
lean_dec_ref_known(v_presentation_1268_, 1);
v___x_1270_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v_val_1269_, v_data_1202_);
lean_dec(v_data_1202_);
lean_dec(v_val_1269_);
return v___x_1270_;
}
else
{
lean_object* v_val_1271_; lean_object* v_symbols_1272_; uint8_t v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; 
v_val_1271_ = lean_ctor_get(v_presentation_1268_, 0);
lean_inc(v_val_1271_);
lean_dec_ref_known(v_presentation_1268_, 1);
v_symbols_1272_ = lean_ctor_get(v_dateformat_1200_, 1);
lean_inc_ref(v_symbols_1272_);
lean_dec_ref(v_dateformat_1200_);
v___x_1273_ = lean_unbox(v_val_1271_);
lean_dec(v_val_1271_);
v___x_1274_ = l___private_Std_Time_Format_Basic_0__Std_Time_quarterNames(v_symbols_1272_, v___x_1273_);
lean_dec_ref(v_symbols_1272_);
v___x_1275_ = l___private_Std_Time_Format_Basic_0__Std_Time_quarterIndex(v_data_1202_);
lean_dec(v_data_1202_);
v___x_1276_ = lean_array_fget(v___x_1274_, v___x_1275_);
lean_dec(v___x_1275_);
lean_dec_ref(v___x_1274_);
return v___x_1276_;
}
}
case 9:
{
lean_object* v_presentation_1277_; 
lean_dec_ref(v_dateformat_1200_);
v_presentation_1277_ = lean_ctor_get(v_modifier_1201_, 0);
lean_inc(v_presentation_1277_);
lean_dec_ref_known(v_modifier_1201_, 1);
switch(lean_obj_tag(v_presentation_1277_))
{
case 0:
{
lean_object* v___x_1278_; lean_object* v___x_1279_; 
v___x_1278_ = lean_unsigned_to_nat(0u);
v___x_1279_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v___x_1278_, v_data_1202_);
lean_dec(v_data_1202_);
return v___x_1279_;
}
case 1:
{
lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; 
v___x_1280_ = lean_unsigned_to_nat(2u);
v___x_1281_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0);
v___x_1282_ = lean_int_emod(v_data_1202_, v___x_1281_);
lean_dec(v_data_1202_);
v___x_1283_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v___x_1280_, v___x_1282_);
lean_dec(v___x_1282_);
return v___x_1283_;
}
case 2:
{
lean_object* v___x_1284_; 
v___x_1284_ = l___private_Std_Time_Format_Basic_0__Std_Time_padFourDigitYear(v_data_1202_);
lean_dec(v_data_1202_);
return v___x_1284_;
}
default: 
{
lean_object* v_num_1285_; lean_object* v___x_1286_; 
v_num_1285_ = lean_ctor_get(v_presentation_1277_, 0);
lean_inc(v_num_1285_);
lean_dec_ref_known(v_presentation_1277_, 1);
v___x_1286_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v_num_1285_, v_data_1202_);
lean_dec(v_data_1202_);
lean_dec(v_num_1285_);
return v___x_1286_;
}
}
}
case 10:
{
lean_object* v_presentation_1287_; lean_object* v___x_1288_; 
lean_dec_ref(v_dateformat_1200_);
v_presentation_1287_ = lean_ctor_get(v_modifier_1201_, 0);
lean_inc(v_presentation_1287_);
lean_dec_ref_known(v_modifier_1201_, 1);
v___x_1288_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v_presentation_1287_, v_data_1202_);
lean_dec(v_data_1202_);
lean_dec(v_presentation_1287_);
return v___x_1288_;
}
case 11:
{
lean_object* v_presentation_1289_; lean_object* v___x_1290_; 
lean_dec_ref(v_dateformat_1200_);
v_presentation_1289_ = lean_ctor_get(v_modifier_1201_, 0);
lean_inc(v_presentation_1289_);
lean_dec_ref_known(v_modifier_1201_, 1);
v___x_1290_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v_presentation_1289_, v_data_1202_);
lean_dec(v_data_1202_);
lean_dec(v_presentation_1289_);
return v___x_1290_;
}
case 12:
{
uint8_t v_presentation_1291_; lean_object* v_symbols_1292_; lean_object* v___x_1293_; uint8_t v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; 
v_presentation_1291_ = lean_ctor_get_uint8(v_modifier_1201_, 0);
lean_dec_ref_known(v_modifier_1201_, 0);
v_symbols_1292_ = lean_ctor_get(v_dateformat_1200_, 1);
lean_inc_ref(v_symbols_1292_);
lean_dec_ref(v_dateformat_1200_);
v___x_1293_ = l___private_Std_Time_Format_Basic_0__Std_Time_weekdayNames(v_symbols_1292_, v_presentation_1291_);
lean_dec_ref(v_symbols_1292_);
v___x_1294_ = lean_unbox(v_data_1202_);
lean_dec(v_data_1202_);
v___x_1295_ = l___private_Std_Time_Format_Basic_0__Std_Time_weekdayIndex(v___x_1294_);
v___x_1296_ = lean_array_fget(v___x_1293_, v___x_1295_);
lean_dec(v___x_1295_);
lean_dec_ref(v___x_1293_);
return v___x_1296_;
}
case 13:
{
lean_object* v_presentation_1297_; 
v_presentation_1297_ = lean_ctor_get(v_modifier_1201_, 0);
lean_inc_ref(v_presentation_1297_);
lean_dec_ref_known(v_modifier_1201_, 1);
if (lean_obj_tag(v_presentation_1297_) == 0)
{
lean_object* v_val_1298_; uint8_t v_firstDayOfWeek_1299_; lean_object* v_firstOrd_1300_; uint8_t v___x_1301_; lean_object* v_dayOrd_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; 
v_val_1298_ = lean_ctor_get(v_presentation_1297_, 0);
lean_inc(v_val_1298_);
lean_dec_ref_known(v_presentation_1297_, 1);
v_firstDayOfWeek_1299_ = lean_ctor_get_uint8(v_dateformat_1200_, sizeof(void*)*2);
lean_dec_ref(v_dateformat_1200_);
v_firstOrd_1300_ = l_Std_Time_Weekday_toOrdinal(v_firstDayOfWeek_1299_);
v___x_1301_ = lean_unbox(v_data_1202_);
lean_dec(v_data_1202_);
v_dayOrd_1302_ = l_Std_Time_Weekday_toOrdinal(v___x_1301_);
v___x_1303_ = lean_int_sub(v_dayOrd_1302_, v_firstOrd_1300_);
lean_dec(v_firstOrd_1300_);
lean_dec(v_dayOrd_1302_);
v___x_1304_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__1, &l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__1_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__1);
v___x_1305_ = lean_int_add(v___x_1303_, v___x_1304_);
lean_dec(v___x_1303_);
v___x_1306_ = lean_int_emod(v___x_1305_, v___x_1304_);
lean_dec(v___x_1305_);
v___x_1307_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_1308_ = lean_int_add(v___x_1306_, v___x_1307_);
lean_dec(v___x_1306_);
v___x_1309_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v_val_1298_, v___x_1308_);
lean_dec(v___x_1308_);
lean_dec(v_val_1298_);
return v___x_1309_;
}
else
{
lean_object* v_val_1310_; lean_object* v_symbols_1311_; uint8_t v___x_1312_; lean_object* v___x_1313_; uint8_t v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; 
v_val_1310_ = lean_ctor_get(v_presentation_1297_, 0);
lean_inc(v_val_1310_);
lean_dec_ref_known(v_presentation_1297_, 1);
v_symbols_1311_ = lean_ctor_get(v_dateformat_1200_, 1);
lean_inc_ref(v_symbols_1311_);
lean_dec_ref(v_dateformat_1200_);
v___x_1312_ = lean_unbox(v_val_1310_);
lean_dec(v_val_1310_);
v___x_1313_ = l___private_Std_Time_Format_Basic_0__Std_Time_weekdayNames(v_symbols_1311_, v___x_1312_);
lean_dec_ref(v_symbols_1311_);
v___x_1314_ = lean_unbox(v_data_1202_);
lean_dec(v_data_1202_);
v___x_1315_ = l___private_Std_Time_Format_Basic_0__Std_Time_weekdayIndex(v___x_1314_);
v___x_1316_ = lean_array_fget(v___x_1313_, v___x_1315_);
lean_dec(v___x_1315_);
lean_dec_ref(v___x_1313_);
return v___x_1316_;
}
}
case 14:
{
lean_object* v_presentation_1317_; 
v_presentation_1317_ = lean_ctor_get(v_modifier_1201_, 0);
lean_inc_ref(v_presentation_1317_);
lean_dec_ref_known(v_modifier_1201_, 1);
if (lean_obj_tag(v_presentation_1317_) == 0)
{
lean_object* v_val_1318_; uint8_t v_firstDayOfWeek_1319_; lean_object* v_firstOrd_1320_; uint8_t v___x_1321_; lean_object* v_dayOrd_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; 
v_val_1318_ = lean_ctor_get(v_presentation_1317_, 0);
lean_inc(v_val_1318_);
lean_dec_ref_known(v_presentation_1317_, 1);
v_firstDayOfWeek_1319_ = lean_ctor_get_uint8(v_dateformat_1200_, sizeof(void*)*2);
lean_dec_ref(v_dateformat_1200_);
v_firstOrd_1320_ = l_Std_Time_Weekday_toOrdinal(v_firstDayOfWeek_1319_);
v___x_1321_ = lean_unbox(v_data_1202_);
lean_dec(v_data_1202_);
v_dayOrd_1322_ = l_Std_Time_Weekday_toOrdinal(v___x_1321_);
v___x_1323_ = lean_int_sub(v_dayOrd_1322_, v_firstOrd_1320_);
lean_dec(v_firstOrd_1320_);
lean_dec(v_dayOrd_1322_);
v___x_1324_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__1, &l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__1_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__1);
v___x_1325_ = lean_int_add(v___x_1323_, v___x_1324_);
lean_dec(v___x_1323_);
v___x_1326_ = lean_int_emod(v___x_1325_, v___x_1324_);
lean_dec(v___x_1325_);
v___x_1327_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_1328_ = lean_int_add(v___x_1326_, v___x_1327_);
lean_dec(v___x_1326_);
v___x_1329_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v_val_1318_, v___x_1328_);
lean_dec(v___x_1328_);
lean_dec(v_val_1318_);
return v___x_1329_;
}
else
{
lean_object* v_val_1330_; lean_object* v_symbols_1331_; uint8_t v___x_1332_; lean_object* v___x_1333_; uint8_t v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; 
v_val_1330_ = lean_ctor_get(v_presentation_1317_, 0);
lean_inc(v_val_1330_);
lean_dec_ref_known(v_presentation_1317_, 1);
v_symbols_1331_ = lean_ctor_get(v_dateformat_1200_, 1);
lean_inc_ref(v_symbols_1331_);
lean_dec_ref(v_dateformat_1200_);
v___x_1332_ = lean_unbox(v_val_1330_);
lean_dec(v_val_1330_);
v___x_1333_ = l___private_Std_Time_Format_Basic_0__Std_Time_weekdayNames(v_symbols_1331_, v___x_1332_);
lean_dec_ref(v_symbols_1331_);
v___x_1334_ = lean_unbox(v_data_1202_);
lean_dec(v_data_1202_);
v___x_1335_ = l___private_Std_Time_Format_Basic_0__Std_Time_weekdayIndex(v___x_1334_);
v___x_1336_ = lean_array_fget(v___x_1333_, v___x_1335_);
lean_dec(v___x_1335_);
lean_dec_ref(v___x_1333_);
return v___x_1336_;
}
}
case 15:
{
lean_object* v_presentation_1337_; lean_object* v___x_1338_; 
lean_dec_ref(v_dateformat_1200_);
v_presentation_1337_ = lean_ctor_get(v_modifier_1201_, 0);
lean_inc(v_presentation_1337_);
lean_dec_ref_known(v_modifier_1201_, 1);
v___x_1338_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v_presentation_1337_, v_data_1202_);
lean_dec(v_data_1202_);
lean_dec(v_presentation_1337_);
return v___x_1338_;
}
case 16:
{
uint8_t v_presentation_1339_; lean_object* v_symbols_1340_; lean_object* v___x_1341_; uint8_t v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; 
v_presentation_1339_ = lean_ctor_get_uint8(v_modifier_1201_, 0);
lean_dec_ref_known(v_modifier_1201_, 0);
v_symbols_1340_ = lean_ctor_get(v_dateformat_1200_, 1);
lean_inc_ref(v_symbols_1340_);
lean_dec_ref(v_dateformat_1200_);
v___x_1341_ = l___private_Std_Time_Format_Basic_0__Std_Time_markerNames(v_symbols_1340_, v_presentation_1339_);
v___x_1342_ = lean_unbox(v_data_1202_);
lean_dec(v_data_1202_);
v___x_1343_ = l___private_Std_Time_Format_Basic_0__Std_Time_markerIndex(v___x_1342_);
v___x_1344_ = lean_array_fget(v___x_1341_, v___x_1343_);
lean_dec(v___x_1343_);
lean_dec_ref(v___x_1341_);
return v___x_1344_;
}
case 17:
{
uint8_t v_presentation_1345_; lean_object* v_symbols_1346_; lean_object* v___x_1347_; uint8_t v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; 
v_presentation_1345_ = lean_ctor_get_uint8(v_modifier_1201_, 0);
lean_dec_ref_known(v_modifier_1201_, 0);
v_symbols_1346_ = lean_ctor_get(v_dateformat_1200_, 1);
lean_inc_ref(v_symbols_1346_);
lean_dec_ref(v_dateformat_1200_);
v___x_1347_ = l___private_Std_Time_Format_Basic_0__Std_Time_dayPeriodNames(v_symbols_1346_, v_presentation_1345_);
v___x_1348_ = lean_unbox(v_data_1202_);
lean_dec(v_data_1202_);
v___x_1349_ = l___private_Std_Time_Format_Basic_0__Std_Time_dayPeriodIndex(v___x_1348_);
v___x_1350_ = lean_array_fget(v___x_1347_, v___x_1349_);
lean_dec(v___x_1349_);
lean_dec_ref(v___x_1347_);
return v___x_1350_;
}
case 18:
{
uint8_t v_presentation_1351_; lean_object* v_symbols_1352_; lean_object* v___x_1353_; uint8_t v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; 
v_presentation_1351_ = lean_ctor_get_uint8(v_modifier_1201_, 0);
lean_dec_ref_known(v_modifier_1201_, 0);
v_symbols_1352_ = lean_ctor_get(v_dateformat_1200_, 1);
lean_inc_ref(v_symbols_1352_);
lean_dec_ref(v_dateformat_1200_);
v___x_1353_ = l___private_Std_Time_Format_Basic_0__Std_Time_extendedDayPeriodNames(v_symbols_1352_, v_presentation_1351_);
lean_dec_ref(v_symbols_1352_);
v___x_1354_ = lean_unbox(v_data_1202_);
lean_dec(v_data_1202_);
v___x_1355_ = l___private_Std_Time_Format_Basic_0__Std_Time_extendedDayPeriodIndex(v___x_1354_);
v___x_1356_ = lean_array_fget(v___x_1353_, v___x_1355_);
lean_dec(v___x_1355_);
lean_dec_ref(v___x_1353_);
return v___x_1356_;
}
case 19:
{
lean_object* v_presentation_1357_; lean_object* v___x_1358_; 
lean_dec_ref(v_dateformat_1200_);
v_presentation_1357_ = lean_ctor_get(v_modifier_1201_, 0);
lean_inc(v_presentation_1357_);
lean_dec_ref_known(v_modifier_1201_, 1);
v___x_1358_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v_presentation_1357_, v_data_1202_);
lean_dec(v_data_1202_);
lean_dec(v_presentation_1357_);
return v___x_1358_;
}
case 20:
{
lean_object* v_presentation_1359_; lean_object* v___x_1360_; 
lean_dec_ref(v_dateformat_1200_);
v_presentation_1359_ = lean_ctor_get(v_modifier_1201_, 0);
lean_inc(v_presentation_1359_);
lean_dec_ref_known(v_modifier_1201_, 1);
v___x_1360_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v_presentation_1359_, v_data_1202_);
lean_dec(v_data_1202_);
lean_dec(v_presentation_1359_);
return v___x_1360_;
}
case 21:
{
lean_object* v_presentation_1361_; lean_object* v___x_1362_; 
lean_dec_ref(v_dateformat_1200_);
v_presentation_1361_ = lean_ctor_get(v_modifier_1201_, 0);
lean_inc(v_presentation_1361_);
lean_dec_ref_known(v_modifier_1201_, 1);
v___x_1362_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v_presentation_1361_, v_data_1202_);
lean_dec(v_data_1202_);
lean_dec(v_presentation_1361_);
return v___x_1362_;
}
case 22:
{
lean_object* v_presentation_1363_; lean_object* v___x_1364_; 
lean_dec_ref(v_dateformat_1200_);
v_presentation_1363_ = lean_ctor_get(v_modifier_1201_, 0);
lean_inc(v_presentation_1363_);
lean_dec_ref_known(v_modifier_1201_, 1);
v___x_1364_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v_presentation_1363_, v_data_1202_);
lean_dec(v_data_1202_);
lean_dec(v_presentation_1363_);
return v___x_1364_;
}
case 23:
{
lean_object* v_presentation_1365_; lean_object* v___x_1366_; 
lean_dec_ref(v_dateformat_1200_);
v_presentation_1365_ = lean_ctor_get(v_modifier_1201_, 0);
lean_inc(v_presentation_1365_);
lean_dec_ref_known(v_modifier_1201_, 1);
v___x_1366_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v_presentation_1365_, v_data_1202_);
lean_dec(v_data_1202_);
lean_dec(v_presentation_1365_);
return v___x_1366_;
}
case 24:
{
lean_object* v_presentation_1367_; lean_object* v___x_1368_; 
lean_dec_ref(v_dateformat_1200_);
v_presentation_1367_ = lean_ctor_get(v_modifier_1201_, 0);
lean_inc(v_presentation_1367_);
lean_dec_ref_known(v_modifier_1201_, 1);
v___x_1368_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v_presentation_1367_, v_data_1202_);
lean_dec(v_data_1202_);
lean_dec(v_presentation_1367_);
return v___x_1368_;
}
case 25:
{
lean_object* v_presentation_1369_; 
lean_dec_ref(v_dateformat_1200_);
v_presentation_1369_ = lean_ctor_get(v_modifier_1201_, 0);
lean_inc(v_presentation_1369_);
lean_dec_ref_known(v_modifier_1201_, 1);
if (lean_obj_tag(v_presentation_1369_) == 0)
{
lean_object* v___x_1370_; lean_object* v___x_1371_; 
v___x_1370_ = lean_unsigned_to_nat(9u);
v___x_1371_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v___x_1370_, v_data_1202_);
lean_dec(v_data_1202_);
return v___x_1371_;
}
else
{
lean_object* v_digits_1372_; lean_object* v___x_1373_; uint32_t v___x_1374_; lean_object* v___x_1375_; lean_object* v_s_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; 
v_digits_1372_ = lean_ctor_get(v_presentation_1369_, 0);
lean_inc(v_digits_1372_);
lean_dec_ref_known(v_presentation_1369_, 1);
v___x_1373_ = lean_unsigned_to_nat(9u);
v___x_1374_ = 48;
v___x_1375_ = l_Int_repr(v_data_1202_);
lean_dec(v_data_1202_);
v_s_1376_ = l___private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii(v___x_1373_, v___x_1374_, v___x_1375_);
lean_dec_ref(v___x_1375_);
v___x_1377_ = lean_unsigned_to_nat(0u);
v___x_1378_ = lean_string_utf8_byte_size(v_s_1376_);
lean_inc_ref(v_s_1376_);
v___x_1379_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1379_, 0, v_s_1376_);
lean_ctor_set(v___x_1379_, 1, v___x_1377_);
lean_ctor_set(v___x_1379_, 2, v___x_1378_);
v___x_1380_ = l_String_Slice_Pos_nextn(v___x_1379_, v___x_1377_, v_digits_1372_);
lean_dec_ref_known(v___x_1379_, 3);
v___x_1381_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1381_, 0, v_s_1376_);
lean_ctor_set(v___x_1381_, 1, v___x_1377_);
lean_ctor_set(v___x_1381_, 2, v___x_1380_);
v___x_1382_ = l_String_Slice_toString(v___x_1381_);
lean_dec_ref_known(v___x_1381_, 3);
return v___x_1382_;
}
}
case 26:
{
lean_object* v_presentation_1383_; lean_object* v___x_1384_; 
lean_dec_ref(v_dateformat_1200_);
v_presentation_1383_ = lean_ctor_get(v_modifier_1201_, 0);
lean_inc(v_presentation_1383_);
lean_dec_ref_known(v_modifier_1201_, 1);
v___x_1384_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v_presentation_1383_, v_data_1202_);
lean_dec(v_data_1202_);
lean_dec(v_presentation_1383_);
return v___x_1384_;
}
case 27:
{
lean_object* v_presentation_1385_; lean_object* v___x_1386_; 
lean_dec_ref(v_dateformat_1200_);
v_presentation_1385_ = lean_ctor_get(v_modifier_1201_, 0);
lean_inc(v_presentation_1385_);
lean_dec_ref_known(v_modifier_1201_, 1);
v___x_1386_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v_presentation_1385_, v_data_1202_);
lean_dec(v_data_1202_);
lean_dec(v_presentation_1385_);
return v___x_1386_;
}
case 28:
{
lean_object* v_presentation_1387_; lean_object* v___x_1388_; 
lean_dec_ref(v_dateformat_1200_);
v_presentation_1387_ = lean_ctor_get(v_modifier_1201_, 0);
lean_inc(v_presentation_1387_);
lean_dec_ref_known(v_modifier_1201_, 1);
v___x_1388_ = l___private_Std_Time_Format_Basic_0__Std_Time_pad(v_presentation_1387_, v_data_1202_);
lean_dec(v_data_1202_);
lean_dec(v_presentation_1387_);
return v___x_1388_;
}
case 29:
{
uint8_t v_presentation_1389_; 
lean_dec_ref(v_dateformat_1200_);
v_presentation_1389_ = lean_ctor_get_uint8(v_modifier_1201_, 0);
lean_dec_ref_known(v_modifier_1201_, 0);
if (v_presentation_1389_ == 0)
{
lean_object* v___x_1390_; 
lean_dec(v_data_1202_);
v___x_1390_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__2));
return v___x_1390_;
}
else
{
return v_data_1202_;
}
}
case 32:
{
uint8_t v_presentation_1391_; 
lean_dec_ref(v_dateformat_1200_);
v_presentation_1391_ = lean_ctor_get_uint8(v_modifier_1201_, 0);
lean_dec_ref_known(v_modifier_1201_, 0);
if (v_presentation_1391_ == 0)
{
lean_object* v_fst_1393_; lean_object* v_snd_1394_; lean_object* v___x_1432_; uint8_t v___x_1433_; 
v___x_1432_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___x_1433_ = lean_int_dec_eq(v_data_1202_, v___x_1432_);
if (v___x_1433_ == 0)
{
uint8_t v___x_1434_; 
v___x_1434_ = lean_int_dec_le(v___x_1432_, v_data_1202_);
if (v___x_1434_ == 0)
{
lean_object* v___x_1435_; lean_object* v___x_1436_; 
v___x_1435_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__1));
v___x_1436_ = lean_int_neg(v_data_1202_);
lean_dec(v_data_1202_);
v_fst_1393_ = v___x_1435_;
v_snd_1394_ = v___x_1436_;
goto v___jp_1392_;
}
else
{
lean_object* v___x_1437_; 
v___x_1437_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_padFourDigitYear___closed__1));
v_fst_1393_ = v___x_1437_;
v_snd_1394_ = v_data_1202_;
goto v___jp_1392_;
}
}
else
{
lean_object* v___x_1438_; 
lean_dec(v_data_1202_);
v___x_1438_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_formatGmtOffset___closed__0));
return v___x_1438_;
}
v___jp_1392_:
{
lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v_t_1397_; lean_object* v_hour_1398_; lean_object* v_minute_1399_; lean_object* v_second_1400_; lean_object* v___x_1401_; uint32_t v___x_1402_; lean_object* v___x_1403_; uint8_t v___x_1404_; 
v___x_1395_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__3, &l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__3_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__3);
v___x_1396_ = lean_int_mul(v_snd_1394_, v___x_1395_);
lean_dec(v_snd_1394_);
v_t_1397_ = l_Std_Time_PlainTime_ofNanoseconds(v___x_1396_);
lean_dec(v___x_1396_);
v_hour_1398_ = lean_ctor_get(v_t_1397_, 0);
lean_inc(v_hour_1398_);
v_minute_1399_ = lean_ctor_get(v_t_1397_, 1);
lean_inc(v_minute_1399_);
v_second_1400_ = lean_ctor_get(v_t_1397_, 2);
lean_inc(v_second_1400_);
lean_dec_ref(v_t_1397_);
v___x_1401_ = lean_unsigned_to_nat(2u);
v___x_1402_ = 48;
v___x_1403_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___x_1404_ = lean_int_dec_eq(v_second_1400_, v___x_1403_);
if (v___x_1404_ == 0)
{
lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; 
v___x_1405_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_formatGmtOffset___closed__0));
v___x_1406_ = lean_string_append(v___x_1405_, v_fst_1393_);
v___x_1407_ = l_Int_repr(v_hour_1398_);
lean_dec(v_hour_1398_);
v___x_1408_ = lean_string_append(v___x_1406_, v___x_1407_);
lean_dec_ref(v___x_1407_);
v___x_1409_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__4));
v___x_1410_ = lean_string_append(v___x_1408_, v___x_1409_);
v___x_1411_ = l_Int_repr(v_minute_1399_);
lean_dec(v_minute_1399_);
v___x_1412_ = l___private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii(v___x_1401_, v___x_1402_, v___x_1411_);
lean_dec_ref(v___x_1411_);
v___x_1413_ = lean_string_append(v___x_1410_, v___x_1412_);
lean_dec_ref(v___x_1412_);
v___x_1414_ = lean_string_append(v___x_1413_, v___x_1409_);
v___x_1415_ = l_Int_repr(v_second_1400_);
lean_dec(v_second_1400_);
v___x_1416_ = l___private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii(v___x_1401_, v___x_1402_, v___x_1415_);
lean_dec_ref(v___x_1415_);
v___x_1417_ = lean_string_append(v___x_1414_, v___x_1416_);
lean_dec_ref(v___x_1416_);
return v___x_1417_;
}
else
{
uint8_t v___x_1418_; 
lean_dec(v_second_1400_);
v___x_1418_ = lean_int_dec_eq(v_minute_1399_, v___x_1403_);
if (v___x_1418_ == 0)
{
lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; 
v___x_1419_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_formatGmtOffset___closed__0));
v___x_1420_ = lean_string_append(v___x_1419_, v_fst_1393_);
v___x_1421_ = l_Int_repr(v_hour_1398_);
lean_dec(v_hour_1398_);
v___x_1422_ = lean_string_append(v___x_1420_, v___x_1421_);
lean_dec_ref(v___x_1421_);
v___x_1423_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__4));
v___x_1424_ = lean_string_append(v___x_1422_, v___x_1423_);
v___x_1425_ = l_Int_repr(v_minute_1399_);
lean_dec(v_minute_1399_);
v___x_1426_ = l___private_Std_Time_Format_Basic_0__Std_Time_leftPadAscii(v___x_1401_, v___x_1402_, v___x_1425_);
lean_dec_ref(v___x_1425_);
v___x_1427_ = lean_string_append(v___x_1424_, v___x_1426_);
lean_dec_ref(v___x_1426_);
return v___x_1427_;
}
else
{
lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; 
lean_dec(v_minute_1399_);
v___x_1428_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_formatGmtOffset___closed__0));
v___x_1429_ = lean_string_append(v___x_1428_, v_fst_1393_);
v___x_1430_ = l_Int_repr(v_hour_1398_);
lean_dec(v_hour_1398_);
v___x_1431_ = lean_string_append(v___x_1429_, v___x_1430_);
lean_dec_ref(v___x_1430_);
return v___x_1431_;
}
}
}
}
else
{
lean_object* v___x_1439_; 
v___x_1439_ = l___private_Std_Time_Format_Basic_0__Std_Time_formatGmtOffset(v_data_1202_);
return v___x_1439_;
}
}
case 33:
{
uint8_t v_presentation_1440_; lean_object* v___x_1441_; uint8_t v___x_1442_; 
lean_dec_ref(v_dateformat_1200_);
v_presentation_1440_ = lean_ctor_get_uint8(v_modifier_1201_, 0);
lean_dec_ref_known(v_modifier_1201_, 0);
v___x_1441_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___x_1442_ = lean_int_dec_eq(v_data_1202_, v___x_1441_);
if (v___x_1442_ == 0)
{
lean_object* v___x_1443_; 
v___x_1443_ = l___private_Std_Time_Format_Basic_0__Std_Time_formatOffsetX(v_data_1202_, v_presentation_1440_);
return v___x_1443_;
}
else
{
lean_object* v___x_1444_; 
lean_dec(v_data_1202_);
v___x_1444_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__5));
return v___x_1444_;
}
}
case 34:
{
uint8_t v_presentation_1445_; lean_object* v___x_1446_; 
lean_dec_ref(v_dateformat_1200_);
v_presentation_1445_ = lean_ctor_get_uint8(v_modifier_1201_, 0);
lean_dec_ref_known(v_modifier_1201_, 0);
v___x_1446_ = l___private_Std_Time_Format_Basic_0__Std_Time_formatOffsetX(v_data_1202_, v_presentation_1445_);
return v___x_1446_;
}
case 35:
{
uint8_t v_presentation_1447_; 
lean_dec_ref(v_dateformat_1200_);
v_presentation_1447_ = lean_ctor_get_uint8(v_modifier_1201_, 0);
lean_dec_ref_known(v_modifier_1201_, 0);
switch(v_presentation_1447_)
{
case 0:
{
uint8_t v___x_1448_; lean_object* v___x_1449_; 
v___x_1448_ = 0;
v___x_1449_ = l_Std_Time_TimeZone_Offset_toIsoString(v_data_1202_, v___x_1448_);
return v___x_1449_;
}
case 1:
{
lean_object* v___x_1450_; 
v___x_1450_ = l___private_Std_Time_Format_Basic_0__Std_Time_formatGmtOffset(v_data_1202_);
return v___x_1450_;
}
default: 
{
lean_object* v___x_1451_; uint8_t v___x_1452_; 
v___x_1451_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___x_1452_ = lean_int_dec_eq(v_data_1202_, v___x_1451_);
if (v___x_1452_ == 0)
{
uint8_t v___x_1453_; lean_object* v___x_1454_; 
v___x_1453_ = 1;
v___x_1454_ = l_Std_Time_TimeZone_Offset_toIsoString(v_data_1202_, v___x_1453_);
return v___x_1454_;
}
else
{
lean_object* v___x_1455_; 
lean_dec(v_data_1202_);
v___x_1455_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__5));
return v___x_1455_;
}
}
}
}
default: 
{
lean_dec_ref(v_modifier_1201_);
lean_dec_ref(v_dateformat_1200_);
return v_data_1202_;
}
}
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__0(void){
_start:
{
lean_object* v___x_1456_; lean_object* v___x_1457_; 
v___x_1456_ = lean_unsigned_to_nat(4u);
v___x_1457_ = lean_nat_to_int(v___x_1456_);
return v___x_1457_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__1(void){
_start:
{
lean_object* v___x_1458_; lean_object* v___x_1459_; 
v___x_1458_ = lean_unsigned_to_nat(400u);
v___x_1459_ = lean_nat_to_int(v___x_1458_);
return v___x_1459_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f(lean_object* v_dateformat_1462_, lean_object* v_date_x3f_1463_, lean_object* v_time_x3f_1464_, lean_object* v_zone_x3f_1465_, lean_object* v_modifier_1466_){
_start:
{
switch(lean_obj_tag(v_modifier_1466_))
{
case 0:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_time_x3f_1464_);
if (lean_obj_tag(v_date_x3f_1463_) == 0)
{
lean_object* v___x_1480_; 
v___x_1480_ = lean_box(0);
return v___x_1480_;
}
else
{
lean_object* v_val_1481_; lean_object* v___x_1483_; uint8_t v_isShared_1484_; uint8_t v_isSharedCheck_1491_; 
v_val_1481_ = lean_ctor_get(v_date_x3f_1463_, 0);
v_isSharedCheck_1491_ = !lean_is_exclusive(v_date_x3f_1463_);
if (v_isSharedCheck_1491_ == 0)
{
v___x_1483_ = v_date_x3f_1463_;
v_isShared_1484_ = v_isSharedCheck_1491_;
goto v_resetjp_1482_;
}
else
{
lean_inc(v_val_1481_);
lean_dec(v_date_x3f_1463_);
v___x_1483_ = lean_box(0);
v_isShared_1484_ = v_isSharedCheck_1491_;
goto v_resetjp_1482_;
}
v_resetjp_1482_:
{
lean_object* v_year_1485_; uint8_t v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1489_; 
v_year_1485_ = lean_ctor_get(v_val_1481_, 0);
lean_inc(v_year_1485_);
lean_dec(v_val_1481_);
v___x_1486_ = l_Std_Time_Year_Offset_era(v_year_1485_);
lean_dec(v_year_1485_);
v___x_1487_ = lean_box(v___x_1486_);
if (v_isShared_1484_ == 0)
{
lean_ctor_set(v___x_1483_, 0, v___x_1487_);
v___x_1489_ = v___x_1483_;
goto v_reusejp_1488_;
}
else
{
lean_object* v_reuseFailAlloc_1490_; 
v_reuseFailAlloc_1490_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1490_, 0, v___x_1487_);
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
case 1:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_time_x3f_1464_);
if (lean_obj_tag(v_date_x3f_1463_) == 0)
{
lean_object* v___x_1492_; 
v___x_1492_ = lean_box(0);
return v___x_1492_;
}
else
{
lean_object* v_val_1493_; lean_object* v___x_1495_; uint8_t v_isShared_1496_; uint8_t v_isSharedCheck_1501_; 
v_val_1493_ = lean_ctor_get(v_date_x3f_1463_, 0);
v_isSharedCheck_1501_ = !lean_is_exclusive(v_date_x3f_1463_);
if (v_isSharedCheck_1501_ == 0)
{
v___x_1495_ = v_date_x3f_1463_;
v_isShared_1496_ = v_isSharedCheck_1501_;
goto v_resetjp_1494_;
}
else
{
lean_inc(v_val_1493_);
lean_dec(v_date_x3f_1463_);
v___x_1495_ = lean_box(0);
v_isShared_1496_ = v_isSharedCheck_1501_;
goto v_resetjp_1494_;
}
v_resetjp_1494_:
{
lean_object* v_year_1497_; lean_object* v___x_1499_; 
v_year_1497_ = lean_ctor_get(v_val_1493_, 0);
lean_inc(v_year_1497_);
lean_dec(v_val_1493_);
if (v_isShared_1496_ == 0)
{
lean_ctor_set(v___x_1495_, 0, v_year_1497_);
v___x_1499_ = v___x_1495_;
goto v_reusejp_1498_;
}
else
{
lean_object* v_reuseFailAlloc_1500_; 
v_reuseFailAlloc_1500_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1500_, 0, v_year_1497_);
v___x_1499_ = v_reuseFailAlloc_1500_;
goto v_reusejp_1498_;
}
v_reusejp_1498_:
{
return v___x_1499_;
}
}
}
}
case 2:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_time_x3f_1464_);
if (lean_obj_tag(v_date_x3f_1463_) == 0)
{
lean_object* v___x_1502_; 
v___x_1502_ = lean_box(0);
return v___x_1502_;
}
else
{
lean_object* v_val_1503_; lean_object* v___x_1505_; uint8_t v_isShared_1506_; uint8_t v_isSharedCheck_1511_; 
v_val_1503_ = lean_ctor_get(v_date_x3f_1463_, 0);
v_isSharedCheck_1511_ = !lean_is_exclusive(v_date_x3f_1463_);
if (v_isSharedCheck_1511_ == 0)
{
v___x_1505_ = v_date_x3f_1463_;
v_isShared_1506_ = v_isSharedCheck_1511_;
goto v_resetjp_1504_;
}
else
{
lean_inc(v_val_1503_);
lean_dec(v_date_x3f_1463_);
v___x_1505_ = lean_box(0);
v_isShared_1506_ = v_isSharedCheck_1511_;
goto v_resetjp_1504_;
}
v_resetjp_1504_:
{
lean_object* v_year_1507_; lean_object* v___x_1509_; 
v_year_1507_ = lean_ctor_get(v_val_1503_, 0);
lean_inc(v_year_1507_);
lean_dec(v_val_1503_);
if (v_isShared_1506_ == 0)
{
lean_ctor_set(v___x_1505_, 0, v_year_1507_);
v___x_1509_ = v___x_1505_;
goto v_reusejp_1508_;
}
else
{
lean_object* v_reuseFailAlloc_1510_; 
v_reuseFailAlloc_1510_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1510_, 0, v_year_1507_);
v___x_1509_ = v_reuseFailAlloc_1510_;
goto v_reusejp_1508_;
}
v_reusejp_1508_:
{
return v___x_1509_;
}
}
}
}
case 3:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_time_x3f_1464_);
if (lean_obj_tag(v_date_x3f_1463_) == 0)
{
lean_object* v___x_1512_; 
v___x_1512_ = lean_box(0);
return v___x_1512_;
}
else
{
lean_object* v_val_1513_; lean_object* v___x_1515_; uint8_t v_isShared_1516_; uint8_t v_isSharedCheck_1536_; 
v_val_1513_ = lean_ctor_get(v_date_x3f_1463_, 0);
v_isSharedCheck_1536_ = !lean_is_exclusive(v_date_x3f_1463_);
if (v_isSharedCheck_1536_ == 0)
{
v___x_1515_ = v_date_x3f_1463_;
v_isShared_1516_ = v_isSharedCheck_1536_;
goto v_resetjp_1514_;
}
else
{
lean_inc(v_val_1513_);
lean_dec(v_date_x3f_1463_);
v___x_1515_ = lean_box(0);
v_isShared_1516_ = v_isSharedCheck_1536_;
goto v_resetjp_1514_;
}
v_resetjp_1514_:
{
uint8_t v___y_1518_; lean_object* v_year_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; uint8_t v___x_1529_; 
v_year_1525_ = lean_ctor_get(v_val_1513_, 0);
v___x_1526_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__0);
v___x_1527_ = lean_int_mod(v_year_1525_, v___x_1526_);
v___x_1528_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___x_1529_ = lean_int_dec_eq(v___x_1527_, v___x_1528_);
lean_dec(v___x_1527_);
if (v___x_1529_ == 0)
{
v___y_1518_ = v___x_1529_;
goto v___jp_1517_;
}
else
{
lean_object* v___x_1530_; lean_object* v___x_1531_; uint8_t v___x_1532_; 
v___x_1530_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0);
v___x_1531_ = lean_int_mod(v_year_1525_, v___x_1530_);
v___x_1532_ = lean_int_dec_eq(v___x_1531_, v___x_1528_);
lean_dec(v___x_1531_);
if (v___x_1532_ == 0)
{
v___y_1518_ = v___x_1529_;
goto v___jp_1517_;
}
else
{
lean_object* v___x_1533_; lean_object* v___x_1534_; uint8_t v___x_1535_; 
v___x_1533_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__1, &l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__1_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__1);
v___x_1534_ = lean_int_mod(v_year_1525_, v___x_1533_);
v___x_1535_ = lean_int_dec_eq(v___x_1534_, v___x_1528_);
lean_dec(v___x_1534_);
v___y_1518_ = v___x_1535_;
goto v___jp_1517_;
}
}
v___jp_1517_:
{
lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1523_; 
v___x_1519_ = l_Std_Time_PlainDate_dayOfYear(v_val_1513_);
lean_dec(v_val_1513_);
v___x_1520_ = lean_box(v___y_1518_);
v___x_1521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1521_, 0, v___x_1520_);
lean_ctor_set(v___x_1521_, 1, v___x_1519_);
if (v_isShared_1516_ == 0)
{
lean_ctor_set(v___x_1515_, 0, v___x_1521_);
v___x_1523_ = v___x_1515_;
goto v_reusejp_1522_;
}
else
{
lean_object* v_reuseFailAlloc_1524_; 
v_reuseFailAlloc_1524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1524_, 0, v___x_1521_);
v___x_1523_ = v_reuseFailAlloc_1524_;
goto v_reusejp_1522_;
}
v_reusejp_1522_:
{
return v___x_1523_;
}
}
}
}
}
case 4:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_time_x3f_1464_);
if (lean_obj_tag(v_date_x3f_1463_) == 0)
{
lean_object* v___x_1537_; 
v___x_1537_ = lean_box(0);
return v___x_1537_;
}
else
{
lean_object* v_val_1538_; lean_object* v___x_1540_; uint8_t v_isShared_1541_; uint8_t v_isSharedCheck_1546_; 
v_val_1538_ = lean_ctor_get(v_date_x3f_1463_, 0);
v_isSharedCheck_1546_ = !lean_is_exclusive(v_date_x3f_1463_);
if (v_isSharedCheck_1546_ == 0)
{
v___x_1540_ = v_date_x3f_1463_;
v_isShared_1541_ = v_isSharedCheck_1546_;
goto v_resetjp_1539_;
}
else
{
lean_inc(v_val_1538_);
lean_dec(v_date_x3f_1463_);
v___x_1540_ = lean_box(0);
v_isShared_1541_ = v_isSharedCheck_1546_;
goto v_resetjp_1539_;
}
v_resetjp_1539_:
{
lean_object* v_month_1542_; lean_object* v___x_1544_; 
v_month_1542_ = lean_ctor_get(v_val_1538_, 1);
lean_inc(v_month_1542_);
lean_dec(v_val_1538_);
if (v_isShared_1541_ == 0)
{
lean_ctor_set(v___x_1540_, 0, v_month_1542_);
v___x_1544_ = v___x_1540_;
goto v_reusejp_1543_;
}
else
{
lean_object* v_reuseFailAlloc_1545_; 
v_reuseFailAlloc_1545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1545_, 0, v_month_1542_);
v___x_1544_ = v_reuseFailAlloc_1545_;
goto v_reusejp_1543_;
}
v_reusejp_1543_:
{
return v___x_1544_;
}
}
}
}
case 5:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_time_x3f_1464_);
if (lean_obj_tag(v_date_x3f_1463_) == 0)
{
lean_object* v___x_1547_; 
v___x_1547_ = lean_box(0);
return v___x_1547_;
}
else
{
lean_object* v_val_1548_; lean_object* v___x_1550_; uint8_t v_isShared_1551_; uint8_t v_isSharedCheck_1556_; 
v_val_1548_ = lean_ctor_get(v_date_x3f_1463_, 0);
v_isSharedCheck_1556_ = !lean_is_exclusive(v_date_x3f_1463_);
if (v_isSharedCheck_1556_ == 0)
{
v___x_1550_ = v_date_x3f_1463_;
v_isShared_1551_ = v_isSharedCheck_1556_;
goto v_resetjp_1549_;
}
else
{
lean_inc(v_val_1548_);
lean_dec(v_date_x3f_1463_);
v___x_1550_ = lean_box(0);
v_isShared_1551_ = v_isSharedCheck_1556_;
goto v_resetjp_1549_;
}
v_resetjp_1549_:
{
lean_object* v_month_1552_; lean_object* v___x_1554_; 
v_month_1552_ = lean_ctor_get(v_val_1548_, 1);
lean_inc(v_month_1552_);
lean_dec(v_val_1548_);
if (v_isShared_1551_ == 0)
{
lean_ctor_set(v___x_1550_, 0, v_month_1552_);
v___x_1554_ = v___x_1550_;
goto v_reusejp_1553_;
}
else
{
lean_object* v_reuseFailAlloc_1555_; 
v_reuseFailAlloc_1555_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1555_, 0, v_month_1552_);
v___x_1554_ = v_reuseFailAlloc_1555_;
goto v_reusejp_1553_;
}
v_reusejp_1553_:
{
return v___x_1554_;
}
}
}
}
case 6:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_time_x3f_1464_);
if (lean_obj_tag(v_date_x3f_1463_) == 0)
{
lean_object* v___x_1557_; 
v___x_1557_ = lean_box(0);
return v___x_1557_;
}
else
{
lean_object* v_val_1558_; lean_object* v___x_1560_; uint8_t v_isShared_1561_; uint8_t v_isSharedCheck_1566_; 
v_val_1558_ = lean_ctor_get(v_date_x3f_1463_, 0);
v_isSharedCheck_1566_ = !lean_is_exclusive(v_date_x3f_1463_);
if (v_isSharedCheck_1566_ == 0)
{
v___x_1560_ = v_date_x3f_1463_;
v_isShared_1561_ = v_isSharedCheck_1566_;
goto v_resetjp_1559_;
}
else
{
lean_inc(v_val_1558_);
lean_dec(v_date_x3f_1463_);
v___x_1560_ = lean_box(0);
v_isShared_1561_ = v_isSharedCheck_1566_;
goto v_resetjp_1559_;
}
v_resetjp_1559_:
{
lean_object* v_day_1562_; lean_object* v___x_1564_; 
v_day_1562_ = lean_ctor_get(v_val_1558_, 2);
lean_inc(v_day_1562_);
lean_dec(v_val_1558_);
if (v_isShared_1561_ == 0)
{
lean_ctor_set(v___x_1560_, 0, v_day_1562_);
v___x_1564_ = v___x_1560_;
goto v_reusejp_1563_;
}
else
{
lean_object* v_reuseFailAlloc_1565_; 
v_reuseFailAlloc_1565_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1565_, 0, v_day_1562_);
v___x_1564_ = v_reuseFailAlloc_1565_;
goto v_reusejp_1563_;
}
v_reusejp_1563_:
{
return v___x_1564_;
}
}
}
}
case 7:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_time_x3f_1464_);
if (lean_obj_tag(v_date_x3f_1463_) == 0)
{
lean_object* v___x_1567_; 
v___x_1567_ = lean_box(0);
return v___x_1567_;
}
else
{
lean_object* v_val_1568_; lean_object* v___x_1570_; uint8_t v_isShared_1571_; uint8_t v_isSharedCheck_1576_; 
v_val_1568_ = lean_ctor_get(v_date_x3f_1463_, 0);
v_isSharedCheck_1576_ = !lean_is_exclusive(v_date_x3f_1463_);
if (v_isSharedCheck_1576_ == 0)
{
v___x_1570_ = v_date_x3f_1463_;
v_isShared_1571_ = v_isSharedCheck_1576_;
goto v_resetjp_1569_;
}
else
{
lean_inc(v_val_1568_);
lean_dec(v_date_x3f_1463_);
v___x_1570_ = lean_box(0);
v_isShared_1571_ = v_isSharedCheck_1576_;
goto v_resetjp_1569_;
}
v_resetjp_1569_:
{
lean_object* v___x_1572_; lean_object* v___x_1574_; 
v___x_1572_ = l_Std_Time_PlainDate_quarter(v_val_1568_);
lean_dec(v_val_1568_);
if (v_isShared_1571_ == 0)
{
lean_ctor_set(v___x_1570_, 0, v___x_1572_);
v___x_1574_ = v___x_1570_;
goto v_reusejp_1573_;
}
else
{
lean_object* v_reuseFailAlloc_1575_; 
v_reuseFailAlloc_1575_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1575_, 0, v___x_1572_);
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
case 8:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_time_x3f_1464_);
if (lean_obj_tag(v_date_x3f_1463_) == 0)
{
lean_object* v___x_1577_; 
v___x_1577_ = lean_box(0);
return v___x_1577_;
}
else
{
lean_object* v_val_1578_; lean_object* v___x_1580_; uint8_t v_isShared_1581_; uint8_t v_isSharedCheck_1586_; 
v_val_1578_ = lean_ctor_get(v_date_x3f_1463_, 0);
v_isSharedCheck_1586_ = !lean_is_exclusive(v_date_x3f_1463_);
if (v_isSharedCheck_1586_ == 0)
{
v___x_1580_ = v_date_x3f_1463_;
v_isShared_1581_ = v_isSharedCheck_1586_;
goto v_resetjp_1579_;
}
else
{
lean_inc(v_val_1578_);
lean_dec(v_date_x3f_1463_);
v___x_1580_ = lean_box(0);
v_isShared_1581_ = v_isSharedCheck_1586_;
goto v_resetjp_1579_;
}
v_resetjp_1579_:
{
lean_object* v___x_1582_; lean_object* v___x_1584_; 
v___x_1582_ = l_Std_Time_PlainDate_quarter(v_val_1578_);
lean_dec(v_val_1578_);
if (v_isShared_1581_ == 0)
{
lean_ctor_set(v___x_1580_, 0, v___x_1582_);
v___x_1584_ = v___x_1580_;
goto v_reusejp_1583_;
}
else
{
lean_object* v_reuseFailAlloc_1585_; 
v_reuseFailAlloc_1585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1585_, 0, v___x_1582_);
v___x_1584_ = v_reuseFailAlloc_1585_;
goto v_reusejp_1583_;
}
v_reusejp_1583_:
{
return v___x_1584_;
}
}
}
}
case 9:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_time_x3f_1464_);
if (lean_obj_tag(v_date_x3f_1463_) == 0)
{
lean_object* v___x_1587_; 
v___x_1587_ = lean_box(0);
return v___x_1587_;
}
else
{
uint8_t v_firstDayOfWeek_1588_; lean_object* v_minimalDaysInFirstWeek_1589_; lean_object* v_val_1590_; lean_object* v___x_1592_; uint8_t v_isShared_1593_; uint8_t v_isSharedCheck_1598_; 
v_firstDayOfWeek_1588_ = lean_ctor_get_uint8(v_dateformat_1462_, sizeof(void*)*2);
v_minimalDaysInFirstWeek_1589_ = lean_ctor_get(v_dateformat_1462_, 0);
v_val_1590_ = lean_ctor_get(v_date_x3f_1463_, 0);
v_isSharedCheck_1598_ = !lean_is_exclusive(v_date_x3f_1463_);
if (v_isSharedCheck_1598_ == 0)
{
v___x_1592_ = v_date_x3f_1463_;
v_isShared_1593_ = v_isSharedCheck_1598_;
goto v_resetjp_1591_;
}
else
{
lean_inc(v_val_1590_);
lean_dec(v_date_x3f_1463_);
v___x_1592_ = lean_box(0);
v_isShared_1593_ = v_isSharedCheck_1598_;
goto v_resetjp_1591_;
}
v_resetjp_1591_:
{
lean_object* v___x_1594_; lean_object* v___x_1596_; 
v___x_1594_ = l_Std_Time_PlainDate_weekYear(v_val_1590_, v_firstDayOfWeek_1588_, v_minimalDaysInFirstWeek_1589_);
if (v_isShared_1593_ == 0)
{
lean_ctor_set(v___x_1592_, 0, v___x_1594_);
v___x_1596_ = v___x_1592_;
goto v_reusejp_1595_;
}
else
{
lean_object* v_reuseFailAlloc_1597_; 
v_reuseFailAlloc_1597_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1597_, 0, v___x_1594_);
v___x_1596_ = v_reuseFailAlloc_1597_;
goto v_reusejp_1595_;
}
v_reusejp_1595_:
{
return v___x_1596_;
}
}
}
}
case 10:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_time_x3f_1464_);
if (lean_obj_tag(v_date_x3f_1463_) == 0)
{
lean_object* v___x_1599_; 
v___x_1599_ = lean_box(0);
return v___x_1599_;
}
else
{
uint8_t v_firstDayOfWeek_1600_; lean_object* v_minimalDaysInFirstWeek_1601_; lean_object* v_val_1602_; lean_object* v___x_1604_; uint8_t v_isShared_1605_; uint8_t v_isSharedCheck_1610_; 
v_firstDayOfWeek_1600_ = lean_ctor_get_uint8(v_dateformat_1462_, sizeof(void*)*2);
v_minimalDaysInFirstWeek_1601_ = lean_ctor_get(v_dateformat_1462_, 0);
v_val_1602_ = lean_ctor_get(v_date_x3f_1463_, 0);
v_isSharedCheck_1610_ = !lean_is_exclusive(v_date_x3f_1463_);
if (v_isSharedCheck_1610_ == 0)
{
v___x_1604_ = v_date_x3f_1463_;
v_isShared_1605_ = v_isSharedCheck_1610_;
goto v_resetjp_1603_;
}
else
{
lean_inc(v_val_1602_);
lean_dec(v_date_x3f_1463_);
v___x_1604_ = lean_box(0);
v_isShared_1605_ = v_isSharedCheck_1610_;
goto v_resetjp_1603_;
}
v_resetjp_1603_:
{
lean_object* v___x_1606_; lean_object* v___x_1608_; 
v___x_1606_ = l_Std_Time_PlainDate_weekOfYear(v_val_1602_, v_firstDayOfWeek_1600_, v_minimalDaysInFirstWeek_1601_);
if (v_isShared_1605_ == 0)
{
lean_ctor_set(v___x_1604_, 0, v___x_1606_);
v___x_1608_ = v___x_1604_;
goto v_reusejp_1607_;
}
else
{
lean_object* v_reuseFailAlloc_1609_; 
v_reuseFailAlloc_1609_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1609_, 0, v___x_1606_);
v___x_1608_ = v_reuseFailAlloc_1609_;
goto v_reusejp_1607_;
}
v_reusejp_1607_:
{
return v___x_1608_;
}
}
}
}
case 11:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_time_x3f_1464_);
if (lean_obj_tag(v_date_x3f_1463_) == 0)
{
lean_object* v___x_1611_; 
v___x_1611_ = lean_box(0);
return v___x_1611_;
}
else
{
uint8_t v_firstDayOfWeek_1612_; lean_object* v_val_1613_; lean_object* v___x_1615_; uint8_t v_isShared_1616_; uint8_t v_isSharedCheck_1621_; 
v_firstDayOfWeek_1612_ = lean_ctor_get_uint8(v_dateformat_1462_, sizeof(void*)*2);
v_val_1613_ = lean_ctor_get(v_date_x3f_1463_, 0);
v_isSharedCheck_1621_ = !lean_is_exclusive(v_date_x3f_1463_);
if (v_isSharedCheck_1621_ == 0)
{
v___x_1615_ = v_date_x3f_1463_;
v_isShared_1616_ = v_isSharedCheck_1621_;
goto v_resetjp_1614_;
}
else
{
lean_inc(v_val_1613_);
lean_dec(v_date_x3f_1463_);
v___x_1615_ = lean_box(0);
v_isShared_1616_ = v_isSharedCheck_1621_;
goto v_resetjp_1614_;
}
v_resetjp_1614_:
{
lean_object* v___x_1617_; lean_object* v___x_1619_; 
v___x_1617_ = l_Std_Time_PlainDate_weekOfMonth(v_val_1613_, v_firstDayOfWeek_1612_);
if (v_isShared_1616_ == 0)
{
lean_ctor_set(v___x_1615_, 0, v___x_1617_);
v___x_1619_ = v___x_1615_;
goto v_reusejp_1618_;
}
else
{
lean_object* v_reuseFailAlloc_1620_; 
v_reuseFailAlloc_1620_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1620_, 0, v___x_1617_);
v___x_1619_ = v_reuseFailAlloc_1620_;
goto v_reusejp_1618_;
}
v_reusejp_1618_:
{
return v___x_1619_;
}
}
}
}
case 12:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_time_x3f_1464_);
if (lean_obj_tag(v_date_x3f_1463_) == 0)
{
lean_object* v___x_1622_; 
v___x_1622_ = lean_box(0);
return v___x_1622_;
}
else
{
lean_object* v_val_1623_; lean_object* v___x_1625_; uint8_t v_isShared_1626_; uint8_t v_isSharedCheck_1632_; 
v_val_1623_ = lean_ctor_get(v_date_x3f_1463_, 0);
v_isSharedCheck_1632_ = !lean_is_exclusive(v_date_x3f_1463_);
if (v_isSharedCheck_1632_ == 0)
{
v___x_1625_ = v_date_x3f_1463_;
v_isShared_1626_ = v_isSharedCheck_1632_;
goto v_resetjp_1624_;
}
else
{
lean_inc(v_val_1623_);
lean_dec(v_date_x3f_1463_);
v___x_1625_ = lean_box(0);
v_isShared_1626_ = v_isSharedCheck_1632_;
goto v_resetjp_1624_;
}
v_resetjp_1624_:
{
uint8_t v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1630_; 
v___x_1627_ = l_Std_Time_PlainDate_weekday(v_val_1623_);
v___x_1628_ = lean_box(v___x_1627_);
if (v_isShared_1626_ == 0)
{
lean_ctor_set(v___x_1625_, 0, v___x_1628_);
v___x_1630_ = v___x_1625_;
goto v_reusejp_1629_;
}
else
{
lean_object* v_reuseFailAlloc_1631_; 
v_reuseFailAlloc_1631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1631_, 0, v___x_1628_);
v___x_1630_ = v_reuseFailAlloc_1631_;
goto v_reusejp_1629_;
}
v_reusejp_1629_:
{
return v___x_1630_;
}
}
}
}
case 13:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_time_x3f_1464_);
if (lean_obj_tag(v_date_x3f_1463_) == 0)
{
lean_object* v___x_1633_; 
v___x_1633_ = lean_box(0);
return v___x_1633_;
}
else
{
lean_object* v_val_1634_; lean_object* v___x_1636_; uint8_t v_isShared_1637_; uint8_t v_isSharedCheck_1643_; 
v_val_1634_ = lean_ctor_get(v_date_x3f_1463_, 0);
v_isSharedCheck_1643_ = !lean_is_exclusive(v_date_x3f_1463_);
if (v_isSharedCheck_1643_ == 0)
{
v___x_1636_ = v_date_x3f_1463_;
v_isShared_1637_ = v_isSharedCheck_1643_;
goto v_resetjp_1635_;
}
else
{
lean_inc(v_val_1634_);
lean_dec(v_date_x3f_1463_);
v___x_1636_ = lean_box(0);
v_isShared_1637_ = v_isSharedCheck_1643_;
goto v_resetjp_1635_;
}
v_resetjp_1635_:
{
uint8_t v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1641_; 
v___x_1638_ = l_Std_Time_PlainDate_weekday(v_val_1634_);
v___x_1639_ = lean_box(v___x_1638_);
if (v_isShared_1637_ == 0)
{
lean_ctor_set(v___x_1636_, 0, v___x_1639_);
v___x_1641_ = v___x_1636_;
goto v_reusejp_1640_;
}
else
{
lean_object* v_reuseFailAlloc_1642_; 
v_reuseFailAlloc_1642_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1642_, 0, v___x_1639_);
v___x_1641_ = v_reuseFailAlloc_1642_;
goto v_reusejp_1640_;
}
v_reusejp_1640_:
{
return v___x_1641_;
}
}
}
}
case 14:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_time_x3f_1464_);
if (lean_obj_tag(v_date_x3f_1463_) == 0)
{
lean_object* v___x_1644_; 
v___x_1644_ = lean_box(0);
return v___x_1644_;
}
else
{
lean_object* v_val_1645_; lean_object* v___x_1647_; uint8_t v_isShared_1648_; uint8_t v_isSharedCheck_1654_; 
v_val_1645_ = lean_ctor_get(v_date_x3f_1463_, 0);
v_isSharedCheck_1654_ = !lean_is_exclusive(v_date_x3f_1463_);
if (v_isSharedCheck_1654_ == 0)
{
v___x_1647_ = v_date_x3f_1463_;
v_isShared_1648_ = v_isSharedCheck_1654_;
goto v_resetjp_1646_;
}
else
{
lean_inc(v_val_1645_);
lean_dec(v_date_x3f_1463_);
v___x_1647_ = lean_box(0);
v_isShared_1648_ = v_isSharedCheck_1654_;
goto v_resetjp_1646_;
}
v_resetjp_1646_:
{
uint8_t v___x_1649_; lean_object* v___x_1650_; lean_object* v___x_1652_; 
v___x_1649_ = l_Std_Time_PlainDate_weekday(v_val_1645_);
v___x_1650_ = lean_box(v___x_1649_);
if (v_isShared_1648_ == 0)
{
lean_ctor_set(v___x_1647_, 0, v___x_1650_);
v___x_1652_ = v___x_1647_;
goto v_reusejp_1651_;
}
else
{
lean_object* v_reuseFailAlloc_1653_; 
v_reuseFailAlloc_1653_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1653_, 0, v___x_1650_);
v___x_1652_ = v_reuseFailAlloc_1653_;
goto v_reusejp_1651_;
}
v_reusejp_1651_:
{
return v___x_1652_;
}
}
}
}
case 15:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_time_x3f_1464_);
if (lean_obj_tag(v_date_x3f_1463_) == 0)
{
lean_object* v___x_1655_; 
v___x_1655_ = lean_box(0);
return v___x_1655_;
}
else
{
lean_object* v_val_1656_; lean_object* v___x_1658_; uint8_t v_isShared_1659_; uint8_t v_isSharedCheck_1664_; 
v_val_1656_ = lean_ctor_get(v_date_x3f_1463_, 0);
v_isSharedCheck_1664_ = !lean_is_exclusive(v_date_x3f_1463_);
if (v_isSharedCheck_1664_ == 0)
{
v___x_1658_ = v_date_x3f_1463_;
v_isShared_1659_ = v_isSharedCheck_1664_;
goto v_resetjp_1657_;
}
else
{
lean_inc(v_val_1656_);
lean_dec(v_date_x3f_1463_);
v___x_1658_ = lean_box(0);
v_isShared_1659_ = v_isSharedCheck_1664_;
goto v_resetjp_1657_;
}
v_resetjp_1657_:
{
lean_object* v___x_1660_; lean_object* v___x_1662_; 
v___x_1660_ = l_Std_Time_PlainDate_alignedWeekOfMonth(v_val_1656_);
lean_dec(v_val_1656_);
if (v_isShared_1659_ == 0)
{
lean_ctor_set(v___x_1658_, 0, v___x_1660_);
v___x_1662_ = v___x_1658_;
goto v_reusejp_1661_;
}
else
{
lean_object* v_reuseFailAlloc_1663_; 
v_reuseFailAlloc_1663_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1663_, 0, v___x_1660_);
v___x_1662_ = v_reuseFailAlloc_1663_;
goto v_reusejp_1661_;
}
v_reusejp_1661_:
{
return v___x_1662_;
}
}
}
}
case 16:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_date_x3f_1463_);
if (lean_obj_tag(v_time_x3f_1464_) == 0)
{
lean_object* v___x_1665_; 
v___x_1665_ = lean_box(0);
return v___x_1665_;
}
else
{
lean_object* v_val_1666_; lean_object* v___x_1668_; uint8_t v_isShared_1669_; uint8_t v_isSharedCheck_1676_; 
v_val_1666_ = lean_ctor_get(v_time_x3f_1464_, 0);
v_isSharedCheck_1676_ = !lean_is_exclusive(v_time_x3f_1464_);
if (v_isSharedCheck_1676_ == 0)
{
v___x_1668_ = v_time_x3f_1464_;
v_isShared_1669_ = v_isSharedCheck_1676_;
goto v_resetjp_1667_;
}
else
{
lean_inc(v_val_1666_);
lean_dec(v_time_x3f_1464_);
v___x_1668_ = lean_box(0);
v_isShared_1669_ = v_isSharedCheck_1676_;
goto v_resetjp_1667_;
}
v_resetjp_1667_:
{
lean_object* v_hour_1670_; uint8_t v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1674_; 
v_hour_1670_ = lean_ctor_get(v_val_1666_, 0);
lean_inc(v_hour_1670_);
lean_dec(v_val_1666_);
v___x_1671_ = l_Std_Time_HourMarker_ofOrdinal(v_hour_1670_);
lean_dec(v_hour_1670_);
v___x_1672_ = lean_box(v___x_1671_);
if (v_isShared_1669_ == 0)
{
lean_ctor_set(v___x_1668_, 0, v___x_1672_);
v___x_1674_ = v___x_1668_;
goto v_reusejp_1673_;
}
else
{
lean_object* v_reuseFailAlloc_1675_; 
v_reuseFailAlloc_1675_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1675_, 0, v___x_1672_);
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
case 17:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_date_x3f_1463_);
if (lean_obj_tag(v_time_x3f_1464_) == 0)
{
lean_object* v___x_1677_; 
v___x_1677_ = lean_box(0);
return v___x_1677_;
}
else
{
lean_object* v_val_1678_; lean_object* v___x_1680_; uint8_t v_isShared_1681_; uint8_t v_isSharedCheck_1690_; 
v_val_1678_ = lean_ctor_get(v_time_x3f_1464_, 0);
v_isSharedCheck_1690_ = !lean_is_exclusive(v_time_x3f_1464_);
if (v_isSharedCheck_1690_ == 0)
{
v___x_1680_ = v_time_x3f_1464_;
v_isShared_1681_ = v_isSharedCheck_1690_;
goto v_resetjp_1679_;
}
else
{
lean_inc(v_val_1678_);
lean_dec(v_time_x3f_1464_);
v___x_1680_ = lean_box(0);
v_isShared_1681_ = v_isSharedCheck_1690_;
goto v_resetjp_1679_;
}
v_resetjp_1679_:
{
lean_object* v_hour_1682_; lean_object* v_minute_1683_; lean_object* v_second_1684_; uint8_t v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1688_; 
v_hour_1682_ = lean_ctor_get(v_val_1678_, 0);
lean_inc(v_hour_1682_);
v_minute_1683_ = lean_ctor_get(v_val_1678_, 1);
lean_inc(v_minute_1683_);
v_second_1684_ = lean_ctor_get(v_val_1678_, 2);
lean_inc(v_second_1684_);
lean_dec(v_val_1678_);
v___x_1685_ = l_Std_Time_classifyDayPeriod(v_hour_1682_, v_minute_1683_, v_second_1684_);
lean_dec(v_second_1684_);
lean_dec(v_minute_1683_);
lean_dec(v_hour_1682_);
v___x_1686_ = lean_box(v___x_1685_);
if (v_isShared_1681_ == 0)
{
lean_ctor_set(v___x_1680_, 0, v___x_1686_);
v___x_1688_ = v___x_1680_;
goto v_reusejp_1687_;
}
else
{
lean_object* v_reuseFailAlloc_1689_; 
v_reuseFailAlloc_1689_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1689_, 0, v___x_1686_);
v___x_1688_ = v_reuseFailAlloc_1689_;
goto v_reusejp_1687_;
}
v_reusejp_1687_:
{
return v___x_1688_;
}
}
}
}
case 18:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_date_x3f_1463_);
if (lean_obj_tag(v_time_x3f_1464_) == 0)
{
lean_object* v___x_1691_; 
v___x_1691_ = lean_box(0);
return v___x_1691_;
}
else
{
lean_object* v_val_1692_; lean_object* v___x_1694_; uint8_t v_isShared_1695_; uint8_t v_isSharedCheck_1704_; 
v_val_1692_ = lean_ctor_get(v_time_x3f_1464_, 0);
v_isSharedCheck_1704_ = !lean_is_exclusive(v_time_x3f_1464_);
if (v_isSharedCheck_1704_ == 0)
{
v___x_1694_ = v_time_x3f_1464_;
v_isShared_1695_ = v_isSharedCheck_1704_;
goto v_resetjp_1693_;
}
else
{
lean_inc(v_val_1692_);
lean_dec(v_time_x3f_1464_);
v___x_1694_ = lean_box(0);
v_isShared_1695_ = v_isSharedCheck_1704_;
goto v_resetjp_1693_;
}
v_resetjp_1693_:
{
lean_object* v_hour_1696_; lean_object* v_minute_1697_; lean_object* v_second_1698_; uint8_t v___x_1699_; lean_object* v___x_1700_; lean_object* v___x_1702_; 
v_hour_1696_ = lean_ctor_get(v_val_1692_, 0);
lean_inc(v_hour_1696_);
v_minute_1697_ = lean_ctor_get(v_val_1692_, 1);
lean_inc(v_minute_1697_);
v_second_1698_ = lean_ctor_get(v_val_1692_, 2);
lean_inc(v_second_1698_);
lean_dec(v_val_1692_);
v___x_1699_ = l_Std_Time_classifyExtendedDayPeriod(v_hour_1696_, v_minute_1697_, v_second_1698_);
lean_dec(v_second_1698_);
lean_dec(v_minute_1697_);
lean_dec(v_hour_1696_);
v___x_1700_ = lean_box(v___x_1699_);
if (v_isShared_1695_ == 0)
{
lean_ctor_set(v___x_1694_, 0, v___x_1700_);
v___x_1702_ = v___x_1694_;
goto v_reusejp_1701_;
}
else
{
lean_object* v_reuseFailAlloc_1703_; 
v_reuseFailAlloc_1703_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1703_, 0, v___x_1700_);
v___x_1702_ = v_reuseFailAlloc_1703_;
goto v_reusejp_1701_;
}
v_reusejp_1701_:
{
return v___x_1702_;
}
}
}
}
case 19:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_date_x3f_1463_);
if (lean_obj_tag(v_time_x3f_1464_) == 0)
{
lean_object* v___x_1705_; 
v___x_1705_ = lean_box(0);
return v___x_1705_;
}
else
{
lean_object* v_val_1706_; lean_object* v___x_1708_; uint8_t v_isShared_1709_; uint8_t v_isSharedCheck_1715_; 
v_val_1706_ = lean_ctor_get(v_time_x3f_1464_, 0);
v_isSharedCheck_1715_ = !lean_is_exclusive(v_time_x3f_1464_);
if (v_isSharedCheck_1715_ == 0)
{
v___x_1708_ = v_time_x3f_1464_;
v_isShared_1709_ = v_isSharedCheck_1715_;
goto v_resetjp_1707_;
}
else
{
lean_inc(v_val_1706_);
lean_dec(v_time_x3f_1464_);
v___x_1708_ = lean_box(0);
v_isShared_1709_ = v_isSharedCheck_1715_;
goto v_resetjp_1707_;
}
v_resetjp_1707_:
{
lean_object* v_hour_1710_; lean_object* v___x_1711_; lean_object* v___x_1713_; 
v_hour_1710_ = lean_ctor_get(v_val_1706_, 0);
lean_inc(v_hour_1710_);
lean_dec(v_val_1706_);
v___x_1711_ = l_Std_Time_Hour_Ordinal_toRelative(v_hour_1710_);
lean_dec(v_hour_1710_);
if (v_isShared_1709_ == 0)
{
lean_ctor_set(v___x_1708_, 0, v___x_1711_);
v___x_1713_ = v___x_1708_;
goto v_reusejp_1712_;
}
else
{
lean_object* v_reuseFailAlloc_1714_; 
v_reuseFailAlloc_1714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1714_, 0, v___x_1711_);
v___x_1713_ = v_reuseFailAlloc_1714_;
goto v_reusejp_1712_;
}
v_reusejp_1712_:
{
return v___x_1713_;
}
}
}
}
case 20:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_date_x3f_1463_);
if (lean_obj_tag(v_time_x3f_1464_) == 0)
{
lean_object* v___x_1716_; 
v___x_1716_ = lean_box(0);
return v___x_1716_;
}
else
{
lean_object* v_val_1717_; lean_object* v___x_1719_; uint8_t v_isShared_1720_; uint8_t v_isSharedCheck_1727_; 
v_val_1717_ = lean_ctor_get(v_time_x3f_1464_, 0);
v_isSharedCheck_1727_ = !lean_is_exclusive(v_time_x3f_1464_);
if (v_isSharedCheck_1727_ == 0)
{
v___x_1719_ = v_time_x3f_1464_;
v_isShared_1720_ = v_isSharedCheck_1727_;
goto v_resetjp_1718_;
}
else
{
lean_inc(v_val_1717_);
lean_dec(v_time_x3f_1464_);
v___x_1719_ = lean_box(0);
v_isShared_1720_ = v_isSharedCheck_1727_;
goto v_resetjp_1718_;
}
v_resetjp_1718_:
{
lean_object* v_hour_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1725_; 
v_hour_1721_ = lean_ctor_get(v_val_1717_, 0);
lean_inc(v_hour_1721_);
lean_dec(v_val_1717_);
v___x_1722_ = lean_obj_once(&l_Std_Time_classifyDayPeriod___closed__0, &l_Std_Time_classifyDayPeriod___closed__0_once, _init_l_Std_Time_classifyDayPeriod___closed__0);
v___x_1723_ = lean_int_emod(v_hour_1721_, v___x_1722_);
lean_dec(v_hour_1721_);
if (v_isShared_1720_ == 0)
{
lean_ctor_set(v___x_1719_, 0, v___x_1723_);
v___x_1725_ = v___x_1719_;
goto v_reusejp_1724_;
}
else
{
lean_object* v_reuseFailAlloc_1726_; 
v_reuseFailAlloc_1726_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1726_, 0, v___x_1723_);
v___x_1725_ = v_reuseFailAlloc_1726_;
goto v_reusejp_1724_;
}
v_reusejp_1724_:
{
return v___x_1725_;
}
}
}
}
case 21:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_date_x3f_1463_);
if (lean_obj_tag(v_time_x3f_1464_) == 0)
{
lean_object* v___x_1728_; 
v___x_1728_ = lean_box(0);
return v___x_1728_;
}
else
{
lean_object* v_val_1729_; lean_object* v___x_1731_; uint8_t v_isShared_1732_; uint8_t v_isSharedCheck_1738_; 
v_val_1729_ = lean_ctor_get(v_time_x3f_1464_, 0);
v_isSharedCheck_1738_ = !lean_is_exclusive(v_time_x3f_1464_);
if (v_isSharedCheck_1738_ == 0)
{
v___x_1731_ = v_time_x3f_1464_;
v_isShared_1732_ = v_isSharedCheck_1738_;
goto v_resetjp_1730_;
}
else
{
lean_inc(v_val_1729_);
lean_dec(v_time_x3f_1464_);
v___x_1731_ = lean_box(0);
v_isShared_1732_ = v_isSharedCheck_1738_;
goto v_resetjp_1730_;
}
v_resetjp_1730_:
{
lean_object* v_hour_1733_; lean_object* v___x_1734_; lean_object* v___x_1736_; 
v_hour_1733_ = lean_ctor_get(v_val_1729_, 0);
lean_inc(v_hour_1733_);
lean_dec(v_val_1729_);
v___x_1734_ = l_Std_Time_Hour_Ordinal_shiftTo1BasedHour(v_hour_1733_);
lean_dec(v_hour_1733_);
if (v_isShared_1732_ == 0)
{
lean_ctor_set(v___x_1731_, 0, v___x_1734_);
v___x_1736_ = v___x_1731_;
goto v_reusejp_1735_;
}
else
{
lean_object* v_reuseFailAlloc_1737_; 
v_reuseFailAlloc_1737_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1737_, 0, v___x_1734_);
v___x_1736_ = v_reuseFailAlloc_1737_;
goto v_reusejp_1735_;
}
v_reusejp_1735_:
{
return v___x_1736_;
}
}
}
}
case 22:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_date_x3f_1463_);
if (lean_obj_tag(v_time_x3f_1464_) == 0)
{
lean_object* v___x_1739_; 
v___x_1739_ = lean_box(0);
return v___x_1739_;
}
else
{
lean_object* v_val_1740_; lean_object* v___x_1742_; uint8_t v_isShared_1743_; uint8_t v_isSharedCheck_1748_; 
v_val_1740_ = lean_ctor_get(v_time_x3f_1464_, 0);
v_isSharedCheck_1748_ = !lean_is_exclusive(v_time_x3f_1464_);
if (v_isSharedCheck_1748_ == 0)
{
v___x_1742_ = v_time_x3f_1464_;
v_isShared_1743_ = v_isSharedCheck_1748_;
goto v_resetjp_1741_;
}
else
{
lean_inc(v_val_1740_);
lean_dec(v_time_x3f_1464_);
v___x_1742_ = lean_box(0);
v_isShared_1743_ = v_isSharedCheck_1748_;
goto v_resetjp_1741_;
}
v_resetjp_1741_:
{
lean_object* v_hour_1744_; lean_object* v___x_1746_; 
v_hour_1744_ = lean_ctor_get(v_val_1740_, 0);
lean_inc(v_hour_1744_);
lean_dec(v_val_1740_);
if (v_isShared_1743_ == 0)
{
lean_ctor_set(v___x_1742_, 0, v_hour_1744_);
v___x_1746_ = v___x_1742_;
goto v_reusejp_1745_;
}
else
{
lean_object* v_reuseFailAlloc_1747_; 
v_reuseFailAlloc_1747_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1747_, 0, v_hour_1744_);
v___x_1746_ = v_reuseFailAlloc_1747_;
goto v_reusejp_1745_;
}
v_reusejp_1745_:
{
return v___x_1746_;
}
}
}
}
case 23:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_date_x3f_1463_);
if (lean_obj_tag(v_time_x3f_1464_) == 0)
{
lean_object* v___x_1749_; 
v___x_1749_ = lean_box(0);
return v___x_1749_;
}
else
{
lean_object* v_val_1750_; lean_object* v___x_1752_; uint8_t v_isShared_1753_; uint8_t v_isSharedCheck_1758_; 
v_val_1750_ = lean_ctor_get(v_time_x3f_1464_, 0);
v_isSharedCheck_1758_ = !lean_is_exclusive(v_time_x3f_1464_);
if (v_isSharedCheck_1758_ == 0)
{
v___x_1752_ = v_time_x3f_1464_;
v_isShared_1753_ = v_isSharedCheck_1758_;
goto v_resetjp_1751_;
}
else
{
lean_inc(v_val_1750_);
lean_dec(v_time_x3f_1464_);
v___x_1752_ = lean_box(0);
v_isShared_1753_ = v_isSharedCheck_1758_;
goto v_resetjp_1751_;
}
v_resetjp_1751_:
{
lean_object* v_minute_1754_; lean_object* v___x_1756_; 
v_minute_1754_ = lean_ctor_get(v_val_1750_, 1);
lean_inc(v_minute_1754_);
lean_dec(v_val_1750_);
if (v_isShared_1753_ == 0)
{
lean_ctor_set(v___x_1752_, 0, v_minute_1754_);
v___x_1756_ = v___x_1752_;
goto v_reusejp_1755_;
}
else
{
lean_object* v_reuseFailAlloc_1757_; 
v_reuseFailAlloc_1757_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1757_, 0, v_minute_1754_);
v___x_1756_ = v_reuseFailAlloc_1757_;
goto v_reusejp_1755_;
}
v_reusejp_1755_:
{
return v___x_1756_;
}
}
}
}
case 24:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_date_x3f_1463_);
if (lean_obj_tag(v_time_x3f_1464_) == 0)
{
lean_object* v___x_1759_; 
v___x_1759_ = lean_box(0);
return v___x_1759_;
}
else
{
lean_object* v_val_1760_; lean_object* v___x_1762_; uint8_t v_isShared_1763_; uint8_t v_isSharedCheck_1768_; 
v_val_1760_ = lean_ctor_get(v_time_x3f_1464_, 0);
v_isSharedCheck_1768_ = !lean_is_exclusive(v_time_x3f_1464_);
if (v_isSharedCheck_1768_ == 0)
{
v___x_1762_ = v_time_x3f_1464_;
v_isShared_1763_ = v_isSharedCheck_1768_;
goto v_resetjp_1761_;
}
else
{
lean_inc(v_val_1760_);
lean_dec(v_time_x3f_1464_);
v___x_1762_ = lean_box(0);
v_isShared_1763_ = v_isSharedCheck_1768_;
goto v_resetjp_1761_;
}
v_resetjp_1761_:
{
lean_object* v_second_1764_; lean_object* v___x_1766_; 
v_second_1764_ = lean_ctor_get(v_val_1760_, 2);
lean_inc(v_second_1764_);
lean_dec(v_val_1760_);
if (v_isShared_1763_ == 0)
{
lean_ctor_set(v___x_1762_, 0, v_second_1764_);
v___x_1766_ = v___x_1762_;
goto v_reusejp_1765_;
}
else
{
lean_object* v_reuseFailAlloc_1767_; 
v_reuseFailAlloc_1767_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1767_, 0, v_second_1764_);
v___x_1766_ = v_reuseFailAlloc_1767_;
goto v_reusejp_1765_;
}
v_reusejp_1765_:
{
return v___x_1766_;
}
}
}
}
case 25:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_date_x3f_1463_);
if (lean_obj_tag(v_time_x3f_1464_) == 0)
{
lean_object* v___x_1769_; 
v___x_1769_ = lean_box(0);
return v___x_1769_;
}
else
{
lean_object* v_val_1770_; lean_object* v___x_1772_; uint8_t v_isShared_1773_; uint8_t v_isSharedCheck_1778_; 
v_val_1770_ = lean_ctor_get(v_time_x3f_1464_, 0);
v_isSharedCheck_1778_ = !lean_is_exclusive(v_time_x3f_1464_);
if (v_isSharedCheck_1778_ == 0)
{
v___x_1772_ = v_time_x3f_1464_;
v_isShared_1773_ = v_isSharedCheck_1778_;
goto v_resetjp_1771_;
}
else
{
lean_inc(v_val_1770_);
lean_dec(v_time_x3f_1464_);
v___x_1772_ = lean_box(0);
v_isShared_1773_ = v_isSharedCheck_1778_;
goto v_resetjp_1771_;
}
v_resetjp_1771_:
{
lean_object* v_nanosecond_1774_; lean_object* v___x_1776_; 
v_nanosecond_1774_ = lean_ctor_get(v_val_1770_, 3);
lean_inc(v_nanosecond_1774_);
lean_dec(v_val_1770_);
if (v_isShared_1773_ == 0)
{
lean_ctor_set(v___x_1772_, 0, v_nanosecond_1774_);
v___x_1776_ = v___x_1772_;
goto v_reusejp_1775_;
}
else
{
lean_object* v_reuseFailAlloc_1777_; 
v_reuseFailAlloc_1777_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1777_, 0, v_nanosecond_1774_);
v___x_1776_ = v_reuseFailAlloc_1777_;
goto v_reusejp_1775_;
}
v_reusejp_1775_:
{
return v___x_1776_;
}
}
}
}
case 26:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_date_x3f_1463_);
if (lean_obj_tag(v_time_x3f_1464_) == 0)
{
lean_object* v___x_1779_; 
v___x_1779_ = lean_box(0);
return v___x_1779_;
}
else
{
lean_object* v_val_1780_; lean_object* v___x_1782_; uint8_t v_isShared_1783_; uint8_t v_isSharedCheck_1788_; 
v_val_1780_ = lean_ctor_get(v_time_x3f_1464_, 0);
v_isSharedCheck_1788_ = !lean_is_exclusive(v_time_x3f_1464_);
if (v_isSharedCheck_1788_ == 0)
{
v___x_1782_ = v_time_x3f_1464_;
v_isShared_1783_ = v_isSharedCheck_1788_;
goto v_resetjp_1781_;
}
else
{
lean_inc(v_val_1780_);
lean_dec(v_time_x3f_1464_);
v___x_1782_ = lean_box(0);
v_isShared_1783_ = v_isSharedCheck_1788_;
goto v_resetjp_1781_;
}
v_resetjp_1781_:
{
lean_object* v___x_1784_; lean_object* v___x_1786_; 
v___x_1784_ = l_Std_Time_PlainTime_toMilliseconds(v_val_1780_);
lean_dec(v_val_1780_);
if (v_isShared_1783_ == 0)
{
lean_ctor_set(v___x_1782_, 0, v___x_1784_);
v___x_1786_ = v___x_1782_;
goto v_reusejp_1785_;
}
else
{
lean_object* v_reuseFailAlloc_1787_; 
v_reuseFailAlloc_1787_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1787_, 0, v___x_1784_);
v___x_1786_ = v_reuseFailAlloc_1787_;
goto v_reusejp_1785_;
}
v_reusejp_1785_:
{
return v___x_1786_;
}
}
}
}
case 27:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_date_x3f_1463_);
if (lean_obj_tag(v_time_x3f_1464_) == 0)
{
lean_object* v___x_1789_; 
v___x_1789_ = lean_box(0);
return v___x_1789_;
}
else
{
lean_object* v_val_1790_; lean_object* v___x_1792_; uint8_t v_isShared_1793_; uint8_t v_isSharedCheck_1798_; 
v_val_1790_ = lean_ctor_get(v_time_x3f_1464_, 0);
v_isSharedCheck_1798_ = !lean_is_exclusive(v_time_x3f_1464_);
if (v_isSharedCheck_1798_ == 0)
{
v___x_1792_ = v_time_x3f_1464_;
v_isShared_1793_ = v_isSharedCheck_1798_;
goto v_resetjp_1791_;
}
else
{
lean_inc(v_val_1790_);
lean_dec(v_time_x3f_1464_);
v___x_1792_ = lean_box(0);
v_isShared_1793_ = v_isSharedCheck_1798_;
goto v_resetjp_1791_;
}
v_resetjp_1791_:
{
lean_object* v_nanosecond_1794_; lean_object* v___x_1796_; 
v_nanosecond_1794_ = lean_ctor_get(v_val_1790_, 3);
lean_inc(v_nanosecond_1794_);
lean_dec(v_val_1790_);
if (v_isShared_1793_ == 0)
{
lean_ctor_set(v___x_1792_, 0, v_nanosecond_1794_);
v___x_1796_ = v___x_1792_;
goto v_reusejp_1795_;
}
else
{
lean_object* v_reuseFailAlloc_1797_; 
v_reuseFailAlloc_1797_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1797_, 0, v_nanosecond_1794_);
v___x_1796_ = v_reuseFailAlloc_1797_;
goto v_reusejp_1795_;
}
v_reusejp_1795_:
{
return v___x_1796_;
}
}
}
}
case 28:
{
lean_dec(v_zone_x3f_1465_);
lean_dec(v_date_x3f_1463_);
if (lean_obj_tag(v_time_x3f_1464_) == 0)
{
lean_object* v___x_1799_; 
v___x_1799_ = lean_box(0);
return v___x_1799_;
}
else
{
lean_object* v_val_1800_; lean_object* v___x_1802_; uint8_t v_isShared_1803_; uint8_t v_isSharedCheck_1808_; 
v_val_1800_ = lean_ctor_get(v_time_x3f_1464_, 0);
v_isSharedCheck_1808_ = !lean_is_exclusive(v_time_x3f_1464_);
if (v_isSharedCheck_1808_ == 0)
{
v___x_1802_ = v_time_x3f_1464_;
v_isShared_1803_ = v_isSharedCheck_1808_;
goto v_resetjp_1801_;
}
else
{
lean_inc(v_val_1800_);
lean_dec(v_time_x3f_1464_);
v___x_1802_ = lean_box(0);
v_isShared_1803_ = v_isSharedCheck_1808_;
goto v_resetjp_1801_;
}
v_resetjp_1801_:
{
lean_object* v___x_1804_; lean_object* v___x_1806_; 
v___x_1804_ = l_Std_Time_PlainTime_toNanoseconds(v_val_1800_);
lean_dec(v_val_1800_);
if (v_isShared_1803_ == 0)
{
lean_ctor_set(v___x_1802_, 0, v___x_1804_);
v___x_1806_ = v___x_1802_;
goto v_reusejp_1805_;
}
else
{
lean_object* v_reuseFailAlloc_1807_; 
v_reuseFailAlloc_1807_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1807_, 0, v___x_1804_);
v___x_1806_ = v_reuseFailAlloc_1807_;
goto v_reusejp_1805_;
}
v_reusejp_1805_:
{
return v___x_1806_;
}
}
}
}
case 29:
{
uint8_t v_presentation_1809_; 
lean_dec(v_time_x3f_1464_);
lean_dec(v_date_x3f_1463_);
v_presentation_1809_ = lean_ctor_get_uint8(v_modifier_1466_, 0);
if (v_presentation_1809_ == 0)
{
if (lean_obj_tag(v_zone_x3f_1465_) == 0)
{
lean_object* v___x_1810_; 
v___x_1810_ = lean_box(0);
return v___x_1810_;
}
else
{
lean_object* v___x_1811_; 
lean_dec_ref_known(v_zone_x3f_1465_, 1);
v___x_1811_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__2));
return v___x_1811_;
}
}
else
{
goto v___jp_1467_;
}
}
case 30:
{
uint8_t v_presentation_1812_; 
lean_dec(v_time_x3f_1464_);
lean_dec(v_date_x3f_1463_);
v_presentation_1812_ = lean_ctor_get_uint8(v_modifier_1466_, 0);
if (v_presentation_1812_ == 0)
{
if (lean_obj_tag(v_zone_x3f_1465_) == 0)
{
lean_object* v___x_1813_; 
v___x_1813_ = lean_box(0);
return v___x_1813_;
}
else
{
lean_object* v_val_1814_; lean_object* v___x_1816_; uint8_t v_isShared_1817_; uint8_t v_isSharedCheck_1824_; 
v_val_1814_ = lean_ctor_get(v_zone_x3f_1465_, 0);
v_isSharedCheck_1824_ = !lean_is_exclusive(v_zone_x3f_1465_);
if (v_isSharedCheck_1824_ == 0)
{
v___x_1816_ = v_zone_x3f_1465_;
v_isShared_1817_ = v_isSharedCheck_1824_;
goto v_resetjp_1815_;
}
else
{
lean_inc(v_val_1814_);
lean_dec(v_zone_x3f_1465_);
v___x_1816_ = lean_box(0);
v_isShared_1817_ = v_isSharedCheck_1824_;
goto v_resetjp_1815_;
}
v_resetjp_1815_:
{
lean_object* v_offset_1818_; lean_object* v_abbreviation_1819_; lean_object* v___x_1820_; lean_object* v___x_1822_; 
v_offset_1818_ = lean_ctor_get(v_val_1814_, 0);
lean_inc(v_offset_1818_);
v_abbreviation_1819_ = lean_ctor_get(v_val_1814_, 2);
lean_inc_ref(v_abbreviation_1819_);
lean_dec(v_val_1814_);
v___x_1820_ = l___private_Std_Time_Format_Basic_0__Std_Time_zoneLabel(v_abbreviation_1819_, v_offset_1818_);
lean_dec_ref(v_abbreviation_1819_);
if (v_isShared_1817_ == 0)
{
lean_ctor_set(v___x_1816_, 0, v___x_1820_);
v___x_1822_ = v___x_1816_;
goto v_reusejp_1821_;
}
else
{
lean_object* v_reuseFailAlloc_1823_; 
v_reuseFailAlloc_1823_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1823_, 0, v___x_1820_);
v___x_1822_ = v_reuseFailAlloc_1823_;
goto v_reusejp_1821_;
}
v_reusejp_1821_:
{
return v___x_1822_;
}
}
}
}
else
{
if (lean_obj_tag(v_zone_x3f_1465_) == 0)
{
lean_object* v___x_1825_; 
v___x_1825_ = lean_box(0);
return v___x_1825_;
}
else
{
lean_object* v_val_1826_; lean_object* v___x_1828_; uint8_t v_isShared_1829_; uint8_t v_isSharedCheck_1836_; 
v_val_1826_ = lean_ctor_get(v_zone_x3f_1465_, 0);
v_isSharedCheck_1836_ = !lean_is_exclusive(v_zone_x3f_1465_);
if (v_isSharedCheck_1836_ == 0)
{
v___x_1828_ = v_zone_x3f_1465_;
v_isShared_1829_ = v_isSharedCheck_1836_;
goto v_resetjp_1827_;
}
else
{
lean_inc(v_val_1826_);
lean_dec(v_zone_x3f_1465_);
v___x_1828_ = lean_box(0);
v_isShared_1829_ = v_isSharedCheck_1836_;
goto v_resetjp_1827_;
}
v_resetjp_1827_:
{
lean_object* v_offset_1830_; lean_object* v_name_1831_; lean_object* v___x_1832_; lean_object* v___x_1834_; 
v_offset_1830_ = lean_ctor_get(v_val_1826_, 0);
lean_inc(v_offset_1830_);
v_name_1831_ = lean_ctor_get(v_val_1826_, 1);
lean_inc_ref(v_name_1831_);
lean_dec(v_val_1826_);
v___x_1832_ = l___private_Std_Time_Format_Basic_0__Std_Time_zoneLabel(v_name_1831_, v_offset_1830_);
lean_dec_ref(v_name_1831_);
if (v_isShared_1829_ == 0)
{
lean_ctor_set(v___x_1828_, 0, v___x_1832_);
v___x_1834_ = v___x_1828_;
goto v_reusejp_1833_;
}
else
{
lean_object* v_reuseFailAlloc_1835_; 
v_reuseFailAlloc_1835_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1835_, 0, v___x_1832_);
v___x_1834_ = v_reuseFailAlloc_1835_;
goto v_reusejp_1833_;
}
v_reusejp_1833_:
{
return v___x_1834_;
}
}
}
}
}
case 31:
{
uint8_t v_presentation_1837_; 
lean_dec(v_time_x3f_1464_);
lean_dec(v_date_x3f_1463_);
v_presentation_1837_ = lean_ctor_get_uint8(v_modifier_1466_, 0);
if (v_presentation_1837_ == 0)
{
if (lean_obj_tag(v_zone_x3f_1465_) == 0)
{
lean_object* v___x_1838_; 
v___x_1838_ = lean_box(0);
return v___x_1838_;
}
else
{
lean_object* v_val_1839_; lean_object* v___x_1841_; uint8_t v_isShared_1842_; uint8_t v_isSharedCheck_1849_; 
v_val_1839_ = lean_ctor_get(v_zone_x3f_1465_, 0);
v_isSharedCheck_1849_ = !lean_is_exclusive(v_zone_x3f_1465_);
if (v_isSharedCheck_1849_ == 0)
{
v___x_1841_ = v_zone_x3f_1465_;
v_isShared_1842_ = v_isSharedCheck_1849_;
goto v_resetjp_1840_;
}
else
{
lean_inc(v_val_1839_);
lean_dec(v_zone_x3f_1465_);
v___x_1841_ = lean_box(0);
v_isShared_1842_ = v_isSharedCheck_1849_;
goto v_resetjp_1840_;
}
v_resetjp_1840_:
{
lean_object* v_offset_1843_; lean_object* v_abbreviation_1844_; lean_object* v___x_1845_; lean_object* v___x_1847_; 
v_offset_1843_ = lean_ctor_get(v_val_1839_, 0);
lean_inc(v_offset_1843_);
v_abbreviation_1844_ = lean_ctor_get(v_val_1839_, 2);
lean_inc_ref(v_abbreviation_1844_);
lean_dec(v_val_1839_);
v___x_1845_ = l___private_Std_Time_Format_Basic_0__Std_Time_zoneLabel(v_abbreviation_1844_, v_offset_1843_);
lean_dec_ref(v_abbreviation_1844_);
if (v_isShared_1842_ == 0)
{
lean_ctor_set(v___x_1841_, 0, v___x_1845_);
v___x_1847_ = v___x_1841_;
goto v_reusejp_1846_;
}
else
{
lean_object* v_reuseFailAlloc_1848_; 
v_reuseFailAlloc_1848_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1848_, 0, v___x_1845_);
v___x_1847_ = v_reuseFailAlloc_1848_;
goto v_reusejp_1846_;
}
v_reusejp_1846_:
{
return v___x_1847_;
}
}
}
}
else
{
if (lean_obj_tag(v_zone_x3f_1465_) == 0)
{
lean_object* v___x_1850_; 
v___x_1850_ = lean_box(0);
return v___x_1850_;
}
else
{
lean_object* v_val_1851_; lean_object* v___x_1853_; uint8_t v_isShared_1854_; uint8_t v_isSharedCheck_1861_; 
v_val_1851_ = lean_ctor_get(v_zone_x3f_1465_, 0);
v_isSharedCheck_1861_ = !lean_is_exclusive(v_zone_x3f_1465_);
if (v_isSharedCheck_1861_ == 0)
{
v___x_1853_ = v_zone_x3f_1465_;
v_isShared_1854_ = v_isSharedCheck_1861_;
goto v_resetjp_1852_;
}
else
{
lean_inc(v_val_1851_);
lean_dec(v_zone_x3f_1465_);
v___x_1853_ = lean_box(0);
v_isShared_1854_ = v_isSharedCheck_1861_;
goto v_resetjp_1852_;
}
v_resetjp_1852_:
{
lean_object* v_offset_1855_; lean_object* v_name_1856_; lean_object* v___x_1857_; lean_object* v___x_1859_; 
v_offset_1855_ = lean_ctor_get(v_val_1851_, 0);
lean_inc(v_offset_1855_);
v_name_1856_ = lean_ctor_get(v_val_1851_, 1);
lean_inc_ref(v_name_1856_);
lean_dec(v_val_1851_);
v___x_1857_ = l___private_Std_Time_Format_Basic_0__Std_Time_zoneLabel(v_name_1856_, v_offset_1855_);
lean_dec_ref(v_name_1856_);
if (v_isShared_1854_ == 0)
{
lean_ctor_set(v___x_1853_, 0, v___x_1857_);
v___x_1859_ = v___x_1853_;
goto v_reusejp_1858_;
}
else
{
lean_object* v_reuseFailAlloc_1860_; 
v_reuseFailAlloc_1860_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1860_, 0, v___x_1857_);
v___x_1859_ = v_reuseFailAlloc_1860_;
goto v_reusejp_1858_;
}
v_reusejp_1858_:
{
return v___x_1859_;
}
}
}
}
}
default: 
{
lean_dec(v_time_x3f_1464_);
lean_dec(v_date_x3f_1463_);
if (lean_obj_tag(v_zone_x3f_1465_) == 0)
{
lean_object* v___x_1862_; 
v___x_1862_ = lean_box(0);
return v___x_1862_;
}
else
{
lean_object* v_val_1863_; lean_object* v___x_1865_; uint8_t v_isShared_1866_; uint8_t v_isSharedCheck_1871_; 
v_val_1863_ = lean_ctor_get(v_zone_x3f_1465_, 0);
v_isSharedCheck_1871_ = !lean_is_exclusive(v_zone_x3f_1465_);
if (v_isSharedCheck_1871_ == 0)
{
v___x_1865_ = v_zone_x3f_1465_;
v_isShared_1866_ = v_isSharedCheck_1871_;
goto v_resetjp_1864_;
}
else
{
lean_inc(v_val_1863_);
lean_dec(v_zone_x3f_1465_);
v___x_1865_ = lean_box(0);
v_isShared_1866_ = v_isSharedCheck_1871_;
goto v_resetjp_1864_;
}
v_resetjp_1864_:
{
lean_object* v_offset_1867_; lean_object* v___x_1869_; 
v_offset_1867_ = lean_ctor_get(v_val_1863_, 0);
lean_inc(v_offset_1867_);
lean_dec(v_val_1863_);
if (v_isShared_1866_ == 0)
{
lean_ctor_set(v___x_1865_, 0, v_offset_1867_);
v___x_1869_ = v___x_1865_;
goto v_reusejp_1868_;
}
else
{
lean_object* v_reuseFailAlloc_1870_; 
v_reuseFailAlloc_1870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1870_, 0, v_offset_1867_);
v___x_1869_ = v_reuseFailAlloc_1870_;
goto v_reusejp_1868_;
}
v_reusejp_1868_:
{
return v___x_1869_;
}
}
}
}
}
v___jp_1467_:
{
if (lean_obj_tag(v_zone_x3f_1465_) == 0)
{
lean_object* v___x_1468_; 
v___x_1468_ = lean_box(0);
return v___x_1468_;
}
else
{
lean_object* v_val_1469_; lean_object* v___x_1471_; uint8_t v_isShared_1472_; uint8_t v_isSharedCheck_1479_; 
v_val_1469_ = lean_ctor_get(v_zone_x3f_1465_, 0);
v_isSharedCheck_1479_ = !lean_is_exclusive(v_zone_x3f_1465_);
if (v_isSharedCheck_1479_ == 0)
{
v___x_1471_ = v_zone_x3f_1465_;
v_isShared_1472_ = v_isSharedCheck_1479_;
goto v_resetjp_1470_;
}
else
{
lean_inc(v_val_1469_);
lean_dec(v_zone_x3f_1465_);
v___x_1471_ = lean_box(0);
v_isShared_1472_ = v_isSharedCheck_1479_;
goto v_resetjp_1470_;
}
v_resetjp_1470_:
{
lean_object* v_offset_1473_; lean_object* v_name_1474_; lean_object* v___x_1475_; lean_object* v___x_1477_; 
v_offset_1473_ = lean_ctor_get(v_val_1469_, 0);
lean_inc(v_offset_1473_);
v_name_1474_ = lean_ctor_get(v_val_1469_, 1);
lean_inc_ref(v_name_1474_);
lean_dec(v_val_1469_);
v___x_1475_ = l___private_Std_Time_Format_Basic_0__Std_Time_zoneLabel(v_name_1474_, v_offset_1473_);
lean_dec_ref(v_name_1474_);
if (v_isShared_1472_ == 0)
{
lean_ctor_set(v___x_1471_, 0, v___x_1475_);
v___x_1477_ = v___x_1471_;
goto v_reusejp_1476_;
}
else
{
lean_object* v_reuseFailAlloc_1478_; 
v_reuseFailAlloc_1478_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1478_, 0, v___x_1475_);
v___x_1477_ = v_reuseFailAlloc_1478_;
goto v_reusejp_1476_;
}
v_reusejp_1476_:
{
return v___x_1477_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___boxed(lean_object* v_dateformat_1872_, lean_object* v_date_x3f_1873_, lean_object* v_time_x3f_1874_, lean_object* v_zone_x3f_1875_, lean_object* v_modifier_1876_){
_start:
{
lean_object* v_res_1877_; 
v_res_1877_ = l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f(v_dateformat_1872_, v_date_x3f_1873_, v_time_x3f_1874_, v_zone_x3f_1875_, v_modifier_1876_);
lean_dec_ref(v_modifier_1876_);
lean_dec_ref(v_dateformat_1872_);
return v_res_1877_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols___redArg___lam__0(lean_object* v___x_1878_, lean_object* v___y_1879_){
_start:
{
lean_object* v___x_1880_; lean_object* v___x_1881_; 
v___x_1880_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1880_, 0, v___x_1878_);
v___x_1881_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1881_, 0, v___y_1879_);
lean_ctor_set(v___x_1881_, 1, v___x_1880_);
return v___x_1881_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols_spec__0___redArg___lam__0(lean_object* v___x_1882_, lean_object* v_b_1883_, lean_object* v___y_1884_){
_start:
{
lean_object* v_fst_1885_; lean_object* v_snd_1886_; lean_object* v___x_1887_; 
v_fst_1885_ = lean_ctor_get(v___x_1882_, 0);
lean_inc(v_fst_1885_);
v_snd_1886_ = lean_ctor_get(v___x_1882_, 1);
lean_inc(v_snd_1886_);
lean_dec_ref(v___x_1882_);
lean_inc_ref(v___y_1884_);
v___x_1887_ = lean_apply_1(v_b_1883_, v___y_1884_);
if (lean_obj_tag(v___x_1887_) == 0)
{
lean_dec(v_snd_1886_);
lean_dec(v_fst_1885_);
lean_dec_ref(v___y_1884_);
return v___x_1887_;
}
else
{
lean_object* v_pos_1888_; lean_object* v_snd_1889_; lean_object* v_snd_1890_; uint8_t v_decide_1891_; 
v_pos_1888_ = lean_ctor_get(v___x_1887_, 0);
lean_inc(v_pos_1888_);
v_snd_1889_ = lean_ctor_get(v___y_1884_, 1);
lean_inc(v_snd_1889_);
lean_dec_ref(v___y_1884_);
v_snd_1890_ = lean_ctor_get(v_pos_1888_, 1);
v_decide_1891_ = lean_nat_dec_eq(v_snd_1889_, v_snd_1890_);
lean_dec(v_snd_1889_);
if (v_decide_1891_ == 0)
{
lean_dec(v_pos_1888_);
lean_dec(v_snd_1886_);
lean_dec(v_fst_1885_);
return v___x_1887_;
}
else
{
lean_object* v___x_1892_; 
lean_dec_ref_known(v___x_1887_, 2);
v___x_1892_ = l_Std_Internal_Parsec_String_pstring(v_fst_1885_, v_pos_1888_);
if (lean_obj_tag(v___x_1892_) == 0)
{
lean_object* v_pos_1893_; lean_object* v___x_1895_; uint8_t v_isShared_1896_; uint8_t v_isSharedCheck_1900_; 
v_pos_1893_ = lean_ctor_get(v___x_1892_, 0);
v_isSharedCheck_1900_ = !lean_is_exclusive(v___x_1892_);
if (v_isSharedCheck_1900_ == 0)
{
lean_object* v_unused_1901_; 
v_unused_1901_ = lean_ctor_get(v___x_1892_, 1);
lean_dec(v_unused_1901_);
v___x_1895_ = v___x_1892_;
v_isShared_1896_ = v_isSharedCheck_1900_;
goto v_resetjp_1894_;
}
else
{
lean_inc(v_pos_1893_);
lean_dec(v___x_1892_);
v___x_1895_ = lean_box(0);
v_isShared_1896_ = v_isSharedCheck_1900_;
goto v_resetjp_1894_;
}
v_resetjp_1894_:
{
lean_object* v___x_1898_; 
if (v_isShared_1896_ == 0)
{
lean_ctor_set(v___x_1895_, 1, v_snd_1886_);
v___x_1898_ = v___x_1895_;
goto v_reusejp_1897_;
}
else
{
lean_object* v_reuseFailAlloc_1899_; 
v_reuseFailAlloc_1899_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1899_, 0, v_pos_1893_);
lean_ctor_set(v_reuseFailAlloc_1899_, 1, v_snd_1886_);
v___x_1898_ = v_reuseFailAlloc_1899_;
goto v_reusejp_1897_;
}
v_reusejp_1897_:
{
return v___x_1898_;
}
}
}
else
{
lean_object* v_pos_1902_; lean_object* v_err_1903_; lean_object* v___x_1905_; uint8_t v_isShared_1906_; uint8_t v_isSharedCheck_1910_; 
lean_dec(v_snd_1886_);
v_pos_1902_ = lean_ctor_get(v___x_1892_, 0);
v_err_1903_ = lean_ctor_get(v___x_1892_, 1);
v_isSharedCheck_1910_ = !lean_is_exclusive(v___x_1892_);
if (v_isSharedCheck_1910_ == 0)
{
v___x_1905_ = v___x_1892_;
v_isShared_1906_ = v_isSharedCheck_1910_;
goto v_resetjp_1904_;
}
else
{
lean_inc(v_err_1903_);
lean_inc(v_pos_1902_);
lean_dec(v___x_1892_);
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
v_reuseFailAlloc_1909_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1909_, 0, v_pos_1902_);
lean_ctor_set(v_reuseFailAlloc_1909_, 1, v_err_1903_);
v___x_1908_ = v_reuseFailAlloc_1909_;
goto v_reusejp_1907_;
}
v_reusejp_1907_:
{
return v___x_1908_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols_spec__0___redArg(lean_object* v_as_1911_, size_t v_i_1912_, size_t v_stop_1913_, lean_object* v_b_1914_, lean_object* v___y_1915_){
_start:
{
uint8_t v___x_1916_; 
v___x_1916_ = lean_usize_dec_eq(v_i_1912_, v_stop_1913_);
if (v___x_1916_ == 0)
{
lean_object* v___x_1917_; lean_object* v___f_1918_; size_t v___x_1919_; size_t v___x_1920_; 
v___x_1917_ = lean_array_uget_borrowed(v_as_1911_, v_i_1912_);
lean_inc(v___x_1917_);
v___f_1918_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols_spec__0___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1918_, 0, v___x_1917_);
lean_closure_set(v___f_1918_, 1, v_b_1914_);
v___x_1919_ = ((size_t)1ULL);
v___x_1920_ = lean_usize_add(v_i_1912_, v___x_1919_);
v_i_1912_ = v___x_1920_;
v_b_1914_ = v___f_1918_;
goto _start;
}
else
{
lean_object* v___x_1922_; 
v___x_1922_ = lean_apply_1(v_b_1914_, v___y_1915_);
return v___x_1922_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols_spec__0___redArg___boxed(lean_object* v_as_1923_, lean_object* v_i_1924_, lean_object* v_stop_1925_, lean_object* v_b_1926_, lean_object* v___y_1927_){
_start:
{
size_t v_i_boxed_1928_; size_t v_stop_boxed_1929_; lean_object* v_res_1930_; 
v_i_boxed_1928_ = lean_unbox_usize(v_i_1924_);
lean_dec(v_i_1924_);
v_stop_boxed_1929_ = lean_unbox_usize(v_stop_1925_);
lean_dec(v_stop_1925_);
v_res_1930_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols_spec__0___redArg(v_as_1923_, v_i_boxed_1928_, v_stop_boxed_1929_, v_b_1926_, v___y_1927_);
lean_dec_ref(v_as_1923_);
return v_res_1930_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols___redArg(lean_object* v_pairs_1936_, lean_object* v_a_1937_){
_start:
{
lean_object* v___x_1938_; lean_object* v___x_1939_; uint8_t v___x_1940_; 
v___x_1938_ = lean_unsigned_to_nat(0u);
v___x_1939_ = lean_array_get_size(v_pairs_1936_);
v___x_1940_ = lean_nat_dec_lt(v___x_1938_, v___x_1939_);
if (v___x_1940_ == 0)
{
lean_object* v___x_1941_; lean_object* v___x_1942_; 
v___x_1941_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols___redArg___closed__1));
v___x_1942_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1942_, 0, v_a_1937_);
lean_ctor_set(v___x_1942_, 1, v___x_1941_);
return v___x_1942_;
}
else
{
lean_object* v___f_1943_; size_t v___x_1944_; size_t v___x_1945_; lean_object* v___x_1946_; 
v___f_1943_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols___redArg___closed__2));
v___x_1944_ = ((size_t)0ULL);
v___x_1945_ = lean_usize_of_nat(v___x_1939_);
v___x_1946_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols_spec__0___redArg(v_pairs_1936_, v___x_1944_, v___x_1945_, v___f_1943_, v_a_1937_);
return v___x_1946_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols___redArg___boxed(lean_object* v_pairs_1947_, lean_object* v_a_1948_){
_start:
{
lean_object* v_res_1949_; 
v_res_1949_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols___redArg(v_pairs_1947_, v_a_1948_);
lean_dec_ref(v_pairs_1947_);
return v_res_1949_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols(lean_object* v_00_u03b1_1950_, lean_object* v_pairs_1951_, lean_object* v_a_1952_){
_start:
{
lean_object* v___x_1953_; 
v___x_1953_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols___redArg(v_pairs_1951_, v_a_1952_);
return v___x_1953_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols___boxed(lean_object* v_00_u03b1_1954_, lean_object* v_pairs_1955_, lean_object* v_a_1956_){
_start:
{
lean_object* v_res_1957_; 
v_res_1957_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols(v_00_u03b1_1954_, v_pairs_1955_, v_a_1956_);
lean_dec_ref(v_pairs_1955_);
return v_res_1957_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols_spec__0(lean_object* v_00_u03b1_1958_, lean_object* v_as_1959_, size_t v_i_1960_, size_t v_stop_1961_, lean_object* v_b_1962_, lean_object* v___y_1963_){
_start:
{
lean_object* v___x_1964_; 
v___x_1964_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols_spec__0___redArg(v_as_1959_, v_i_1960_, v_stop_1961_, v_b_1962_, v___y_1963_);
return v___x_1964_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols_spec__0___boxed(lean_object* v_00_u03b1_1965_, lean_object* v_as_1966_, lean_object* v_i_1967_, lean_object* v_stop_1968_, lean_object* v_b_1969_, lean_object* v___y_1970_){
_start:
{
size_t v_i_boxed_1971_; size_t v_stop_boxed_1972_; lean_object* v_res_1973_; 
v_i_boxed_1971_ = lean_unbox_usize(v_i_1967_);
lean_dec(v_i_1967_);
v_stop_boxed_1972_ = lean_unbox_usize(v_stop_1968_);
lean_dec(v_stop_1968_);
v_res_1973_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols_spec__0(v_00_u03b1_1965_, v_as_1966_, v_i_boxed_1971_, v_stop_boxed_1972_, v_b_1969_, v___y_1970_);
lean_dec_ref(v_as_1966_);
return v_res_1973_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseName_spec__0___redArg(size_t v_sz_1974_, size_t v_i_1975_, lean_object* v_bs_1976_){
_start:
{
uint8_t v___x_1977_; 
v___x_1977_ = lean_usize_dec_lt(v_i_1975_, v_sz_1974_);
if (v___x_1977_ == 0)
{
return v_bs_1976_;
}
else
{
lean_object* v_v_1978_; lean_object* v___x_1979_; lean_object* v_bs_x27_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; size_t v___x_1983_; size_t v___x_1984_; lean_object* v___x_1985_; 
v_v_1978_ = lean_array_uget(v_bs_1976_, v_i_1975_);
v___x_1979_ = lean_unsigned_to_nat(0u);
v_bs_x27_1980_ = lean_array_uset(v_bs_1976_, v_i_1975_, v___x_1979_);
v___x_1981_ = lean_usize_to_nat(v_i_1975_);
v___x_1982_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1982_, 0, v_v_1978_);
lean_ctor_set(v___x_1982_, 1, v___x_1981_);
v___x_1983_ = ((size_t)1ULL);
v___x_1984_ = lean_usize_add(v_i_1975_, v___x_1983_);
v___x_1985_ = lean_array_uset(v_bs_x27_1980_, v_i_1975_, v___x_1982_);
v_i_1975_ = v___x_1984_;
v_bs_1976_ = v___x_1985_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseName_spec__0___redArg___boxed(lean_object* v_sz_1987_, lean_object* v_i_1988_, lean_object* v_bs_1989_){
_start:
{
size_t v_sz_boxed_1990_; size_t v_i_boxed_1991_; lean_object* v_res_1992_; 
v_sz_boxed_1990_ = lean_unbox_usize(v_sz_1987_);
lean_dec(v_sz_1987_);
v_i_boxed_1991_ = lean_unbox_usize(v_i_1988_);
lean_dec(v_i_1988_);
v_res_1992_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseName_spec__0___redArg(v_sz_boxed_1990_, v_i_boxed_1991_, v_bs_1989_);
return v_res_1992_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseName(lean_object* v_n_1993_, lean_object* v_names_1994_, lean_object* v_a_1995_){
_start:
{
size_t v_sz_1996_; size_t v___x_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; 
v_sz_1996_ = lean_array_size(v_names_1994_);
v___x_1997_ = ((size_t)0ULL);
v___x_1998_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseName_spec__0___redArg(v_sz_1996_, v___x_1997_, v_names_1994_);
v___x_1999_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseFromSymbols___redArg(v___x_1998_, v_a_1995_);
lean_dec_ref(v___x_1998_);
return v___x_1999_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseName___boxed(lean_object* v_n_2000_, lean_object* v_names_2001_, lean_object* v_a_2002_){
_start:
{
lean_object* v_res_2003_; 
v_res_2003_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseName(v_n_2000_, v_names_2001_, v_a_2002_);
lean_dec(v_n_2000_);
return v_res_2003_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseName_spec__0(lean_object* v_n_2004_, lean_object* v_as_2005_, size_t v_sz_2006_, size_t v_i_2007_, lean_object* v_bs_2008_){
_start:
{
lean_object* v___x_2009_; 
v___x_2009_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseName_spec__0___redArg(v_sz_2006_, v_i_2007_, v_bs_2008_);
return v___x_2009_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseName_spec__0___boxed(lean_object* v_n_2010_, lean_object* v_as_2011_, lean_object* v_sz_2012_, lean_object* v_i_2013_, lean_object* v_bs_2014_){
_start:
{
size_t v_sz_boxed_2015_; size_t v_i_boxed_2016_; lean_object* v_res_2017_; 
v_sz_boxed_2015_ = lean_unbox_usize(v_sz_2012_);
lean_dec(v_sz_2012_);
v_i_boxed_2016_ = lean_unbox_usize(v_i_2013_);
lean_dec(v_i_2013_);
v_res_2017_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseName_spec__0(v_n_2010_, v_as_2011_, v_sz_boxed_2015_, v_i_boxed_2016_, v_bs_2014_);
lean_dec_ref(v_as_2011_);
lean_dec(v_n_2010_);
return v_res_2017_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_parseMonthShort(lean_object* v_symbols_2018_, lean_object* v_a_2019_){
_start:
{
lean_object* v_monthShort_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; 
v_monthShort_2020_ = lean_ctor_get(v_symbols_2018_, 1);
lean_inc_ref(v_monthShort_2020_);
lean_dec_ref(v_symbols_2018_);
v___x_2021_ = lean_unsigned_to_nat(12u);
v___x_2022_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseName(v___x_2021_, v_monthShort_2020_, v_a_2019_);
if (lean_obj_tag(v___x_2022_) == 0)
{
lean_object* v_pos_2023_; lean_object* v_res_2024_; lean_object* v___x_2026_; uint8_t v_isShared_2027_; uint8_t v_isSharedCheck_2032_; 
v_pos_2023_ = lean_ctor_get(v___x_2022_, 0);
v_res_2024_ = lean_ctor_get(v___x_2022_, 1);
v_isSharedCheck_2032_ = !lean_is_exclusive(v___x_2022_);
if (v_isSharedCheck_2032_ == 0)
{
v___x_2026_ = v___x_2022_;
v_isShared_2027_ = v_isSharedCheck_2032_;
goto v_resetjp_2025_;
}
else
{
lean_inc(v_res_2024_);
lean_inc(v_pos_2023_);
lean_dec(v___x_2022_);
v___x_2026_ = lean_box(0);
v_isShared_2027_ = v_isSharedCheck_2032_;
goto v_resetjp_2025_;
}
v_resetjp_2025_:
{
lean_object* v___x_2028_; lean_object* v___x_2030_; 
v___x_2028_ = l___private_Std_Time_Format_Basic_0__Std_Time_monthOfIndex(v_res_2024_);
if (v_isShared_2027_ == 0)
{
lean_ctor_set(v___x_2026_, 1, v___x_2028_);
v___x_2030_ = v___x_2026_;
goto v_reusejp_2029_;
}
else
{
lean_object* v_reuseFailAlloc_2031_; 
v_reuseFailAlloc_2031_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2031_, 0, v_pos_2023_);
lean_ctor_set(v_reuseFailAlloc_2031_, 1, v___x_2028_);
v___x_2030_ = v_reuseFailAlloc_2031_;
goto v_reusejp_2029_;
}
v_reusejp_2029_:
{
return v___x_2030_;
}
}
}
else
{
lean_object* v_pos_2033_; lean_object* v_err_2034_; lean_object* v___x_2036_; uint8_t v_isShared_2037_; uint8_t v_isSharedCheck_2041_; 
v_pos_2033_ = lean_ctor_get(v___x_2022_, 0);
v_err_2034_ = lean_ctor_get(v___x_2022_, 1);
v_isSharedCheck_2041_ = !lean_is_exclusive(v___x_2022_);
if (v_isSharedCheck_2041_ == 0)
{
v___x_2036_ = v___x_2022_;
v_isShared_2037_ = v_isSharedCheck_2041_;
goto v_resetjp_2035_;
}
else
{
lean_inc(v_err_2034_);
lean_inc(v_pos_2033_);
lean_dec(v___x_2022_);
v___x_2036_ = lean_box(0);
v_isShared_2037_ = v_isSharedCheck_2041_;
goto v_resetjp_2035_;
}
v_resetjp_2035_:
{
lean_object* v___x_2039_; 
if (v_isShared_2037_ == 0)
{
v___x_2039_ = v___x_2036_;
goto v_reusejp_2038_;
}
else
{
lean_object* v_reuseFailAlloc_2040_; 
v_reuseFailAlloc_2040_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2040_, 0, v_pos_2033_);
lean_ctor_set(v_reuseFailAlloc_2040_, 1, v_err_2034_);
v___x_2039_ = v_reuseFailAlloc_2040_;
goto v_reusejp_2038_;
}
v_reusejp_2038_:
{
return v___x_2039_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_exactlyChars_go(lean_object* v_parse_2042_, lean_object* v_size_2043_, lean_object* v_acc_2044_, lean_object* v_count_2045_, lean_object* v_a_2046_){
_start:
{
uint8_t v___x_2047_; 
v___x_2047_ = lean_nat_dec_le(v_size_2043_, v_count_2045_);
if (v___x_2047_ == 0)
{
lean_object* v___x_2048_; 
lean_inc_ref(v_parse_2042_);
v___x_2048_ = lean_apply_1(v_parse_2042_, v_a_2046_);
if (lean_obj_tag(v___x_2048_) == 0)
{
lean_object* v_pos_2049_; lean_object* v_res_2050_; uint32_t v___x_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; 
v_pos_2049_ = lean_ctor_get(v___x_2048_, 0);
lean_inc(v_pos_2049_);
v_res_2050_ = lean_ctor_get(v___x_2048_, 1);
lean_inc(v_res_2050_);
lean_dec_ref_known(v___x_2048_, 2);
v___x_2051_ = lean_unbox_uint32(v_res_2050_);
lean_dec(v_res_2050_);
v___x_2052_ = lean_string_push(v_acc_2044_, v___x_2051_);
v___x_2053_ = lean_unsigned_to_nat(1u);
v___x_2054_ = lean_nat_add(v_count_2045_, v___x_2053_);
lean_dec(v_count_2045_);
v_acc_2044_ = v___x_2052_;
v_count_2045_ = v___x_2054_;
v_a_2046_ = v_pos_2049_;
goto _start;
}
else
{
lean_object* v_pos_2056_; lean_object* v_err_2057_; lean_object* v___x_2059_; uint8_t v_isShared_2060_; uint8_t v_isSharedCheck_2064_; 
lean_dec(v_count_2045_);
lean_dec_ref(v_acc_2044_);
lean_dec_ref(v_parse_2042_);
v_pos_2056_ = lean_ctor_get(v___x_2048_, 0);
v_err_2057_ = lean_ctor_get(v___x_2048_, 1);
v_isSharedCheck_2064_ = !lean_is_exclusive(v___x_2048_);
if (v_isSharedCheck_2064_ == 0)
{
v___x_2059_ = v___x_2048_;
v_isShared_2060_ = v_isSharedCheck_2064_;
goto v_resetjp_2058_;
}
else
{
lean_inc(v_err_2057_);
lean_inc(v_pos_2056_);
lean_dec(v___x_2048_);
v___x_2059_ = lean_box(0);
v_isShared_2060_ = v_isSharedCheck_2064_;
goto v_resetjp_2058_;
}
v_resetjp_2058_:
{
lean_object* v___x_2062_; 
if (v_isShared_2060_ == 0)
{
v___x_2062_ = v___x_2059_;
goto v_reusejp_2061_;
}
else
{
lean_object* v_reuseFailAlloc_2063_; 
v_reuseFailAlloc_2063_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2063_, 0, v_pos_2056_);
lean_ctor_set(v_reuseFailAlloc_2063_, 1, v_err_2057_);
v___x_2062_ = v_reuseFailAlloc_2063_;
goto v_reusejp_2061_;
}
v_reusejp_2061_:
{
return v___x_2062_;
}
}
}
}
else
{
lean_object* v___x_2065_; 
lean_dec(v_count_2045_);
lean_dec_ref(v_parse_2042_);
v___x_2065_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2065_, 0, v_a_2046_);
lean_ctor_set(v___x_2065_, 1, v_acc_2044_);
return v___x_2065_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_exactlyChars_go___boxed(lean_object* v_parse_2066_, lean_object* v_size_2067_, lean_object* v_acc_2068_, lean_object* v_count_2069_, lean_object* v_a_2070_){
_start:
{
lean_object* v_res_2071_; 
v_res_2071_ = l___private_Std_Time_Format_Basic_0__Std_Time_exactlyChars_go(v_parse_2066_, v_size_2067_, v_acc_2068_, v_count_2069_, v_a_2070_);
lean_dec(v_size_2067_);
return v_res_2071_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_exactlyChars(lean_object* v_parse_2072_, lean_object* v_size_2073_, lean_object* v_a_2074_){
_start:
{
lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; 
v___x_2075_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___closed__2));
v___x_2076_ = lean_unsigned_to_nat(0u);
v___x_2077_ = l___private_Std_Time_Format_Basic_0__Std_Time_exactlyChars_go(v_parse_2072_, v_size_2073_, v___x_2075_, v___x_2076_, v_a_2074_);
return v___x_2077_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_exactlyChars___boxed(lean_object* v_parse_2078_, lean_object* v_size_2079_, lean_object* v_a_2080_){
_start:
{
lean_object* v_res_2081_; 
v_res_2081_ = l___private_Std_Time_Format_Basic_0__Std_Time_exactlyChars(v_parse_2078_, v_size_2079_, v_a_2080_);
lean_dec(v_size_2079_);
return v_res_2081_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseSigned(lean_object* v_parser_2082_, lean_object* v_a_2083_){
_start:
{
lean_object* v_pos_2085_; lean_object* v_res_2086_; lean_object* v___x_2118_; lean_object* v___x_2119_; 
v___x_2118_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__1));
lean_inc_ref(v_a_2083_);
v___x_2119_ = l_Std_Internal_Parsec_String_pstring(v___x_2118_, v_a_2083_);
if (lean_obj_tag(v___x_2119_) == 0)
{
lean_object* v_pos_2120_; lean_object* v_res_2121_; lean_object* v___x_2122_; 
lean_dec_ref(v_a_2083_);
v_pos_2120_ = lean_ctor_get(v___x_2119_, 0);
lean_inc(v_pos_2120_);
v_res_2121_ = lean_ctor_get(v___x_2119_, 1);
lean_inc(v_res_2121_);
lean_dec_ref_known(v___x_2119_, 2);
v___x_2122_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2122_, 0, v_res_2121_);
v_pos_2085_ = v_pos_2120_;
v_res_2086_ = v___x_2122_;
goto v___jp_2084_;
}
else
{
lean_object* v_pos_2123_; lean_object* v_err_2124_; lean_object* v___x_2126_; uint8_t v_isShared_2127_; uint8_t v_isSharedCheck_2135_; 
v_pos_2123_ = lean_ctor_get(v___x_2119_, 0);
v_err_2124_ = lean_ctor_get(v___x_2119_, 1);
v_isSharedCheck_2135_ = !lean_is_exclusive(v___x_2119_);
if (v_isSharedCheck_2135_ == 0)
{
v___x_2126_ = v___x_2119_;
v_isShared_2127_ = v_isSharedCheck_2135_;
goto v_resetjp_2125_;
}
else
{
lean_inc(v_err_2124_);
lean_inc(v_pos_2123_);
lean_dec(v___x_2119_);
v___x_2126_ = lean_box(0);
v_isShared_2127_ = v_isSharedCheck_2135_;
goto v_resetjp_2125_;
}
v_resetjp_2125_:
{
lean_object* v_snd_2128_; lean_object* v_snd_2129_; uint8_t v_decide_2130_; 
v_snd_2128_ = lean_ctor_get(v_a_2083_, 1);
lean_inc(v_snd_2128_);
lean_dec_ref(v_a_2083_);
v_snd_2129_ = lean_ctor_get(v_pos_2123_, 1);
v_decide_2130_ = lean_nat_dec_eq(v_snd_2128_, v_snd_2129_);
lean_dec(v_snd_2128_);
if (v_decide_2130_ == 0)
{
lean_object* v___x_2132_; 
lean_dec_ref(v_parser_2082_);
if (v_isShared_2127_ == 0)
{
v___x_2132_ = v___x_2126_;
goto v_reusejp_2131_;
}
else
{
lean_object* v_reuseFailAlloc_2133_; 
v_reuseFailAlloc_2133_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2133_, 0, v_pos_2123_);
lean_ctor_set(v_reuseFailAlloc_2133_, 1, v_err_2124_);
v___x_2132_ = v_reuseFailAlloc_2133_;
goto v_reusejp_2131_;
}
v_reusejp_2131_:
{
return v___x_2132_;
}
}
else
{
lean_object* v___x_2134_; 
lean_del_object(v___x_2126_);
lean_dec(v_err_2124_);
v___x_2134_ = lean_box(0);
v_pos_2085_ = v_pos_2123_;
v_res_2086_ = v___x_2134_;
goto v___jp_2084_;
}
}
}
v___jp_2084_:
{
lean_object* v___x_2087_; 
v___x_2087_ = lean_apply_1(v_parser_2082_, v_pos_2085_);
if (lean_obj_tag(v___x_2087_) == 0)
{
if (lean_obj_tag(v_res_2086_) == 0)
{
lean_object* v_pos_2088_; lean_object* v_res_2089_; lean_object* v___x_2091_; uint8_t v_isShared_2092_; uint8_t v_isSharedCheck_2097_; 
v_pos_2088_ = lean_ctor_get(v___x_2087_, 0);
v_res_2089_ = lean_ctor_get(v___x_2087_, 1);
v_isSharedCheck_2097_ = !lean_is_exclusive(v___x_2087_);
if (v_isSharedCheck_2097_ == 0)
{
v___x_2091_ = v___x_2087_;
v_isShared_2092_ = v_isSharedCheck_2097_;
goto v_resetjp_2090_;
}
else
{
lean_inc(v_res_2089_);
lean_inc(v_pos_2088_);
lean_dec(v___x_2087_);
v___x_2091_ = lean_box(0);
v_isShared_2092_ = v_isSharedCheck_2097_;
goto v_resetjp_2090_;
}
v_resetjp_2090_:
{
lean_object* v___x_2093_; lean_object* v___x_2095_; 
v___x_2093_ = lean_nat_to_int(v_res_2089_);
if (v_isShared_2092_ == 0)
{
lean_ctor_set(v___x_2091_, 1, v___x_2093_);
v___x_2095_ = v___x_2091_;
goto v_reusejp_2094_;
}
else
{
lean_object* v_reuseFailAlloc_2096_; 
v_reuseFailAlloc_2096_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2096_, 0, v_pos_2088_);
lean_ctor_set(v_reuseFailAlloc_2096_, 1, v___x_2093_);
v___x_2095_ = v_reuseFailAlloc_2096_;
goto v_reusejp_2094_;
}
v_reusejp_2094_:
{
return v___x_2095_;
}
}
}
else
{
lean_object* v_pos_2098_; lean_object* v_res_2099_; lean_object* v___x_2101_; uint8_t v_isShared_2102_; uint8_t v_isSharedCheck_2108_; 
lean_dec_ref_known(v_res_2086_, 1);
v_pos_2098_ = lean_ctor_get(v___x_2087_, 0);
v_res_2099_ = lean_ctor_get(v___x_2087_, 1);
v_isSharedCheck_2108_ = !lean_is_exclusive(v___x_2087_);
if (v_isSharedCheck_2108_ == 0)
{
v___x_2101_ = v___x_2087_;
v_isShared_2102_ = v_isSharedCheck_2108_;
goto v_resetjp_2100_;
}
else
{
lean_inc(v_res_2099_);
lean_inc(v_pos_2098_);
lean_dec(v___x_2087_);
v___x_2101_ = lean_box(0);
v_isShared_2102_ = v_isSharedCheck_2108_;
goto v_resetjp_2100_;
}
v_resetjp_2100_:
{
lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2106_; 
v___x_2103_ = lean_nat_to_int(v_res_2099_);
v___x_2104_ = lean_int_neg(v___x_2103_);
lean_dec(v___x_2103_);
if (v_isShared_2102_ == 0)
{
lean_ctor_set(v___x_2101_, 1, v___x_2104_);
v___x_2106_ = v___x_2101_;
goto v_reusejp_2105_;
}
else
{
lean_object* v_reuseFailAlloc_2107_; 
v_reuseFailAlloc_2107_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2107_, 0, v_pos_2098_);
lean_ctor_set(v_reuseFailAlloc_2107_, 1, v___x_2104_);
v___x_2106_ = v_reuseFailAlloc_2107_;
goto v_reusejp_2105_;
}
v_reusejp_2105_:
{
return v___x_2106_;
}
}
}
}
else
{
lean_object* v_pos_2109_; lean_object* v_err_2110_; lean_object* v___x_2112_; uint8_t v_isShared_2113_; uint8_t v_isSharedCheck_2117_; 
lean_dec(v_res_2086_);
v_pos_2109_ = lean_ctor_get(v___x_2087_, 0);
v_err_2110_ = lean_ctor_get(v___x_2087_, 1);
v_isSharedCheck_2117_ = !lean_is_exclusive(v___x_2087_);
if (v_isSharedCheck_2117_ == 0)
{
v___x_2112_ = v___x_2087_;
v_isShared_2113_ = v_isSharedCheck_2117_;
goto v_resetjp_2111_;
}
else
{
lean_inc(v_err_2110_);
lean_inc(v_pos_2109_);
lean_dec(v___x_2087_);
v___x_2112_ = lean_box(0);
v_isShared_2113_ = v_isSharedCheck_2117_;
goto v_resetjp_2111_;
}
v_resetjp_2111_:
{
lean_object* v___x_2115_; 
if (v_isShared_2113_ == 0)
{
v___x_2115_ = v___x_2112_;
goto v_reusejp_2114_;
}
else
{
lean_object* v_reuseFailAlloc_2116_; 
v_reuseFailAlloc_2116_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2116_, 0, v_pos_2109_);
lean_ctor_set(v_reuseFailAlloc_2116_, 1, v_err_2110_);
v___x_2115_ = v_reuseFailAlloc_2116_;
goto v_reusejp_2114_;
}
v_reusejp_2114_:
{
return v___x_2115_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseNum_go(lean_object* v_a_2136_, lean_object* v_a_2137_, lean_object* v_a_2138_){
_start:
{
lean_object* v_zero_2142_; uint8_t v_isZero_2143_; 
v_zero_2142_ = lean_unsigned_to_nat(0u);
v_isZero_2143_ = lean_nat_dec_eq(v_a_2136_, v_zero_2142_);
if (v_isZero_2143_ == 1)
{
lean_object* v___x_2144_; 
lean_dec(v_a_2136_);
v___x_2144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2144_, 0, v_a_2138_);
lean_ctor_set(v___x_2144_, 1, v_a_2137_);
return v___x_2144_;
}
else
{
lean_object* v_fst_2145_; lean_object* v_snd_2146_; lean_object* v___x_2147_; uint8_t v_decide_2148_; 
v_fst_2145_ = lean_ctor_get(v_a_2138_, 0);
v_snd_2146_ = lean_ctor_get(v_a_2138_, 1);
v___x_2147_ = lean_string_utf8_byte_size(v_fst_2145_);
v_decide_2148_ = lean_nat_dec_eq(v_snd_2146_, v___x_2147_);
if (v_decide_2148_ == 0)
{
uint32_t v_c_2149_; uint32_t v___x_2150_; uint8_t v___x_2151_; 
v_c_2149_ = lean_string_utf8_get_fast(v_fst_2145_, v_snd_2146_);
v___x_2150_ = 48;
v___x_2151_ = lean_uint32_dec_le(v___x_2150_, v_c_2149_);
if (v___x_2151_ == 0)
{
lean_dec(v_a_2137_);
lean_dec(v_a_2136_);
goto v___jp_2139_;
}
else
{
uint32_t v___x_2152_; uint8_t v___x_2153_; 
v___x_2152_ = 57;
v___x_2153_ = lean_uint32_dec_le(v_c_2149_, v___x_2152_);
if (v___x_2153_ == 0)
{
lean_dec(v_a_2137_);
lean_dec(v_a_2136_);
goto v___jp_2139_;
}
else
{
lean_object* v___x_2155_; uint8_t v_isShared_2156_; uint8_t v_isSharedCheck_2170_; 
lean_inc(v_snd_2146_);
lean_inc(v_fst_2145_);
v_isSharedCheck_2170_ = !lean_is_exclusive(v_a_2138_);
if (v_isSharedCheck_2170_ == 0)
{
lean_object* v_unused_2171_; lean_object* v_unused_2172_; 
v_unused_2171_ = lean_ctor_get(v_a_2138_, 1);
lean_dec(v_unused_2171_);
v_unused_2172_ = lean_ctor_get(v_a_2138_, 0);
lean_dec(v_unused_2172_);
v___x_2155_ = v_a_2138_;
v_isShared_2156_ = v_isSharedCheck_2170_;
goto v_resetjp_2154_;
}
else
{
lean_dec(v_a_2138_);
v___x_2155_ = lean_box(0);
v_isShared_2156_ = v_isSharedCheck_2170_;
goto v_resetjp_2154_;
}
v_resetjp_2154_:
{
lean_object* v_one_2157_; lean_object* v_n_2158_; lean_object* v___x_2159_; lean_object* v_it_x27_2161_; 
v_one_2157_ = lean_unsigned_to_nat(1u);
v_n_2158_ = lean_nat_sub(v_a_2136_, v_one_2157_);
lean_dec(v_a_2136_);
v___x_2159_ = lean_string_utf8_next_fast(v_fst_2145_, v_snd_2146_);
lean_dec(v_snd_2146_);
if (v_isShared_2156_ == 0)
{
lean_ctor_set(v___x_2155_, 1, v___x_2159_);
v_it_x27_2161_ = v___x_2155_;
goto v_reusejp_2160_;
}
else
{
lean_object* v_reuseFailAlloc_2169_; 
v_reuseFailAlloc_2169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2169_, 0, v_fst_2145_);
lean_ctor_set(v_reuseFailAlloc_2169_, 1, v___x_2159_);
v_it_x27_2161_ = v_reuseFailAlloc_2169_;
goto v_reusejp_2160_;
}
v_reusejp_2160_:
{
lean_object* v___x_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; 
v___x_2162_ = lean_unsigned_to_nat(10u);
v___x_2163_ = lean_nat_mul(v___x_2162_, v_a_2137_);
lean_dec(v_a_2137_);
v___x_2164_ = lean_uint32_to_nat(v_c_2149_);
v___x_2165_ = lean_unsigned_to_nat(48u);
v___x_2166_ = lean_nat_sub(v___x_2164_, v___x_2165_);
lean_dec(v___x_2164_);
v___x_2167_ = lean_nat_add(v___x_2163_, v___x_2166_);
lean_dec(v___x_2166_);
lean_dec(v___x_2163_);
v_a_2136_ = v_n_2158_;
v_a_2137_ = v___x_2167_;
v_a_2138_ = v_it_x27_2161_;
goto _start;
}
}
}
}
}
else
{
lean_object* v___x_2173_; lean_object* v___x_2174_; 
lean_dec(v_a_2137_);
lean_dec(v_a_2136_);
v___x_2173_ = lean_box(0);
v___x_2174_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2174_, 0, v_a_2138_);
lean_ctor_set(v___x_2174_, 1, v___x_2173_);
return v___x_2174_;
}
}
v___jp_2139_:
{
lean_object* v___x_2140_; lean_object* v___x_2141_; 
v___x_2140_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0_spec__0___closed__1));
v___x_2141_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2141_, 0, v_a_2138_);
lean_ctor_set(v___x_2141_, 1, v___x_2140_);
return v___x_2141_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseNum(lean_object* v_size_2175_, lean_object* v_a_2176_){
_start:
{
lean_object* v___x_2177_; lean_object* v___x_2178_; 
v___x_2177_ = lean_unsigned_to_nat(0u);
v___x_2178_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNum_go(v_size_2175_, v___x_2177_, v_a_2176_);
return v___x_2178_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseAtLeastNum___lam__0(lean_object* v___y_2179_){
_start:
{
lean_object* v_fst_2183_; lean_object* v_snd_2184_; lean_object* v___x_2185_; uint8_t v_decide_2186_; 
v_fst_2183_ = lean_ctor_get(v___y_2179_, 0);
v_snd_2184_ = lean_ctor_get(v___y_2179_, 1);
v___x_2185_ = lean_string_utf8_byte_size(v_fst_2183_);
v_decide_2186_ = lean_nat_dec_eq(v_snd_2184_, v___x_2185_);
if (v_decide_2186_ == 0)
{
uint32_t v_c_2187_; lean_object* v___x_2188_; lean_object* v_it_x27_2189_; lean_object* v___x_2190_; lean_object* v___x_2191_; uint32_t v___x_2192_; uint8_t v___x_2193_; 
v_c_2187_ = lean_string_utf8_get_fast(v_fst_2183_, v_snd_2184_);
v___x_2188_ = lean_string_utf8_next_fast(v_fst_2183_, v_snd_2184_);
lean_inc(v_fst_2183_);
v_it_x27_2189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_2189_, 0, v_fst_2183_);
lean_ctor_set(v_it_x27_2189_, 1, v___x_2188_);
v___x_2190_ = lean_box_uint32(v_c_2187_);
v___x_2191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2191_, 0, v_it_x27_2189_);
lean_ctor_set(v___x_2191_, 1, v___x_2190_);
v___x_2192_ = 48;
v___x_2193_ = lean_uint32_dec_le(v___x_2192_, v_c_2187_);
if (v___x_2193_ == 0)
{
lean_dec_ref_known(v___x_2191_, 2);
goto v___jp_2180_;
}
else
{
uint32_t v___x_2194_; uint8_t v___x_2195_; 
v___x_2194_ = 57;
v___x_2195_ = lean_uint32_dec_le(v_c_2187_, v___x_2194_);
if (v___x_2195_ == 0)
{
lean_dec_ref_known(v___x_2191_, 2);
goto v___jp_2180_;
}
else
{
lean_dec_ref(v___y_2179_);
return v___x_2191_;
}
}
}
else
{
lean_object* v___x_2196_; lean_object* v___x_2197_; 
v___x_2196_ = lean_box(0);
v___x_2197_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2197_, 0, v___y_2179_);
lean_ctor_set(v___x_2197_, 1, v___x_2196_);
return v___x_2197_;
}
v___jp_2180_:
{
lean_object* v___x_2181_; lean_object* v___x_2182_; 
v___x_2181_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0_spec__0___closed__1));
v___x_2182_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2182_, 0, v___y_2179_);
lean_ctor_set(v___x_2182_, 1, v___x_2181_);
return v___x_2182_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseAtLeastNum_spec__0(lean_object* v_acc_2198_, lean_object* v_a_2199_){
_start:
{
lean_object* v_fst_2200_; lean_object* v_snd_2201_; lean_object* v_pos_2203_; lean_object* v_snd_2204_; lean_object* v_err_2205_; lean_object* v___x_2211_; uint8_t v_decide_2212_; 
v_fst_2200_ = lean_ctor_get(v_a_2199_, 0);
v_snd_2201_ = lean_ctor_get(v_a_2199_, 1);
lean_inc(v_snd_2201_);
v___x_2211_ = lean_string_utf8_byte_size(v_fst_2200_);
v_decide_2212_ = lean_nat_dec_eq(v_snd_2201_, v___x_2211_);
if (v_decide_2212_ == 0)
{
uint32_t v_c_2213_; uint32_t v___x_2214_; uint8_t v___x_2215_; 
v_c_2213_ = lean_string_utf8_get_fast(v_fst_2200_, v_snd_2201_);
v___x_2214_ = 48;
v___x_2215_ = lean_uint32_dec_le(v___x_2214_, v_c_2213_);
if (v___x_2215_ == 0)
{
goto v___jp_2209_;
}
else
{
uint32_t v___x_2216_; uint8_t v___x_2217_; 
v___x_2216_ = 57;
v___x_2217_ = lean_uint32_dec_le(v_c_2213_, v___x_2216_);
if (v___x_2217_ == 0)
{
goto v___jp_2209_;
}
else
{
lean_object* v___x_2219_; uint8_t v_isShared_2220_; uint8_t v_isSharedCheck_2227_; 
lean_inc(v_fst_2200_);
v_isSharedCheck_2227_ = !lean_is_exclusive(v_a_2199_);
if (v_isSharedCheck_2227_ == 0)
{
lean_object* v_unused_2228_; lean_object* v_unused_2229_; 
v_unused_2228_ = lean_ctor_get(v_a_2199_, 1);
lean_dec(v_unused_2228_);
v_unused_2229_ = lean_ctor_get(v_a_2199_, 0);
lean_dec(v_unused_2229_);
v___x_2219_ = v_a_2199_;
v_isShared_2220_ = v_isSharedCheck_2227_;
goto v_resetjp_2218_;
}
else
{
lean_dec(v_a_2199_);
v___x_2219_ = lean_box(0);
v_isShared_2220_ = v_isSharedCheck_2227_;
goto v_resetjp_2218_;
}
v_resetjp_2218_:
{
lean_object* v___x_2221_; lean_object* v_it_x27_2223_; 
v___x_2221_ = lean_string_utf8_next_fast(v_fst_2200_, v_snd_2201_);
lean_dec(v_snd_2201_);
if (v_isShared_2220_ == 0)
{
lean_ctor_set(v___x_2219_, 1, v___x_2221_);
v_it_x27_2223_ = v___x_2219_;
goto v_reusejp_2222_;
}
else
{
lean_object* v_reuseFailAlloc_2226_; 
v_reuseFailAlloc_2226_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2226_, 0, v_fst_2200_);
lean_ctor_set(v_reuseFailAlloc_2226_, 1, v___x_2221_);
v_it_x27_2223_ = v_reuseFailAlloc_2226_;
goto v_reusejp_2222_;
}
v_reusejp_2222_:
{
lean_object* v___x_2224_; 
v___x_2224_ = lean_string_push(v_acc_2198_, v_c_2213_);
v_acc_2198_ = v___x_2224_;
v_a_2199_ = v_it_x27_2223_;
goto _start;
}
}
}
}
}
else
{
lean_object* v___x_2230_; 
v___x_2230_ = lean_box(0);
lean_inc(v_snd_2201_);
v_pos_2203_ = v_a_2199_;
v_snd_2204_ = v_snd_2201_;
v_err_2205_ = v___x_2230_;
goto v___jp_2202_;
}
v___jp_2202_:
{
uint8_t v_decide_2206_; 
v_decide_2206_ = lean_nat_dec_eq(v_snd_2201_, v_snd_2204_);
lean_dec(v_snd_2204_);
lean_dec(v_snd_2201_);
if (v_decide_2206_ == 0)
{
lean_object* v___x_2207_; 
lean_dec_ref(v_acc_2198_);
lean_inc(v_err_2205_);
v___x_2207_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2207_, 0, v_pos_2203_);
lean_ctor_set(v___x_2207_, 1, v_err_2205_);
return v___x_2207_;
}
else
{
lean_object* v___x_2208_; 
v___x_2208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2208_, 0, v_pos_2203_);
lean_ctor_set(v___x_2208_, 1, v_acc_2198_);
return v___x_2208_;
}
}
v___jp_2209_:
{
lean_object* v___x_2210_; 
v___x_2210_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0_spec__0___closed__1));
lean_inc(v_snd_2201_);
v_pos_2203_ = v_a_2199_;
v_snd_2204_ = v_snd_2201_;
v_err_2205_ = v___x_2210_;
goto v___jp_2202_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseAtLeastNum(lean_object* v_size_2232_, lean_object* v_a_2233_){
_start:
{
lean_object* v___f_2234_; lean_object* v___x_2235_; 
v___f_2234_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseAtLeastNum___closed__0));
v___x_2235_ = l___private_Std_Time_Format_Basic_0__Std_Time_exactlyChars(v___f_2234_, v_size_2232_, v_a_2233_);
if (lean_obj_tag(v___x_2235_) == 0)
{
lean_object* v_pos_2236_; lean_object* v_res_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; 
v_pos_2236_ = lean_ctor_get(v___x_2235_, 0);
lean_inc(v_pos_2236_);
v_res_2237_ = lean_ctor_get(v___x_2235_, 1);
lean_inc(v_res_2237_);
lean_dec_ref_known(v___x_2235_, 2);
v___x_2238_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___closed__2));
v___x_2239_ = l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseAtLeastNum_spec__0(v___x_2238_, v_pos_2236_);
if (lean_obj_tag(v___x_2239_) == 0)
{
lean_object* v_pos_2240_; lean_object* v_res_2241_; lean_object* v___x_2243_; uint8_t v_isShared_2244_; uint8_t v_isSharedCheck_2253_; 
v_pos_2240_ = lean_ctor_get(v___x_2239_, 0);
v_res_2241_ = lean_ctor_get(v___x_2239_, 1);
v_isSharedCheck_2253_ = !lean_is_exclusive(v___x_2239_);
if (v_isSharedCheck_2253_ == 0)
{
v___x_2243_ = v___x_2239_;
v_isShared_2244_ = v_isSharedCheck_2253_;
goto v_resetjp_2242_;
}
else
{
lean_inc(v_res_2241_);
lean_inc(v_pos_2240_);
lean_dec(v___x_2239_);
v___x_2243_ = lean_box(0);
v_isShared_2244_ = v_isSharedCheck_2253_;
goto v_resetjp_2242_;
}
v_resetjp_2242_:
{
lean_object* v___x_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; lean_object* v___x_2251_; 
v___x_2245_ = lean_string_append(v_res_2237_, v_res_2241_);
lean_dec(v_res_2241_);
v___x_2246_ = lean_unsigned_to_nat(0u);
v___x_2247_ = lean_string_utf8_byte_size(v___x_2245_);
v___x_2248_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2248_, 0, v___x_2245_);
lean_ctor_set(v___x_2248_, 1, v___x_2246_);
lean_ctor_set(v___x_2248_, 2, v___x_2247_);
v___x_2249_ = l_String_Slice_toNatImpl_x21(v___x_2248_);
if (v_isShared_2244_ == 0)
{
lean_ctor_set(v___x_2243_, 1, v___x_2249_);
v___x_2251_ = v___x_2243_;
goto v_reusejp_2250_;
}
else
{
lean_object* v_reuseFailAlloc_2252_; 
v_reuseFailAlloc_2252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2252_, 0, v_pos_2240_);
lean_ctor_set(v_reuseFailAlloc_2252_, 1, v___x_2249_);
v___x_2251_ = v_reuseFailAlloc_2252_;
goto v_reusejp_2250_;
}
v_reusejp_2250_:
{
return v___x_2251_;
}
}
}
else
{
lean_object* v_pos_2254_; lean_object* v_err_2255_; lean_object* v___x_2257_; uint8_t v_isShared_2258_; uint8_t v_isSharedCheck_2262_; 
lean_dec(v_res_2237_);
v_pos_2254_ = lean_ctor_get(v___x_2239_, 0);
v_err_2255_ = lean_ctor_get(v___x_2239_, 1);
v_isSharedCheck_2262_ = !lean_is_exclusive(v___x_2239_);
if (v_isSharedCheck_2262_ == 0)
{
v___x_2257_ = v___x_2239_;
v_isShared_2258_ = v_isSharedCheck_2262_;
goto v_resetjp_2256_;
}
else
{
lean_inc(v_err_2255_);
lean_inc(v_pos_2254_);
lean_dec(v___x_2239_);
v___x_2257_ = lean_box(0);
v_isShared_2258_ = v_isSharedCheck_2262_;
goto v_resetjp_2256_;
}
v_resetjp_2256_:
{
lean_object* v___x_2260_; 
if (v_isShared_2258_ == 0)
{
v___x_2260_ = v___x_2257_;
goto v_reusejp_2259_;
}
else
{
lean_object* v_reuseFailAlloc_2261_; 
v_reuseFailAlloc_2261_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2261_, 0, v_pos_2254_);
lean_ctor_set(v_reuseFailAlloc_2261_, 1, v_err_2255_);
v___x_2260_ = v_reuseFailAlloc_2261_;
goto v_reusejp_2259_;
}
v_reusejp_2259_:
{
return v___x_2260_;
}
}
}
}
else
{
lean_object* v_pos_2263_; lean_object* v_err_2264_; lean_object* v___x_2266_; uint8_t v_isShared_2267_; uint8_t v_isSharedCheck_2271_; 
v_pos_2263_ = lean_ctor_get(v___x_2235_, 0);
v_err_2264_ = lean_ctor_get(v___x_2235_, 1);
v_isSharedCheck_2271_ = !lean_is_exclusive(v___x_2235_);
if (v_isSharedCheck_2271_ == 0)
{
v___x_2266_ = v___x_2235_;
v_isShared_2267_ = v_isSharedCheck_2271_;
goto v_resetjp_2265_;
}
else
{
lean_inc(v_err_2264_);
lean_inc(v_pos_2263_);
lean_dec(v___x_2235_);
v___x_2266_ = lean_box(0);
v_isShared_2267_ = v_isSharedCheck_2271_;
goto v_resetjp_2265_;
}
v_resetjp_2265_:
{
lean_object* v___x_2269_; 
if (v_isShared_2267_ == 0)
{
v___x_2269_ = v___x_2266_;
goto v_reusejp_2268_;
}
else
{
lean_object* v_reuseFailAlloc_2270_; 
v_reuseFailAlloc_2270_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2270_, 0, v_pos_2263_);
lean_ctor_set(v_reuseFailAlloc_2270_, 1, v_err_2264_);
v___x_2269_ = v_reuseFailAlloc_2270_;
goto v_reusejp_2268_;
}
v_reusejp_2268_:
{
return v___x_2269_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseAtLeastNum___boxed(lean_object* v_size_2272_, lean_object* v_a_2273_){
_start:
{
lean_object* v_res_2274_; 
v_res_2274_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseAtLeastNum(v_size_2272_, v_a_2273_);
lean_dec(v_size_2272_);
return v_res_2274_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFlexibleNum(lean_object* v_size_2275_, lean_object* v_a_2276_){
_start:
{
lean_object* v___x_2277_; uint8_t v___x_2278_; 
v___x_2277_ = lean_unsigned_to_nat(1u);
v___x_2278_ = lean_nat_dec_eq(v_size_2275_, v___x_2277_);
if (v___x_2278_ == 0)
{
lean_object* v___x_2279_; 
v___x_2279_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNum(v_size_2275_, v_a_2276_);
return v___x_2279_;
}
else
{
lean_object* v___x_2280_; 
lean_dec(v_size_2275_);
v___x_2280_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseAtLeastNum(v___x_2277_, v_a_2276_);
return v___x_2280_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_digitRunLength(lean_object* v_it_2281_){
_start:
{
lean_object* v___x_2282_; lean_object* v___x_2283_; 
v___x_2282_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___closed__2));
lean_inc_ref(v_it_2281_);
v___x_2283_ = l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseAtLeastNum_spec__0(v___x_2282_, v_it_2281_);
if (lean_obj_tag(v___x_2283_) == 0)
{
lean_object* v_res_2284_; lean_object* v___x_2286_; uint8_t v_isShared_2287_; uint8_t v_isSharedCheck_2292_; 
v_res_2284_ = lean_ctor_get(v___x_2283_, 1);
v_isSharedCheck_2292_ = !lean_is_exclusive(v___x_2283_);
if (v_isSharedCheck_2292_ == 0)
{
lean_object* v_unused_2293_; 
v_unused_2293_ = lean_ctor_get(v___x_2283_, 0);
lean_dec(v_unused_2293_);
v___x_2286_ = v___x_2283_;
v_isShared_2287_ = v_isSharedCheck_2292_;
goto v_resetjp_2285_;
}
else
{
lean_inc(v_res_2284_);
lean_dec(v___x_2283_);
v___x_2286_ = lean_box(0);
v_isShared_2287_ = v_isSharedCheck_2292_;
goto v_resetjp_2285_;
}
v_resetjp_2285_:
{
lean_object* v___x_2288_; lean_object* v___x_2290_; 
v___x_2288_ = lean_string_length(v_res_2284_);
lean_dec(v_res_2284_);
if (v_isShared_2287_ == 0)
{
lean_ctor_set(v___x_2286_, 1, v___x_2288_);
lean_ctor_set(v___x_2286_, 0, v_it_2281_);
v___x_2290_ = v___x_2286_;
goto v_reusejp_2289_;
}
else
{
lean_object* v_reuseFailAlloc_2291_; 
v_reuseFailAlloc_2291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2291_, 0, v_it_2281_);
lean_ctor_set(v_reuseFailAlloc_2291_, 1, v___x_2288_);
v___x_2290_ = v_reuseFailAlloc_2291_;
goto v_reusejp_2289_;
}
v_reusejp_2289_:
{
return v___x_2290_;
}
}
}
else
{
lean_object* v_err_2294_; lean_object* v___x_2296_; uint8_t v_isShared_2297_; uint8_t v_isSharedCheck_2301_; 
v_err_2294_ = lean_ctor_get(v___x_2283_, 1);
v_isSharedCheck_2301_ = !lean_is_exclusive(v___x_2283_);
if (v_isSharedCheck_2301_ == 0)
{
lean_object* v_unused_2302_; 
v_unused_2302_ = lean_ctor_get(v___x_2283_, 0);
lean_dec(v_unused_2302_);
v___x_2296_ = v___x_2283_;
v_isShared_2297_ = v_isSharedCheck_2301_;
goto v_resetjp_2295_;
}
else
{
lean_inc(v_err_2294_);
lean_dec(v___x_2283_);
v___x_2296_ = lean_box(0);
v_isShared_2297_ = v_isSharedCheck_2301_;
goto v_resetjp_2295_;
}
v_resetjp_2295_:
{
lean_object* v___x_2299_; 
if (v_isShared_2297_ == 0)
{
lean_ctor_set(v___x_2296_, 0, v_it_2281_);
v___x_2299_ = v___x_2296_;
goto v_reusejp_2298_;
}
else
{
lean_object* v_reuseFailAlloc_2300_; 
v_reuseFailAlloc_2300_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2300_, 0, v_it_2281_);
lean_ctor_set(v_reuseFailAlloc_2300_, 1, v_err_2294_);
v___x_2299_ = v_reuseFailAlloc_2300_;
goto v_reusejp_2298_;
}
v_reusejp_2298_:
{
return v___x_2299_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseVarWidthNum(lean_object* v_width_2303_, lean_object* v_reserve_2304_, lean_object* v_a_2305_){
_start:
{
if (lean_obj_tag(v_reserve_2304_) == 0)
{
lean_object* v___x_2306_; 
v___x_2306_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseFlexibleNum(v_width_2303_, v_a_2305_);
return v___x_2306_;
}
else
{
lean_object* v_val_2307_; lean_object* v___x_2308_; 
v_val_2307_ = lean_ctor_get(v_reserve_2304_, 0);
v___x_2308_ = l___private_Std_Time_Format_Basic_0__Std_Time_digitRunLength(v_a_2305_);
if (lean_obj_tag(v___x_2308_) == 0)
{
lean_object* v_pos_2309_; lean_object* v_res_2310_; lean_object* v___x_2311_; uint8_t v___x_2312_; 
v_pos_2309_ = lean_ctor_get(v___x_2308_, 0);
lean_inc(v_pos_2309_);
v_res_2310_ = lean_ctor_get(v___x_2308_, 1);
lean_inc(v_res_2310_);
lean_dec_ref_known(v___x_2308_, 2);
v___x_2311_ = lean_nat_sub(v_res_2310_, v_val_2307_);
lean_dec(v_res_2310_);
v___x_2312_ = lean_nat_dec_le(v_width_2303_, v___x_2311_);
if (v___x_2312_ == 0)
{
lean_object* v___x_2313_; 
lean_dec(v___x_2311_);
v___x_2313_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNum(v_width_2303_, v_pos_2309_);
return v___x_2313_;
}
else
{
lean_object* v___x_2314_; 
lean_dec(v_width_2303_);
v___x_2314_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNum(v___x_2311_, v_pos_2309_);
return v___x_2314_;
}
}
else
{
lean_dec(v_width_2303_);
return v___x_2308_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseVarWidthNum___boxed(lean_object* v_width_2315_, lean_object* v_reserve_2316_, lean_object* v_a_2317_){
_start:
{
lean_object* v_res_2318_; 
v_res_2318_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseVarWidthNum(v_width_2315_, v_reserve_2316_, v_a_2317_);
lean_dec(v_reserve_2316_);
return v_res_2318_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear(uint8_t v_negative_2328_, lean_object* v_reserve_2329_, lean_object* v_a_2330_){
_start:
{
lean_object* v___y_2332_; lean_object* v___y_2333_; lean_object* v___y_2334_; lean_object* v_pos_2339_; lean_object* v_val_2340_; lean_object* v_fst_2354_; lean_object* v_snd_2355_; lean_object* v_pos_2357_; lean_object* v_snd_2358_; lean_object* v_err_2359_; lean_object* v_pos_2377_; lean_object* v_fst_2378_; lean_object* v_snd_2379_; lean_object* v_err_2380_; lean_object* v___x_2393_; uint8_t v_decide_2394_; 
v_fst_2354_ = lean_ctor_get(v_a_2330_, 0);
lean_inc(v_fst_2354_);
v_snd_2355_ = lean_ctor_get(v_a_2330_, 1);
lean_inc(v_snd_2355_);
v___x_2393_ = lean_string_utf8_byte_size(v_fst_2354_);
v_decide_2394_ = lean_nat_dec_eq(v_snd_2355_, v___x_2393_);
if (v_decide_2394_ == 0)
{
uint32_t v___x_2395_; uint32_t v_c_2396_; uint8_t v___x_2397_; 
v___x_2395_ = 43;
v_c_2396_ = lean_string_utf8_get_fast(v_fst_2354_, v_snd_2355_);
v___x_2397_ = lean_uint32_dec_eq(v_c_2396_, v___x_2395_);
if (v___x_2397_ == 0)
{
lean_object* v___x_2398_; 
v___x_2398_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___closed__5));
lean_inc(v_snd_2355_);
v_pos_2377_ = v_a_2330_;
v_fst_2378_ = v_fst_2354_;
v_snd_2379_ = v_snd_2355_;
v_err_2380_ = v___x_2398_;
goto v___jp_2376_;
}
else
{
lean_object* v___x_2400_; uint8_t v_isShared_2401_; uint8_t v_isSharedCheck_2407_; 
v_isSharedCheck_2407_ = !lean_is_exclusive(v_a_2330_);
if (v_isSharedCheck_2407_ == 0)
{
lean_object* v_unused_2408_; lean_object* v_unused_2409_; 
v_unused_2408_ = lean_ctor_get(v_a_2330_, 1);
lean_dec(v_unused_2408_);
v_unused_2409_ = lean_ctor_get(v_a_2330_, 0);
lean_dec(v_unused_2409_);
v___x_2400_ = v_a_2330_;
v_isShared_2401_ = v_isSharedCheck_2407_;
goto v_resetjp_2399_;
}
else
{
lean_dec(v_a_2330_);
v___x_2400_ = lean_box(0);
v_isShared_2401_ = v_isSharedCheck_2407_;
goto v_resetjp_2399_;
}
v_resetjp_2399_:
{
lean_object* v___x_2402_; lean_object* v_it_x27_2404_; 
v___x_2402_ = lean_string_utf8_next_fast(v_fst_2354_, v_snd_2355_);
lean_dec(v_snd_2355_);
if (v_isShared_2401_ == 0)
{
lean_ctor_set(v___x_2400_, 1, v___x_2402_);
v_it_x27_2404_ = v___x_2400_;
goto v_reusejp_2403_;
}
else
{
lean_object* v_reuseFailAlloc_2406_; 
v_reuseFailAlloc_2406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2406_, 0, v_fst_2354_);
lean_ctor_set(v_reuseFailAlloc_2406_, 1, v___x_2402_);
v_it_x27_2404_ = v_reuseFailAlloc_2406_;
goto v_reusejp_2403_;
}
v_reusejp_2403_:
{
lean_object* v___x_2405_; 
v___x_2405_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v_pos_2339_ = v_it_x27_2404_;
v_val_2340_ = v___x_2405_;
goto v___jp_2338_;
}
}
}
}
else
{
lean_object* v___x_2410_; 
v___x_2410_ = lean_box(0);
lean_inc(v_snd_2355_);
v_pos_2377_ = v_a_2330_;
v_fst_2378_ = v_fst_2354_;
v_snd_2379_ = v_snd_2355_;
v_err_2380_ = v___x_2410_;
goto v___jp_2376_;
}
v___jp_2331_:
{
lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; 
v___x_2335_ = lean_nat_to_int(v___y_2332_);
v___x_2336_ = lean_int_mul(v___y_2334_, v___x_2335_);
lean_dec(v___x_2335_);
v___x_2337_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2337_, 0, v___y_2333_);
lean_ctor_set(v___x_2337_, 1, v___x_2336_);
return v___x_2337_;
}
v___jp_2338_:
{
lean_object* v___x_2341_; lean_object* v___x_2342_; 
v___x_2341_ = lean_unsigned_to_nat(4u);
v___x_2342_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseVarWidthNum(v___x_2341_, v_reserve_2329_, v_pos_2339_);
if (lean_obj_tag(v___x_2342_) == 0)
{
lean_object* v_pos_2343_; lean_object* v_res_2344_; 
v_pos_2343_ = lean_ctor_get(v___x_2342_, 0);
lean_inc(v_pos_2343_);
v_res_2344_ = lean_ctor_get(v___x_2342_, 1);
lean_inc(v_res_2344_);
lean_dec_ref_known(v___x_2342_, 2);
v___y_2332_ = v_res_2344_;
v___y_2333_ = v_pos_2343_;
v___y_2334_ = v_val_2340_;
goto v___jp_2331_;
}
else
{
lean_object* v_pos_2345_; lean_object* v_err_2346_; lean_object* v___x_2348_; uint8_t v_isShared_2349_; uint8_t v_isSharedCheck_2353_; 
v_pos_2345_ = lean_ctor_get(v___x_2342_, 0);
v_err_2346_ = lean_ctor_get(v___x_2342_, 1);
v_isSharedCheck_2353_ = !lean_is_exclusive(v___x_2342_);
if (v_isSharedCheck_2353_ == 0)
{
v___x_2348_ = v___x_2342_;
v_isShared_2349_ = v_isSharedCheck_2353_;
goto v_resetjp_2347_;
}
else
{
lean_inc(v_err_2346_);
lean_inc(v_pos_2345_);
lean_dec(v___x_2342_);
v___x_2348_ = lean_box(0);
v_isShared_2349_ = v_isSharedCheck_2353_;
goto v_resetjp_2347_;
}
v_resetjp_2347_:
{
lean_object* v___x_2351_; 
if (v_isShared_2349_ == 0)
{
v___x_2351_ = v___x_2348_;
goto v_reusejp_2350_;
}
else
{
lean_object* v_reuseFailAlloc_2352_; 
v_reuseFailAlloc_2352_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2352_, 0, v_pos_2345_);
lean_ctor_set(v_reuseFailAlloc_2352_, 1, v_err_2346_);
v___x_2351_ = v_reuseFailAlloc_2352_;
goto v_reusejp_2350_;
}
v_reusejp_2350_:
{
return v___x_2351_;
}
}
}
}
v___jp_2356_:
{
uint8_t v_decide_2360_; 
v_decide_2360_ = lean_nat_dec_eq(v_snd_2355_, v_snd_2358_);
lean_dec(v_snd_2358_);
lean_dec(v_snd_2355_);
if (v_decide_2360_ == 0)
{
lean_object* v___x_2361_; 
lean_inc(v_err_2359_);
v___x_2361_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2361_, 0, v_pos_2357_);
lean_ctor_set(v___x_2361_, 1, v_err_2359_);
return v___x_2361_;
}
else
{
lean_object* v___x_2362_; lean_object* v___x_2363_; 
v___x_2362_ = lean_unsigned_to_nat(4u);
v___x_2363_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNum(v___x_2362_, v_pos_2357_);
if (lean_obj_tag(v___x_2363_) == 0)
{
lean_object* v_pos_2364_; lean_object* v_res_2365_; lean_object* v___x_2366_; 
v_pos_2364_ = lean_ctor_get(v___x_2363_, 0);
lean_inc(v_pos_2364_);
v_res_2365_ = lean_ctor_get(v___x_2363_, 1);
lean_inc(v_res_2365_);
lean_dec_ref_known(v___x_2363_, 2);
v___x_2366_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___y_2332_ = v_res_2365_;
v___y_2333_ = v_pos_2364_;
v___y_2334_ = v___x_2366_;
goto v___jp_2331_;
}
else
{
lean_object* v_pos_2367_; lean_object* v_err_2368_; lean_object* v___x_2370_; uint8_t v_isShared_2371_; uint8_t v_isSharedCheck_2375_; 
v_pos_2367_ = lean_ctor_get(v___x_2363_, 0);
v_err_2368_ = lean_ctor_get(v___x_2363_, 1);
v_isSharedCheck_2375_ = !lean_is_exclusive(v___x_2363_);
if (v_isSharedCheck_2375_ == 0)
{
v___x_2370_ = v___x_2363_;
v_isShared_2371_ = v_isSharedCheck_2375_;
goto v_resetjp_2369_;
}
else
{
lean_inc(v_err_2368_);
lean_inc(v_pos_2367_);
lean_dec(v___x_2363_);
v___x_2370_ = lean_box(0);
v_isShared_2371_ = v_isSharedCheck_2375_;
goto v_resetjp_2369_;
}
v_resetjp_2369_:
{
lean_object* v___x_2373_; 
if (v_isShared_2371_ == 0)
{
v___x_2373_ = v___x_2370_;
goto v_reusejp_2372_;
}
else
{
lean_object* v_reuseFailAlloc_2374_; 
v_reuseFailAlloc_2374_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2374_, 0, v_pos_2367_);
lean_ctor_set(v_reuseFailAlloc_2374_, 1, v_err_2368_);
v___x_2373_ = v_reuseFailAlloc_2374_;
goto v_reusejp_2372_;
}
v_reusejp_2372_:
{
return v___x_2373_;
}
}
}
}
}
v___jp_2376_:
{
uint8_t v_decide_2381_; 
v_decide_2381_ = lean_nat_dec_eq(v_snd_2355_, v_snd_2379_);
if (v_decide_2381_ == 0)
{
lean_dec(v_fst_2378_);
v_pos_2357_ = v_pos_2377_;
v_snd_2358_ = v_snd_2379_;
v_err_2359_ = v_err_2380_;
goto v___jp_2356_;
}
else
{
if (v_negative_2328_ == 0)
{
lean_object* v___x_2382_; 
lean_dec(v_fst_2378_);
v___x_2382_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___closed__1));
v_pos_2357_ = v_pos_2377_;
v_snd_2358_ = v_snd_2379_;
v_err_2359_ = v___x_2382_;
goto v___jp_2356_;
}
else
{
lean_object* v___x_2383_; uint8_t v_decide_2384_; 
v___x_2383_ = lean_string_utf8_byte_size(v_fst_2378_);
v_decide_2384_ = lean_nat_dec_eq(v_snd_2379_, v___x_2383_);
if (v_decide_2384_ == 0)
{
uint32_t v___x_2385_; uint32_t v_c_2386_; uint8_t v___x_2387_; 
v___x_2385_ = 45;
v_c_2386_ = lean_string_utf8_get_fast(v_fst_2378_, v_snd_2379_);
v___x_2387_ = lean_uint32_dec_eq(v_c_2386_, v___x_2385_);
if (v___x_2387_ == 0)
{
lean_object* v___x_2388_; 
lean_dec(v_fst_2378_);
v___x_2388_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___closed__3));
v_pos_2357_ = v_pos_2377_;
v_snd_2358_ = v_snd_2379_;
v_err_2359_ = v___x_2388_;
goto v___jp_2356_;
}
else
{
lean_object* v___x_2389_; lean_object* v_it_x27_2390_; lean_object* v___x_2391_; 
lean_dec_ref(v_pos_2377_);
lean_dec(v_snd_2355_);
v___x_2389_ = lean_string_utf8_next_fast(v_fst_2378_, v_snd_2379_);
lean_dec(v_snd_2379_);
v_it_x27_2390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_2390_, 0, v_fst_2378_);
lean_ctor_set(v_it_x27_2390_, 1, v___x_2389_);
v___x_2391_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_monthIndex___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_monthIndex___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_monthIndex___closed__0);
v_pos_2339_ = v_it_x27_2390_;
v_val_2340_ = v___x_2391_;
goto v___jp_2338_;
}
}
else
{
lean_object* v___x_2392_; 
lean_dec(v_fst_2378_);
v___x_2392_ = lean_box(0);
v_pos_2357_ = v_pos_2377_;
v_snd_2358_ = v_snd_2379_;
v_err_2359_ = v___x_2392_;
goto v___jp_2356_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___boxed(lean_object* v_negative_2411_, lean_object* v_reserve_2412_, lean_object* v_a_2413_){
_start:
{
uint8_t v_negative_boxed_2414_; lean_object* v_res_2415_; 
v_negative_boxed_2414_ = lean_unbox(v_negative_2411_);
v_res_2415_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear(v_negative_boxed_2414_, v_reserve_2412_, v_a_2413_);
lean_dec(v_reserve_2412_);
return v_res_2415_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFractionNum(lean_object* v_size_2416_, lean_object* v_pad_2417_, lean_object* v_a_2418_){
_start:
{
lean_object* v___f_2419_; lean_object* v___x_2420_; 
v___f_2419_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseAtLeastNum___closed__0));
v___x_2420_ = l___private_Std_Time_Format_Basic_0__Std_Time_exactlyChars(v___f_2419_, v_size_2416_, v_a_2418_);
if (lean_obj_tag(v___x_2420_) == 0)
{
lean_object* v_pos_2421_; lean_object* v_res_2422_; lean_object* v___x_2424_; uint8_t v_isShared_2425_; uint8_t v_isSharedCheck_2435_; 
v_pos_2421_ = lean_ctor_get(v___x_2420_, 0);
v_res_2422_ = lean_ctor_get(v___x_2420_, 1);
v_isSharedCheck_2435_ = !lean_is_exclusive(v___x_2420_);
if (v_isSharedCheck_2435_ == 0)
{
v___x_2424_ = v___x_2420_;
v_isShared_2425_ = v_isSharedCheck_2435_;
goto v_resetjp_2423_;
}
else
{
lean_inc(v_res_2422_);
lean_inc(v_pos_2421_);
lean_dec(v___x_2420_);
v___x_2424_ = lean_box(0);
v_isShared_2425_ = v_isSharedCheck_2435_;
goto v_resetjp_2423_;
}
v_resetjp_2423_:
{
uint32_t v___x_2426_; lean_object* v___x_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; lean_object* v___x_2433_; 
v___x_2426_ = 48;
v___x_2427_ = l___private_Std_Time_Format_Basic_0__Std_Time_rightPadAscii(v_pad_2417_, v___x_2426_, v_res_2422_);
v___x_2428_ = lean_unsigned_to_nat(0u);
v___x_2429_ = lean_string_utf8_byte_size(v___x_2427_);
v___x_2430_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2430_, 0, v___x_2427_);
lean_ctor_set(v___x_2430_, 1, v___x_2428_);
lean_ctor_set(v___x_2430_, 2, v___x_2429_);
v___x_2431_ = l_String_Slice_toNatImpl_x21(v___x_2430_);
if (v_isShared_2425_ == 0)
{
lean_ctor_set(v___x_2424_, 1, v___x_2431_);
v___x_2433_ = v___x_2424_;
goto v_reusejp_2432_;
}
else
{
lean_object* v_reuseFailAlloc_2434_; 
v_reuseFailAlloc_2434_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2434_, 0, v_pos_2421_);
lean_ctor_set(v_reuseFailAlloc_2434_, 1, v___x_2431_);
v___x_2433_ = v_reuseFailAlloc_2434_;
goto v_reusejp_2432_;
}
v_reusejp_2432_:
{
return v___x_2433_;
}
}
}
else
{
lean_object* v_pos_2436_; lean_object* v_err_2437_; lean_object* v___x_2439_; uint8_t v_isShared_2440_; uint8_t v_isSharedCheck_2444_; 
v_pos_2436_ = lean_ctor_get(v___x_2420_, 0);
v_err_2437_ = lean_ctor_get(v___x_2420_, 1);
v_isSharedCheck_2444_ = !lean_is_exclusive(v___x_2420_);
if (v_isSharedCheck_2444_ == 0)
{
v___x_2439_ = v___x_2420_;
v_isShared_2440_ = v_isSharedCheck_2444_;
goto v_resetjp_2438_;
}
else
{
lean_inc(v_err_2437_);
lean_inc(v_pos_2436_);
lean_dec(v___x_2420_);
v___x_2439_ = lean_box(0);
v_isShared_2440_ = v_isSharedCheck_2444_;
goto v_resetjp_2438_;
}
v_resetjp_2438_:
{
lean_object* v___x_2442_; 
if (v_isShared_2440_ == 0)
{
v___x_2442_ = v___x_2439_;
goto v_reusejp_2441_;
}
else
{
lean_object* v_reuseFailAlloc_2443_; 
v_reuseFailAlloc_2443_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2443_, 0, v_pos_2436_);
lean_ctor_set(v_reuseFailAlloc_2443_, 1, v_err_2437_);
v___x_2442_ = v_reuseFailAlloc_2443_;
goto v_reusejp_2441_;
}
v_reusejp_2441_:
{
return v___x_2442_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseFractionNum___boxed(lean_object* v_size_2445_, lean_object* v_pad_2446_, lean_object* v_a_2447_){
_start:
{
lean_object* v_res_2448_; 
v_res_2448_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseFractionNum(v_size_2445_, v_pad_2446_, v_a_2447_);
lean_dec(v_pad_2446_);
lean_dec(v_size_2445_);
return v_res_2448_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseIdentifier_spec__0_spec__0(lean_object* v_acc_2449_, lean_object* v_a_2450_){
_start:
{
lean_object* v_pos_2452_; uint32_t v_res_2453_; lean_object* v_fst_2456_; lean_object* v_snd_2457_; lean_object* v_pos_2459_; lean_object* v_snd_2460_; lean_object* v_err_2461_; lean_object* v___x_2465_; uint8_t v_decide_2466_; 
v_fst_2456_ = lean_ctor_get(v_a_2450_, 0);
v_snd_2457_ = lean_ctor_get(v_a_2450_, 1);
lean_inc(v_snd_2457_);
v___x_2465_ = lean_string_utf8_byte_size(v_fst_2456_);
v_decide_2466_ = lean_nat_dec_eq(v_snd_2457_, v___x_2465_);
if (v_decide_2466_ == 0)
{
uint32_t v_c_2467_; lean_object* v___x_2468_; lean_object* v_it_x27_2469_; uint32_t v___x_2492_; uint8_t v___x_2493_; 
v_c_2467_ = lean_string_utf8_get_fast(v_fst_2456_, v_snd_2457_);
v___x_2468_ = lean_string_utf8_next_fast(v_fst_2456_, v_snd_2457_);
lean_inc(v_fst_2456_);
v_it_x27_2469_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_2469_, 0, v_fst_2456_);
lean_ctor_set(v_it_x27_2469_, 1, v___x_2468_);
v___x_2492_ = 65;
v___x_2493_ = lean_uint32_dec_le(v___x_2492_, v_c_2467_);
if (v___x_2493_ == 0)
{
goto v___jp_2487_;
}
else
{
uint32_t v___x_2494_; uint8_t v___x_2495_; 
v___x_2494_ = 90;
v___x_2495_ = lean_uint32_dec_le(v_c_2467_, v___x_2494_);
if (v___x_2495_ == 0)
{
goto v___jp_2487_;
}
else
{
lean_dec(v_snd_2457_);
lean_dec_ref(v_a_2450_);
v_pos_2452_ = v_it_x27_2469_;
v_res_2453_ = v_c_2467_;
goto v___jp_2451_;
}
}
v___jp_2470_:
{
uint32_t v___x_2471_; uint8_t v___x_2472_; 
v___x_2471_ = 95;
v___x_2472_ = lean_uint32_dec_eq(v_c_2467_, v___x_2471_);
if (v___x_2472_ == 0)
{
uint32_t v___x_2473_; uint8_t v___x_2474_; 
v___x_2473_ = 45;
v___x_2474_ = lean_uint32_dec_eq(v_c_2467_, v___x_2473_);
if (v___x_2474_ == 0)
{
uint32_t v___x_2475_; uint8_t v___x_2476_; 
v___x_2475_ = 43;
v___x_2476_ = lean_uint32_dec_eq(v_c_2467_, v___x_2475_);
if (v___x_2476_ == 0)
{
uint32_t v___x_2477_; uint8_t v___x_2478_; 
v___x_2477_ = 47;
v___x_2478_ = lean_uint32_dec_eq(v_c_2467_, v___x_2477_);
if (v___x_2478_ == 0)
{
uint32_t v___x_2479_; uint8_t v___x_2480_; 
v___x_2479_ = 58;
v___x_2480_ = lean_uint32_dec_eq(v_c_2467_, v___x_2479_);
if (v___x_2480_ == 0)
{
lean_object* v___x_2481_; 
lean_dec_ref_known(v_it_x27_2469_, 2);
v___x_2481_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0_spec__0___closed__1));
lean_inc(v_snd_2457_);
v_pos_2459_ = v_a_2450_;
v_snd_2460_ = v_snd_2457_;
v_err_2461_ = v___x_2481_;
goto v___jp_2458_;
}
else
{
lean_dec(v_snd_2457_);
lean_dec_ref(v_a_2450_);
v_pos_2452_ = v_it_x27_2469_;
v_res_2453_ = v_c_2467_;
goto v___jp_2451_;
}
}
else
{
lean_dec(v_snd_2457_);
lean_dec_ref(v_a_2450_);
v_pos_2452_ = v_it_x27_2469_;
v_res_2453_ = v_c_2467_;
goto v___jp_2451_;
}
}
else
{
lean_dec(v_snd_2457_);
lean_dec_ref(v_a_2450_);
v_pos_2452_ = v_it_x27_2469_;
v_res_2453_ = v_c_2467_;
goto v___jp_2451_;
}
}
else
{
lean_dec(v_snd_2457_);
lean_dec_ref(v_a_2450_);
v_pos_2452_ = v_it_x27_2469_;
v_res_2453_ = v_c_2467_;
goto v___jp_2451_;
}
}
else
{
lean_dec(v_snd_2457_);
lean_dec_ref(v_a_2450_);
v_pos_2452_ = v_it_x27_2469_;
v_res_2453_ = v_c_2467_;
goto v___jp_2451_;
}
}
v___jp_2482_:
{
uint32_t v___x_2483_; uint8_t v___x_2484_; 
v___x_2483_ = 48;
v___x_2484_ = lean_uint32_dec_le(v___x_2483_, v_c_2467_);
if (v___x_2484_ == 0)
{
goto v___jp_2470_;
}
else
{
uint32_t v___x_2485_; uint8_t v___x_2486_; 
v___x_2485_ = 57;
v___x_2486_ = lean_uint32_dec_le(v_c_2467_, v___x_2485_);
if (v___x_2486_ == 0)
{
goto v___jp_2470_;
}
else
{
lean_dec(v_snd_2457_);
lean_dec_ref(v_a_2450_);
v_pos_2452_ = v_it_x27_2469_;
v_res_2453_ = v_c_2467_;
goto v___jp_2451_;
}
}
}
v___jp_2487_:
{
uint32_t v___x_2488_; uint8_t v___x_2489_; 
v___x_2488_ = 97;
v___x_2489_ = lean_uint32_dec_le(v___x_2488_, v_c_2467_);
if (v___x_2489_ == 0)
{
goto v___jp_2482_;
}
else
{
uint32_t v___x_2490_; uint8_t v___x_2491_; 
v___x_2490_ = 122;
v___x_2491_ = lean_uint32_dec_le(v_c_2467_, v___x_2490_);
if (v___x_2491_ == 0)
{
goto v___jp_2482_;
}
else
{
lean_dec(v_snd_2457_);
lean_dec_ref(v_a_2450_);
v_pos_2452_ = v_it_x27_2469_;
v_res_2453_ = v_c_2467_;
goto v___jp_2451_;
}
}
}
}
else
{
lean_object* v___x_2496_; 
v___x_2496_ = lean_box(0);
lean_inc(v_snd_2457_);
v_pos_2459_ = v_a_2450_;
v_snd_2460_ = v_snd_2457_;
v_err_2461_ = v___x_2496_;
goto v___jp_2458_;
}
v___jp_2451_:
{
lean_object* v___x_2454_; 
v___x_2454_ = lean_string_push(v_acc_2449_, v_res_2453_);
v_acc_2449_ = v___x_2454_;
v_a_2450_ = v_pos_2452_;
goto _start;
}
v___jp_2458_:
{
uint8_t v_decide_2462_; 
v_decide_2462_ = lean_nat_dec_eq(v_snd_2457_, v_snd_2460_);
lean_dec(v_snd_2460_);
lean_dec(v_snd_2457_);
if (v_decide_2462_ == 0)
{
lean_object* v___x_2463_; 
lean_dec_ref(v_acc_2449_);
lean_inc(v_err_2461_);
v___x_2463_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2463_, 0, v_pos_2459_);
lean_ctor_set(v___x_2463_, 1, v_err_2461_);
return v___x_2463_;
}
else
{
lean_object* v___x_2464_; 
v___x_2464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2464_, 0, v_pos_2459_);
lean_ctor_set(v___x_2464_, 1, v_acc_2449_);
return v___x_2464_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseIdentifier_spec__0(lean_object* v_acc_2497_, lean_object* v_a_2498_){
_start:
{
lean_object* v_pos_2500_; uint32_t v_res_2501_; lean_object* v_fst_2504_; lean_object* v_snd_2505_; lean_object* v_pos_2507_; lean_object* v_snd_2508_; lean_object* v_err_2509_; lean_object* v___x_2513_; uint8_t v_decide_2514_; 
v_fst_2504_ = lean_ctor_get(v_a_2498_, 0);
v_snd_2505_ = lean_ctor_get(v_a_2498_, 1);
lean_inc(v_snd_2505_);
v___x_2513_ = lean_string_utf8_byte_size(v_fst_2504_);
v_decide_2514_ = lean_nat_dec_eq(v_snd_2505_, v___x_2513_);
if (v_decide_2514_ == 0)
{
uint32_t v_c_2515_; lean_object* v___x_2516_; lean_object* v_it_x27_2517_; uint32_t v___x_2540_; uint8_t v___x_2541_; 
v_c_2515_ = lean_string_utf8_get_fast(v_fst_2504_, v_snd_2505_);
v___x_2516_ = lean_string_utf8_next_fast(v_fst_2504_, v_snd_2505_);
lean_inc(v_fst_2504_);
v_it_x27_2517_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_2517_, 0, v_fst_2504_);
lean_ctor_set(v_it_x27_2517_, 1, v___x_2516_);
v___x_2540_ = 65;
v___x_2541_ = lean_uint32_dec_le(v___x_2540_, v_c_2515_);
if (v___x_2541_ == 0)
{
goto v___jp_2535_;
}
else
{
uint32_t v___x_2542_; uint8_t v___x_2543_; 
v___x_2542_ = 90;
v___x_2543_ = lean_uint32_dec_le(v_c_2515_, v___x_2542_);
if (v___x_2543_ == 0)
{
goto v___jp_2535_;
}
else
{
lean_dec(v_snd_2505_);
lean_dec_ref(v_a_2498_);
v_pos_2500_ = v_it_x27_2517_;
v_res_2501_ = v_c_2515_;
goto v___jp_2499_;
}
}
v___jp_2518_:
{
uint32_t v___x_2519_; uint8_t v___x_2520_; 
v___x_2519_ = 95;
v___x_2520_ = lean_uint32_dec_eq(v_c_2515_, v___x_2519_);
if (v___x_2520_ == 0)
{
uint32_t v___x_2521_; uint8_t v___x_2522_; 
v___x_2521_ = 45;
v___x_2522_ = lean_uint32_dec_eq(v_c_2515_, v___x_2521_);
if (v___x_2522_ == 0)
{
uint32_t v___x_2523_; uint8_t v___x_2524_; 
v___x_2523_ = 43;
v___x_2524_ = lean_uint32_dec_eq(v_c_2515_, v___x_2523_);
if (v___x_2524_ == 0)
{
uint32_t v___x_2525_; uint8_t v___x_2526_; 
v___x_2525_ = 47;
v___x_2526_ = lean_uint32_dec_eq(v_c_2515_, v___x_2525_);
if (v___x_2526_ == 0)
{
uint32_t v___x_2527_; uint8_t v___x_2528_; 
v___x_2527_ = 58;
v___x_2528_ = lean_uint32_dec_eq(v_c_2515_, v___x_2527_);
if (v___x_2528_ == 0)
{
lean_object* v___x_2529_; 
lean_dec_ref_known(v_it_x27_2517_, 2);
v___x_2529_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0_spec__0___closed__1));
lean_inc(v_snd_2505_);
v_pos_2507_ = v_a_2498_;
v_snd_2508_ = v_snd_2505_;
v_err_2509_ = v___x_2529_;
goto v___jp_2506_;
}
else
{
lean_dec(v_snd_2505_);
lean_dec_ref(v_a_2498_);
v_pos_2500_ = v_it_x27_2517_;
v_res_2501_ = v_c_2515_;
goto v___jp_2499_;
}
}
else
{
lean_dec(v_snd_2505_);
lean_dec_ref(v_a_2498_);
v_pos_2500_ = v_it_x27_2517_;
v_res_2501_ = v_c_2515_;
goto v___jp_2499_;
}
}
else
{
lean_dec(v_snd_2505_);
lean_dec_ref(v_a_2498_);
v_pos_2500_ = v_it_x27_2517_;
v_res_2501_ = v_c_2515_;
goto v___jp_2499_;
}
}
else
{
lean_dec(v_snd_2505_);
lean_dec_ref(v_a_2498_);
v_pos_2500_ = v_it_x27_2517_;
v_res_2501_ = v_c_2515_;
goto v___jp_2499_;
}
}
else
{
lean_dec(v_snd_2505_);
lean_dec_ref(v_a_2498_);
v_pos_2500_ = v_it_x27_2517_;
v_res_2501_ = v_c_2515_;
goto v___jp_2499_;
}
}
v___jp_2530_:
{
uint32_t v___x_2531_; uint8_t v___x_2532_; 
v___x_2531_ = 48;
v___x_2532_ = lean_uint32_dec_le(v___x_2531_, v_c_2515_);
if (v___x_2532_ == 0)
{
goto v___jp_2518_;
}
else
{
uint32_t v___x_2533_; uint8_t v___x_2534_; 
v___x_2533_ = 57;
v___x_2534_ = lean_uint32_dec_le(v_c_2515_, v___x_2533_);
if (v___x_2534_ == 0)
{
goto v___jp_2518_;
}
else
{
lean_dec(v_snd_2505_);
lean_dec_ref(v_a_2498_);
v_pos_2500_ = v_it_x27_2517_;
v_res_2501_ = v_c_2515_;
goto v___jp_2499_;
}
}
}
v___jp_2535_:
{
uint32_t v___x_2536_; uint8_t v___x_2537_; 
v___x_2536_ = 97;
v___x_2537_ = lean_uint32_dec_le(v___x_2536_, v_c_2515_);
if (v___x_2537_ == 0)
{
goto v___jp_2530_;
}
else
{
uint32_t v___x_2538_; uint8_t v___x_2539_; 
v___x_2538_ = 122;
v___x_2539_ = lean_uint32_dec_le(v_c_2515_, v___x_2538_);
if (v___x_2539_ == 0)
{
goto v___jp_2530_;
}
else
{
lean_dec(v_snd_2505_);
lean_dec_ref(v_a_2498_);
v_pos_2500_ = v_it_x27_2517_;
v_res_2501_ = v_c_2515_;
goto v___jp_2499_;
}
}
}
}
else
{
lean_object* v___x_2544_; 
v___x_2544_ = lean_box(0);
lean_inc(v_snd_2505_);
v_pos_2507_ = v_a_2498_;
v_snd_2508_ = v_snd_2505_;
v_err_2509_ = v___x_2544_;
goto v___jp_2506_;
}
v___jp_2499_:
{
lean_object* v___x_2502_; lean_object* v___x_2503_; 
v___x_2502_ = lean_string_push(v_acc_2497_, v_res_2501_);
v___x_2503_ = l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseIdentifier_spec__0_spec__0(v___x_2502_, v_pos_2500_);
return v___x_2503_;
}
v___jp_2506_:
{
uint8_t v_decide_2510_; 
v_decide_2510_ = lean_nat_dec_eq(v_snd_2505_, v_snd_2508_);
lean_dec(v_snd_2508_);
lean_dec(v_snd_2505_);
if (v_decide_2510_ == 0)
{
lean_object* v___x_2511_; 
lean_dec_ref(v_acc_2497_);
lean_inc(v_err_2509_);
v___x_2511_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2511_, 0, v_pos_2507_);
lean_ctor_set(v___x_2511_, 1, v_err_2509_);
return v___x_2511_;
}
else
{
lean_object* v___x_2512_; 
v___x_2512_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2512_, 0, v_pos_2507_);
lean_ctor_set(v___x_2512_, 1, v_acc_2497_);
return v___x_2512_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseIdentifier(lean_object* v_a_2545_){
_start:
{
lean_object* v_fst_2546_; lean_object* v_snd_2547_; lean_object* v___x_2548_; uint8_t v_decide_2549_; 
v_fst_2546_ = lean_ctor_get(v_a_2545_, 0);
v_snd_2547_ = lean_ctor_get(v_a_2545_, 1);
v___x_2548_ = lean_string_utf8_byte_size(v_fst_2546_);
v_decide_2549_ = lean_nat_dec_eq(v_snd_2547_, v___x_2548_);
if (v_decide_2549_ == 0)
{
uint32_t v_c_2550_; lean_object* v___x_2551_; uint32_t v___x_2580_; uint8_t v___x_2581_; 
v_c_2550_ = lean_string_utf8_get_fast(v_fst_2546_, v_snd_2547_);
v___x_2551_ = lean_string_utf8_next_fast(v_fst_2546_, v_snd_2547_);
v___x_2580_ = 65;
v___x_2581_ = lean_uint32_dec_le(v___x_2580_, v_c_2550_);
if (v___x_2581_ == 0)
{
goto v___jp_2575_;
}
else
{
uint32_t v___x_2582_; uint8_t v___x_2583_; 
v___x_2582_ = 90;
v___x_2583_ = lean_uint32_dec_le(v_c_2550_, v___x_2582_);
if (v___x_2583_ == 0)
{
goto v___jp_2575_;
}
else
{
lean_inc(v_fst_2546_);
lean_dec_ref(v_a_2545_);
goto v___jp_2552_;
}
}
v___jp_2552_:
{
lean_object* v_it_x27_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; 
v_it_x27_2553_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_2553_, 0, v_fst_2546_);
lean_ctor_set(v_it_x27_2553_, 1, v___x_2551_);
v___x_2554_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___closed__2));
v___x_2555_ = lean_string_push(v___x_2554_, v_c_2550_);
v___x_2556_ = l_Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseIdentifier_spec__0(v___x_2555_, v_it_x27_2553_);
return v___x_2556_;
}
v___jp_2557_:
{
uint32_t v___x_2558_; uint8_t v___x_2559_; 
v___x_2558_ = 95;
v___x_2559_ = lean_uint32_dec_eq(v_c_2550_, v___x_2558_);
if (v___x_2559_ == 0)
{
uint32_t v___x_2560_; uint8_t v___x_2561_; 
v___x_2560_ = 45;
v___x_2561_ = lean_uint32_dec_eq(v_c_2550_, v___x_2560_);
if (v___x_2561_ == 0)
{
uint32_t v___x_2562_; uint8_t v___x_2563_; 
v___x_2562_ = 43;
v___x_2563_ = lean_uint32_dec_eq(v_c_2550_, v___x_2562_);
if (v___x_2563_ == 0)
{
uint32_t v___x_2564_; uint8_t v___x_2565_; 
v___x_2564_ = 47;
v___x_2565_ = lean_uint32_dec_eq(v_c_2550_, v___x_2564_);
if (v___x_2565_ == 0)
{
uint32_t v___x_2566_; uint8_t v___x_2567_; 
v___x_2566_ = 58;
v___x_2567_ = lean_uint32_dec_eq(v_c_2550_, v___x_2566_);
if (v___x_2567_ == 0)
{
lean_object* v___x_2568_; lean_object* v___x_2569_; 
v___x_2568_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0_spec__0___closed__1));
v___x_2569_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2569_, 0, v_a_2545_);
lean_ctor_set(v___x_2569_, 1, v___x_2568_);
return v___x_2569_;
}
else
{
lean_inc(v_fst_2546_);
lean_dec_ref(v_a_2545_);
goto v___jp_2552_;
}
}
else
{
lean_inc(v_fst_2546_);
lean_dec_ref(v_a_2545_);
goto v___jp_2552_;
}
}
else
{
lean_inc(v_fst_2546_);
lean_dec_ref(v_a_2545_);
goto v___jp_2552_;
}
}
else
{
lean_inc(v_fst_2546_);
lean_dec_ref(v_a_2545_);
goto v___jp_2552_;
}
}
else
{
lean_inc(v_fst_2546_);
lean_dec_ref(v_a_2545_);
goto v___jp_2552_;
}
}
v___jp_2570_:
{
uint32_t v___x_2571_; uint8_t v___x_2572_; 
v___x_2571_ = 48;
v___x_2572_ = lean_uint32_dec_le(v___x_2571_, v_c_2550_);
if (v___x_2572_ == 0)
{
goto v___jp_2557_;
}
else
{
uint32_t v___x_2573_; uint8_t v___x_2574_; 
v___x_2573_ = 57;
v___x_2574_ = lean_uint32_dec_le(v_c_2550_, v___x_2573_);
if (v___x_2574_ == 0)
{
goto v___jp_2557_;
}
else
{
lean_inc(v_fst_2546_);
lean_dec_ref(v_a_2545_);
goto v___jp_2552_;
}
}
}
v___jp_2575_:
{
uint32_t v___x_2576_; uint8_t v___x_2577_; 
v___x_2576_ = 97;
v___x_2577_ = lean_uint32_dec_le(v___x_2576_, v_c_2550_);
if (v___x_2577_ == 0)
{
goto v___jp_2570_;
}
else
{
uint32_t v___x_2578_; uint8_t v___x_2579_; 
v___x_2578_ = 122;
v___x_2579_ = lean_uint32_dec_le(v_c_2550_, v___x_2578_);
if (v___x_2579_ == 0)
{
goto v___jp_2570_;
}
else
{
lean_inc(v_fst_2546_);
lean_dec_ref(v_a_2545_);
goto v___jp_2552_;
}
}
}
}
else
{
lean_object* v___x_2584_; lean_object* v___x_2585_; 
v___x_2584_ = lean_box(0);
v___x_2585_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2585_, 0, v_a_2545_);
lean_ctor_set(v___x_2585_, 1, v___x_2584_);
return v___x_2585_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseZoneId(lean_object* v_a_2586_){
_start:
{
lean_object* v___x_2587_; lean_object* v_name_2588_; lean_object* v___x_2589_; 
v___x_2587_ = l_Std_Time_TimeZone_GMT;
v_name_2588_ = lean_ctor_get(v___x_2587_, 1);
lean_inc_ref(v_a_2586_);
lean_inc_ref(v_name_2588_);
v___x_2589_ = l_Std_Internal_Parsec_String_pstring(v_name_2588_, v_a_2586_);
if (lean_obj_tag(v___x_2589_) == 0)
{
lean_dec_ref(v_a_2586_);
return v___x_2589_;
}
else
{
lean_object* v_pos_2590_; lean_object* v_snd_2591_; lean_object* v_snd_2592_; uint8_t v_decide_2593_; 
v_pos_2590_ = lean_ctor_get(v___x_2589_, 0);
v_snd_2591_ = lean_ctor_get(v_a_2586_, 1);
lean_inc(v_snd_2591_);
lean_dec_ref(v_a_2586_);
v_snd_2592_ = lean_ctor_get(v_pos_2590_, 1);
v_decide_2593_ = lean_nat_dec_eq(v_snd_2591_, v_snd_2592_);
lean_dec(v_snd_2591_);
if (v_decide_2593_ == 0)
{
return v___x_2589_;
}
else
{
lean_object* v___x_2594_; 
lean_inc(v_pos_2590_);
lean_dec_ref_known(v___x_2589_, 2);
v___x_2594_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseIdentifier(v_pos_2590_);
return v___x_2594_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded(lean_object* v_n_2597_, lean_object* v_m_2598_, lean_object* v_parser_2599_, lean_object* v_a_2600_){
_start:
{
lean_object* v___x_2601_; 
v___x_2601_ = lean_apply_1(v_parser_2599_, v_a_2600_);
if (lean_obj_tag(v___x_2601_) == 0)
{
lean_object* v_pos_2602_; lean_object* v_res_2603_; lean_object* v___x_2605_; uint8_t v_isShared_2606_; uint8_t v_isSharedCheck_2623_; 
v_pos_2602_ = lean_ctor_get(v___x_2601_, 0);
v_res_2603_ = lean_ctor_get(v___x_2601_, 1);
v_isSharedCheck_2623_ = !lean_is_exclusive(v___x_2601_);
if (v_isSharedCheck_2623_ == 0)
{
v___x_2605_ = v___x_2601_;
v_isShared_2606_ = v_isSharedCheck_2623_;
goto v_resetjp_2604_;
}
else
{
lean_inc(v_res_2603_);
lean_inc(v_pos_2602_);
lean_dec(v___x_2601_);
v___x_2605_ = lean_box(0);
v_isShared_2606_ = v_isSharedCheck_2623_;
goto v_resetjp_2604_;
}
v_resetjp_2604_:
{
uint8_t v___x_2619_; 
v___x_2619_ = lean_nat_dec_le(v_n_2597_, v_res_2603_);
if (v___x_2619_ == 0)
{
lean_dec(v_res_2603_);
goto v___jp_2607_;
}
else
{
uint8_t v___x_2620_; 
v___x_2620_ = lean_nat_dec_le(v_res_2603_, v_m_2598_);
if (v___x_2620_ == 0)
{
lean_dec(v_res_2603_);
goto v___jp_2607_;
}
else
{
lean_object* v___x_2621_; lean_object* v___x_2622_; 
lean_del_object(v___x_2605_);
v___x_2621_ = lean_nat_to_int(v_res_2603_);
v___x_2622_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2622_, 0, v_pos_2602_);
lean_ctor_set(v___x_2622_, 1, v___x_2621_);
return v___x_2622_;
}
}
v___jp_2607_:
{
lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2617_; 
v___x_2608_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded___closed__0));
v___x_2609_ = l_Nat_reprFast(v_n_2597_);
v___x_2610_ = lean_string_append(v___x_2608_, v___x_2609_);
lean_dec_ref(v___x_2609_);
v___x_2611_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded___closed__1));
v___x_2612_ = lean_string_append(v___x_2610_, v___x_2611_);
v___x_2613_ = l_Nat_reprFast(v_m_2598_);
v___x_2614_ = lean_string_append(v___x_2612_, v___x_2613_);
lean_dec_ref(v___x_2613_);
v___x_2615_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2615_, 0, v___x_2614_);
if (v_isShared_2606_ == 0)
{
lean_ctor_set_tag(v___x_2605_, 1);
lean_ctor_set(v___x_2605_, 1, v___x_2615_);
v___x_2617_ = v___x_2605_;
goto v_reusejp_2616_;
}
else
{
lean_object* v_reuseFailAlloc_2618_; 
v_reuseFailAlloc_2618_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2618_, 0, v_pos_2602_);
lean_ctor_set(v_reuseFailAlloc_2618_, 1, v___x_2615_);
v___x_2617_ = v_reuseFailAlloc_2618_;
goto v_reusejp_2616_;
}
v_reusejp_2616_:
{
return v___x_2617_;
}
}
}
}
else
{
lean_object* v_pos_2624_; lean_object* v_err_2625_; lean_object* v___x_2627_; uint8_t v_isShared_2628_; uint8_t v_isSharedCheck_2632_; 
v_pos_2624_ = lean_ctor_get(v___x_2601_, 0);
v_err_2625_ = lean_ctor_get(v___x_2601_, 1);
v_isSharedCheck_2632_ = !lean_is_exclusive(v___x_2601_);
if (v_isSharedCheck_2632_ == 0)
{
v___x_2627_ = v___x_2601_;
v_isShared_2628_ = v_isSharedCheck_2632_;
goto v_resetjp_2626_;
}
else
{
lean_inc(v_err_2625_);
lean_inc(v_pos_2624_);
lean_dec(v___x_2601_);
v___x_2627_ = lean_box(0);
v_isShared_2628_ = v_isSharedCheck_2632_;
goto v_resetjp_2626_;
}
v_resetjp_2626_:
{
lean_object* v___x_2630_; 
if (v_isShared_2628_ == 0)
{
v___x_2630_ = v___x_2627_;
goto v_reusejp_2629_;
}
else
{
lean_object* v_reuseFailAlloc_2631_; 
v_reuseFailAlloc_2631_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2631_, 0, v_pos_2624_);
lean_ctor_set(v_reuseFailAlloc_2631_, 1, v_err_2625_);
v___x_2630_ = v_reuseFailAlloc_2631_;
goto v_reusejp_2629_;
}
v_reusejp_2629_:
{
return v___x_2630_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded___boxed(lean_object* v_n_2633_, lean_object* v_m_2634_, lean_object* v_parser_2635_, lean_object* v_a_2636_){
_start:
{
lean_object* v_res_2637_; 
v_res_2637_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded(v_n_2633_, v_m_2634_, v_parser_2635_, v_a_2636_);
lean_dec(v_m_2634_);
lean_dec(v_n_2633_);
return v_res_2637_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOneOrTwoNum(lean_object* v_a_2638_){
_start:
{
lean_object* v_fst_2642_; lean_object* v_snd_2643_; lean_object* v___x_2644_; uint8_t v_decide_2645_; 
v_fst_2642_ = lean_ctor_get(v_a_2638_, 0);
v_snd_2643_ = lean_ctor_get(v_a_2638_, 1);
v___x_2644_ = lean_string_utf8_byte_size(v_fst_2642_);
v_decide_2645_ = lean_nat_dec_eq(v_snd_2643_, v___x_2644_);
if (v_decide_2645_ == 0)
{
uint32_t v_c_2646_; uint32_t v___x_2647_; uint8_t v___x_2648_; 
v_c_2646_ = lean_string_utf8_get_fast(v_fst_2642_, v_snd_2643_);
v___x_2647_ = 48;
v___x_2648_ = lean_uint32_dec_le(v___x_2647_, v_c_2646_);
if (v___x_2648_ == 0)
{
goto v___jp_2639_;
}
else
{
uint32_t v___x_2649_; uint8_t v___x_2650_; 
v___x_2649_ = 57;
v___x_2650_ = lean_uint32_dec_le(v_c_2646_, v___x_2649_);
if (v___x_2650_ == 0)
{
goto v___jp_2639_;
}
else
{
lean_object* v___x_2652_; uint8_t v_isShared_2653_; uint8_t v_isSharedCheck_2686_; 
lean_inc(v_snd_2643_);
lean_inc(v_fst_2642_);
v_isSharedCheck_2686_ = !lean_is_exclusive(v_a_2638_);
if (v_isSharedCheck_2686_ == 0)
{
lean_object* v_unused_2687_; lean_object* v_unused_2688_; 
v_unused_2687_ = lean_ctor_get(v_a_2638_, 1);
lean_dec(v_unused_2687_);
v_unused_2688_ = lean_ctor_get(v_a_2638_, 0);
lean_dec(v_unused_2688_);
v___x_2652_ = v_a_2638_;
v_isShared_2653_ = v_isSharedCheck_2686_;
goto v_resetjp_2651_;
}
else
{
lean_dec(v_a_2638_);
v___x_2652_ = lean_box(0);
v_isShared_2653_ = v_isSharedCheck_2686_;
goto v_resetjp_2651_;
}
v_resetjp_2651_:
{
lean_object* v___x_2654_; lean_object* v_pos_2656_; lean_object* v_snd_2657_; lean_object* v_err_2658_; lean_object* v_it_x27_2666_; 
v___x_2654_ = lean_string_utf8_next_fast(v_fst_2642_, v_snd_2643_);
lean_dec(v_snd_2643_);
lean_inc(v_fst_2642_);
if (v_isShared_2653_ == 0)
{
lean_ctor_set(v___x_2652_, 1, v___x_2654_);
v_it_x27_2666_ = v___x_2652_;
goto v_reusejp_2665_;
}
else
{
lean_object* v_reuseFailAlloc_2685_; 
v_reuseFailAlloc_2685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2685_, 0, v_fst_2642_);
lean_ctor_set(v_reuseFailAlloc_2685_, 1, v___x_2654_);
v_it_x27_2666_ = v_reuseFailAlloc_2685_;
goto v_reusejp_2665_;
}
v___jp_2655_:
{
uint8_t v_decide_2659_; 
v_decide_2659_ = lean_nat_dec_eq(v___x_2654_, v_snd_2657_);
lean_dec(v_snd_2657_);
if (v_decide_2659_ == 0)
{
lean_object* v___x_2660_; 
lean_inc(v_err_2658_);
v___x_2660_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2660_, 0, v_pos_2656_);
lean_ctor_set(v___x_2660_, 1, v_err_2658_);
return v___x_2660_;
}
else
{
lean_object* v___x_2661_; lean_object* v___x_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; 
v___x_2661_ = lean_uint32_to_nat(v_c_2646_);
v___x_2662_ = lean_unsigned_to_nat(48u);
v___x_2663_ = lean_nat_sub(v___x_2661_, v___x_2662_);
lean_dec(v___x_2661_);
v___x_2664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2664_, 0, v_pos_2656_);
lean_ctor_set(v___x_2664_, 1, v___x_2663_);
return v___x_2664_;
}
}
v_reusejp_2665_:
{
uint8_t v_decide_2669_; 
v_decide_2669_ = lean_nat_dec_eq(v___x_2654_, v___x_2644_);
if (v_decide_2669_ == 0)
{
uint32_t v___x_2670_; uint8_t v___x_2671_; 
v___x_2670_ = lean_string_utf8_get_fast(v_fst_2642_, v___x_2654_);
v___x_2671_ = lean_uint32_dec_le(v___x_2647_, v___x_2670_);
if (v___x_2671_ == 0)
{
lean_dec(v_fst_2642_);
goto v___jp_2667_;
}
else
{
uint8_t v___x_2672_; 
v___x_2672_ = lean_uint32_dec_le(v___x_2670_, v___x_2649_);
if (v___x_2672_ == 0)
{
lean_dec(v_fst_2642_);
goto v___jp_2667_;
}
else
{
lean_object* v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; 
lean_dec_ref(v_it_x27_2666_);
v___x_2673_ = lean_unsigned_to_nat(48u);
v___x_2674_ = lean_string_utf8_next_fast(v_fst_2642_, v___x_2654_);
v___x_2675_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2675_, 0, v_fst_2642_);
lean_ctor_set(v___x_2675_, 1, v___x_2674_);
v___x_2676_ = lean_uint32_to_nat(v_c_2646_);
v___x_2677_ = lean_nat_sub(v___x_2676_, v___x_2673_);
lean_dec(v___x_2676_);
v___x_2678_ = lean_unsigned_to_nat(10u);
v___x_2679_ = lean_nat_mul(v___x_2677_, v___x_2678_);
lean_dec(v___x_2677_);
v___x_2680_ = lean_uint32_to_nat(v___x_2670_);
v___x_2681_ = lean_nat_sub(v___x_2680_, v___x_2673_);
lean_dec(v___x_2680_);
v___x_2682_ = lean_nat_add(v___x_2679_, v___x_2681_);
lean_dec(v___x_2681_);
lean_dec(v___x_2679_);
v___x_2683_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2683_, 0, v___x_2675_);
lean_ctor_set(v___x_2683_, 1, v___x_2682_);
return v___x_2683_;
}
}
}
else
{
lean_object* v___x_2684_; 
lean_dec(v_fst_2642_);
v___x_2684_ = lean_box(0);
v_pos_2656_ = v_it_x27_2666_;
v_snd_2657_ = v___x_2654_;
v_err_2658_ = v___x_2684_;
goto v___jp_2655_;
}
v___jp_2667_:
{
lean_object* v___x_2668_; 
v___x_2668_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0_spec__0___closed__1));
v_pos_2656_ = v_it_x27_2666_;
v_snd_2657_ = v___x_2654_;
v_err_2658_ = v___x_2668_;
goto v___jp_2655_;
}
}
}
}
}
}
else
{
lean_object* v___x_2689_; lean_object* v___x_2690_; 
v___x_2689_ = lean_box(0);
v___x_2690_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2690_, 0, v_a_2638_);
lean_ctor_set(v___x_2690_, 1, v___x_2689_);
return v___x_2690_;
}
v___jp_2639_:
{
lean_object* v___x_2640_; lean_object* v___x_2641_; 
v___x_2640_ = ((lean_object*)(l_Std_Internal_Parsec_manyCharsCore___at___00Std_Internal_Parsec_manyCharsCore___at___00__private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart_spec__0_spec__0___closed__1));
v___x_2641_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2641_, 0, v_a_2638_);
lean_ctor_set(v___x_2641_, 1, v___x_2640_);
return v___x_2641_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_ctorIdx___impl(uint8_t v_x_2691_){
_start:
{
lean_object* v___x_2692_; lean_object* v___x_2693_; 
v___x_2692_ = lean_box(v_x_2691_);
v___x_2693_ = lean_obj_tag_nat(v___x_2692_);
lean_dec(v___x_2692_);
return v___x_2693_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_ctorIdx___impl___boxed(lean_object* v_x_2694_){
_start:
{
uint8_t v_x_4__boxed_2695_; lean_object* v_res_2696_; 
v_x_4__boxed_2695_ = lean_unbox(v_x_2694_);
v_res_2696_ = l___private_Std_Time_Format_Basic_0__Std_Time_Reason_ctorIdx___impl(v_x_4__boxed_2695_);
return v_res_2696_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_ctorElim___redArg(lean_object* v_k_2697_){
_start:
{
lean_inc(v_k_2697_);
return v_k_2697_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_ctorElim___redArg___boxed(lean_object* v_k_2698_){
_start:
{
lean_object* v_res_2699_; 
v_res_2699_ = l___private_Std_Time_Format_Basic_0__Std_Time_Reason_ctorElim___redArg(v_k_2698_);
lean_dec(v_k_2698_);
return v_res_2699_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_ctorElim(lean_object* v_motive_2700_, lean_object* v_ctorIdx_2701_, uint8_t v_t_2702_, lean_object* v_h_2703_, lean_object* v_k_2704_){
_start:
{
lean_inc(v_k_2704_);
return v_k_2704_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_ctorElim___boxed(lean_object* v_motive_2705_, lean_object* v_ctorIdx_2706_, lean_object* v_t_2707_, lean_object* v_h_2708_, lean_object* v_k_2709_){
_start:
{
uint8_t v_t_boxed_2710_; lean_object* v_res_2711_; 
v_t_boxed_2710_ = lean_unbox(v_t_2707_);
v_res_2711_ = l___private_Std_Time_Format_Basic_0__Std_Time_Reason_ctorElim(v_motive_2705_, v_ctorIdx_2706_, v_t_boxed_2710_, v_h_2708_, v_k_2709_);
lean_dec(v_k_2709_);
lean_dec(v_ctorIdx_2706_);
return v_res_2711_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_yes_elim___redArg(lean_object* v_yes_2712_){
_start:
{
lean_inc(v_yes_2712_);
return v_yes_2712_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_yes_elim___redArg___boxed(lean_object* v_yes_2713_){
_start:
{
lean_object* v_res_2714_; 
v_res_2714_ = l___private_Std_Time_Format_Basic_0__Std_Time_Reason_yes_elim___redArg(v_yes_2713_);
lean_dec(v_yes_2713_);
return v_res_2714_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_yes_elim(lean_object* v_motive_2715_, uint8_t v_t_2716_, lean_object* v_h_2717_, lean_object* v_yes_2718_){
_start:
{
lean_inc(v_yes_2718_);
return v_yes_2718_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_yes_elim___boxed(lean_object* v_motive_2719_, lean_object* v_t_2720_, lean_object* v_h_2721_, lean_object* v_yes_2722_){
_start:
{
uint8_t v_t_boxed_2723_; lean_object* v_res_2724_; 
v_t_boxed_2723_ = lean_unbox(v_t_2720_);
v_res_2724_ = l___private_Std_Time_Format_Basic_0__Std_Time_Reason_yes_elim(v_motive_2719_, v_t_boxed_2723_, v_h_2721_, v_yes_2722_);
lean_dec(v_yes_2722_);
return v_res_2724_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_no_elim___redArg(lean_object* v_no_2725_){
_start:
{
lean_inc(v_no_2725_);
return v_no_2725_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_no_elim___redArg___boxed(lean_object* v_no_2726_){
_start:
{
lean_object* v_res_2727_; 
v_res_2727_ = l___private_Std_Time_Format_Basic_0__Std_Time_Reason_no_elim___redArg(v_no_2726_);
lean_dec(v_no_2726_);
return v_res_2727_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_no_elim(lean_object* v_motive_2728_, uint8_t v_t_2729_, lean_object* v_h_2730_, lean_object* v_no_2731_){
_start:
{
lean_inc(v_no_2731_);
return v_no_2731_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_no_elim___boxed(lean_object* v_motive_2732_, lean_object* v_t_2733_, lean_object* v_h_2734_, lean_object* v_no_2735_){
_start:
{
uint8_t v_t_boxed_2736_; lean_object* v_res_2737_; 
v_t_boxed_2736_ = lean_unbox(v_t_2733_);
v_res_2737_ = l___private_Std_Time_Format_Basic_0__Std_Time_Reason_no_elim(v_motive_2732_, v_t_boxed_2736_, v_h_2734_, v_no_2735_);
lean_dec(v_no_2735_);
return v_res_2737_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_optional_elim___redArg(lean_object* v_optional_2738_){
_start:
{
lean_inc(v_optional_2738_);
return v_optional_2738_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_optional_elim___redArg___boxed(lean_object* v_optional_2739_){
_start:
{
lean_object* v_res_2740_; 
v_res_2740_ = l___private_Std_Time_Format_Basic_0__Std_Time_Reason_optional_elim___redArg(v_optional_2739_);
lean_dec(v_optional_2739_);
return v_res_2740_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_optional_elim(lean_object* v_motive_2741_, uint8_t v_t_2742_, lean_object* v_h_2743_, lean_object* v_optional_2744_){
_start:
{
lean_inc(v_optional_2744_);
return v_optional_2744_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_Reason_optional_elim___boxed(lean_object* v_motive_2745_, lean_object* v_t_2746_, lean_object* v_h_2747_, lean_object* v_optional_2748_){
_start:
{
uint8_t v_t_boxed_2749_; lean_object* v_res_2750_; 
v_t_boxed_2749_ = lean_unbox(v_t_2746_);
v_res_2750_ = l___private_Std_Time_Format_Basic_0__Std_Time_Reason_optional_elim(v_motive_2745_, v_t_boxed_2749_, v_h_2747_, v_optional_2748_);
lean_dec(v_optional_2748_);
return v_res_2750_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__0___boxed__const__1(void){
_start:
{
uint32_t v___x_2754_; lean_object* v___x_2755_; 
v___x_2754_ = 58;
v___x_2755_ = lean_box_uint32(v___x_2754_);
return v___x_2755_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__0(uint8_t v_withColon_2756_, lean_object* v___y_2757_){
_start:
{
if (v_withColon_2756_ == 0)
{
lean_object* v___x_2758_; lean_object* v___x_2759_; 
v___x_2758_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__0___boxed__const__1;
v___x_2759_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2759_, 0, v___y_2757_);
lean_ctor_set(v___x_2759_, 1, v___x_2758_);
return v___x_2759_;
}
else
{
lean_object* v_fst_2760_; lean_object* v_snd_2761_; lean_object* v___x_2762_; uint8_t v_decide_2763_; 
v_fst_2760_ = lean_ctor_get(v___y_2757_, 0);
v_snd_2761_ = lean_ctor_get(v___y_2757_, 1);
v___x_2762_ = lean_string_utf8_byte_size(v_fst_2760_);
v_decide_2763_ = lean_nat_dec_eq(v_snd_2761_, v___x_2762_);
if (v_decide_2763_ == 0)
{
uint32_t v___x_2764_; uint32_t v_c_2765_; uint8_t v___x_2766_; 
v___x_2764_ = 58;
v_c_2765_ = lean_string_utf8_get_fast(v_fst_2760_, v_snd_2761_);
v___x_2766_ = lean_uint32_dec_eq(v_c_2765_, v___x_2764_);
if (v___x_2766_ == 0)
{
lean_object* v___x_2767_; lean_object* v___x_2768_; 
v___x_2767_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__0___closed__1));
v___x_2768_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2768_, 0, v___y_2757_);
lean_ctor_set(v___x_2768_, 1, v___x_2767_);
return v___x_2768_;
}
else
{
lean_object* v___x_2770_; uint8_t v_isShared_2771_; uint8_t v_isSharedCheck_2778_; 
lean_inc(v_snd_2761_);
lean_inc(v_fst_2760_);
v_isSharedCheck_2778_ = !lean_is_exclusive(v___y_2757_);
if (v_isSharedCheck_2778_ == 0)
{
lean_object* v_unused_2779_; lean_object* v_unused_2780_; 
v_unused_2779_ = lean_ctor_get(v___y_2757_, 1);
lean_dec(v_unused_2779_);
v_unused_2780_ = lean_ctor_get(v___y_2757_, 0);
lean_dec(v_unused_2780_);
v___x_2770_ = v___y_2757_;
v_isShared_2771_ = v_isSharedCheck_2778_;
goto v_resetjp_2769_;
}
else
{
lean_dec(v___y_2757_);
v___x_2770_ = lean_box(0);
v_isShared_2771_ = v_isSharedCheck_2778_;
goto v_resetjp_2769_;
}
v_resetjp_2769_:
{
lean_object* v___x_2772_; lean_object* v_it_x27_2774_; 
v___x_2772_ = lean_string_utf8_next_fast(v_fst_2760_, v_snd_2761_);
lean_dec(v_snd_2761_);
if (v_isShared_2771_ == 0)
{
lean_ctor_set(v___x_2770_, 1, v___x_2772_);
v_it_x27_2774_ = v___x_2770_;
goto v_reusejp_2773_;
}
else
{
lean_object* v_reuseFailAlloc_2777_; 
v_reuseFailAlloc_2777_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2777_, 0, v_fst_2760_);
lean_ctor_set(v_reuseFailAlloc_2777_, 1, v___x_2772_);
v_it_x27_2774_ = v_reuseFailAlloc_2777_;
goto v_reusejp_2773_;
}
v_reusejp_2773_:
{
lean_object* v___x_2775_; lean_object* v___x_2776_; 
v___x_2775_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__0___boxed__const__1;
v___x_2776_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2776_, 0, v_it_x27_2774_);
lean_ctor_set(v___x_2776_, 1, v___x_2775_);
return v___x_2776_;
}
}
}
}
else
{
lean_object* v___x_2781_; lean_object* v___x_2782_; 
v___x_2781_ = lean_box(0);
v___x_2782_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2782_, 0, v___y_2757_);
lean_ctor_set(v___x_2782_, 1, v___x_2781_);
return v___x_2782_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__0___boxed(lean_object* v_withColon_2783_, lean_object* v___y_2784_){
_start:
{
uint8_t v_withColon_boxed_2785_; lean_object* v_res_2786_; 
v_withColon_boxed_2785_ = lean_unbox(v_withColon_2783_);
v_res_2786_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__0(v_withColon_boxed_2785_, v___y_2784_);
return v_res_2786_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__1(lean_object* v_a_2787_, lean_object* v___y_2788_){
_start:
{
lean_object* v___x_2789_; lean_object* v___x_2790_; 
v___x_2789_ = lean_nat_to_int(v_a_2787_);
v___x_2790_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2790_, 0, v___y_2788_);
lean_ctor_set(v___x_2790_, 1, v___x_2789_);
return v___x_2790_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__2(lean_object* v___y_2791_, lean_object* v___f_2792_, lean_object* v_n_2793_, uint8_t v_reason_2794_, lean_object* v___y_2795_){
_start:
{
lean_object* v_pos_2797_; lean_object* v_err_2798_; 
switch(v_reason_2794_)
{
case 0:
{
lean_object* v___x_2814_; 
v___x_2814_ = lean_apply_1(v___y_2791_, v___y_2795_);
if (lean_obj_tag(v___x_2814_) == 0)
{
lean_object* v_pos_2815_; lean_object* v___x_2816_; 
v_pos_2815_ = lean_ctor_get(v___x_2814_, 0);
lean_inc(v_pos_2815_);
lean_dec_ref_known(v___x_2814_, 2);
v___x_2816_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseOneOrTwoNum(v_pos_2815_);
if (lean_obj_tag(v___x_2816_) == 0)
{
lean_object* v_pos_2817_; lean_object* v_res_2818_; lean_object* v___x_2819_; 
v_pos_2817_ = lean_ctor_get(v___x_2816_, 0);
lean_inc(v_pos_2817_);
v_res_2818_ = lean_ctor_get(v___x_2816_, 1);
lean_inc(v_res_2818_);
lean_dec_ref_known(v___x_2816_, 2);
v___x_2819_ = lean_apply_2(v___f_2792_, v_res_2818_, v_pos_2817_);
if (lean_obj_tag(v___x_2819_) == 0)
{
lean_object* v_pos_2820_; lean_object* v_res_2821_; lean_object* v___x_2823_; uint8_t v_isShared_2824_; uint8_t v_isSharedCheck_2829_; 
v_pos_2820_ = lean_ctor_get(v___x_2819_, 0);
v_res_2821_ = lean_ctor_get(v___x_2819_, 1);
v_isSharedCheck_2829_ = !lean_is_exclusive(v___x_2819_);
if (v_isSharedCheck_2829_ == 0)
{
v___x_2823_ = v___x_2819_;
v_isShared_2824_ = v_isSharedCheck_2829_;
goto v_resetjp_2822_;
}
else
{
lean_inc(v_res_2821_);
lean_inc(v_pos_2820_);
lean_dec(v___x_2819_);
v___x_2823_ = lean_box(0);
v_isShared_2824_ = v_isSharedCheck_2829_;
goto v_resetjp_2822_;
}
v_resetjp_2822_:
{
lean_object* v___x_2825_; lean_object* v___x_2827_; 
v___x_2825_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2825_, 0, v_res_2821_);
if (v_isShared_2824_ == 0)
{
lean_ctor_set(v___x_2823_, 1, v___x_2825_);
v___x_2827_ = v___x_2823_;
goto v_reusejp_2826_;
}
else
{
lean_object* v_reuseFailAlloc_2828_; 
v_reuseFailAlloc_2828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2828_, 0, v_pos_2820_);
lean_ctor_set(v_reuseFailAlloc_2828_, 1, v___x_2825_);
v___x_2827_ = v_reuseFailAlloc_2828_;
goto v_reusejp_2826_;
}
v_reusejp_2826_:
{
return v___x_2827_;
}
}
}
else
{
lean_object* v_pos_2830_; lean_object* v_err_2831_; lean_object* v___x_2833_; uint8_t v_isShared_2834_; uint8_t v_isSharedCheck_2838_; 
v_pos_2830_ = lean_ctor_get(v___x_2819_, 0);
v_err_2831_ = lean_ctor_get(v___x_2819_, 1);
v_isSharedCheck_2838_ = !lean_is_exclusive(v___x_2819_);
if (v_isSharedCheck_2838_ == 0)
{
v___x_2833_ = v___x_2819_;
v_isShared_2834_ = v_isSharedCheck_2838_;
goto v_resetjp_2832_;
}
else
{
lean_inc(v_err_2831_);
lean_inc(v_pos_2830_);
lean_dec(v___x_2819_);
v___x_2833_ = lean_box(0);
v_isShared_2834_ = v_isSharedCheck_2838_;
goto v_resetjp_2832_;
}
v_resetjp_2832_:
{
lean_object* v___x_2836_; 
if (v_isShared_2834_ == 0)
{
v___x_2836_ = v___x_2833_;
goto v_reusejp_2835_;
}
else
{
lean_object* v_reuseFailAlloc_2837_; 
v_reuseFailAlloc_2837_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2837_, 0, v_pos_2830_);
lean_ctor_set(v_reuseFailAlloc_2837_, 1, v_err_2831_);
v___x_2836_ = v_reuseFailAlloc_2837_;
goto v_reusejp_2835_;
}
v_reusejp_2835_:
{
return v___x_2836_;
}
}
}
}
else
{
lean_object* v_pos_2839_; lean_object* v_err_2840_; lean_object* v___x_2842_; uint8_t v_isShared_2843_; uint8_t v_isSharedCheck_2847_; 
lean_dec_ref(v___f_2792_);
v_pos_2839_ = lean_ctor_get(v___x_2816_, 0);
v_err_2840_ = lean_ctor_get(v___x_2816_, 1);
v_isSharedCheck_2847_ = !lean_is_exclusive(v___x_2816_);
if (v_isSharedCheck_2847_ == 0)
{
v___x_2842_ = v___x_2816_;
v_isShared_2843_ = v_isSharedCheck_2847_;
goto v_resetjp_2841_;
}
else
{
lean_inc(v_err_2840_);
lean_inc(v_pos_2839_);
lean_dec(v___x_2816_);
v___x_2842_ = lean_box(0);
v_isShared_2843_ = v_isSharedCheck_2847_;
goto v_resetjp_2841_;
}
v_resetjp_2841_:
{
lean_object* v___x_2845_; 
if (v_isShared_2843_ == 0)
{
v___x_2845_ = v___x_2842_;
goto v_reusejp_2844_;
}
else
{
lean_object* v_reuseFailAlloc_2846_; 
v_reuseFailAlloc_2846_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2846_, 0, v_pos_2839_);
lean_ctor_set(v_reuseFailAlloc_2846_, 1, v_err_2840_);
v___x_2845_ = v_reuseFailAlloc_2846_;
goto v_reusejp_2844_;
}
v_reusejp_2844_:
{
return v___x_2845_;
}
}
}
}
else
{
lean_object* v_pos_2848_; lean_object* v_err_2849_; lean_object* v___x_2851_; uint8_t v_isShared_2852_; uint8_t v_isSharedCheck_2856_; 
lean_dec_ref(v___f_2792_);
v_pos_2848_ = lean_ctor_get(v___x_2814_, 0);
v_err_2849_ = lean_ctor_get(v___x_2814_, 1);
v_isSharedCheck_2856_ = !lean_is_exclusive(v___x_2814_);
if (v_isSharedCheck_2856_ == 0)
{
v___x_2851_ = v___x_2814_;
v_isShared_2852_ = v_isSharedCheck_2856_;
goto v_resetjp_2850_;
}
else
{
lean_inc(v_err_2849_);
lean_inc(v_pos_2848_);
lean_dec(v___x_2814_);
v___x_2851_ = lean_box(0);
v_isShared_2852_ = v_isSharedCheck_2856_;
goto v_resetjp_2850_;
}
v_resetjp_2850_:
{
lean_object* v___x_2854_; 
if (v_isShared_2852_ == 0)
{
v___x_2854_ = v___x_2851_;
goto v_reusejp_2853_;
}
else
{
lean_object* v_reuseFailAlloc_2855_; 
v_reuseFailAlloc_2855_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2855_, 0, v_pos_2848_);
lean_ctor_set(v_reuseFailAlloc_2855_, 1, v_err_2849_);
v___x_2854_ = v_reuseFailAlloc_2855_;
goto v_reusejp_2853_;
}
v_reusejp_2853_:
{
return v___x_2854_;
}
}
}
}
case 1:
{
lean_object* v___x_2857_; lean_object* v___x_2858_; 
lean_dec_ref(v___f_2792_);
lean_dec_ref(v___y_2791_);
v___x_2857_ = lean_box(0);
v___x_2858_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2858_, 0, v___y_2795_);
lean_ctor_set(v___x_2858_, 1, v___x_2857_);
return v___x_2858_;
}
default: 
{
lean_object* v___x_2859_; 
lean_inc_ref(v___y_2795_);
v___x_2859_ = lean_apply_1(v___y_2791_, v___y_2795_);
if (lean_obj_tag(v___x_2859_) == 0)
{
lean_object* v_pos_2860_; lean_object* v___x_2861_; 
v_pos_2860_ = lean_ctor_get(v___x_2859_, 0);
lean_inc(v_pos_2860_);
lean_dec_ref_known(v___x_2859_, 2);
v___x_2861_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseOneOrTwoNum(v_pos_2860_);
if (lean_obj_tag(v___x_2861_) == 0)
{
lean_object* v_pos_2862_; lean_object* v_res_2863_; lean_object* v___x_2864_; 
v_pos_2862_ = lean_ctor_get(v___x_2861_, 0);
lean_inc(v_pos_2862_);
v_res_2863_ = lean_ctor_get(v___x_2861_, 1);
lean_inc(v_res_2863_);
lean_dec_ref_known(v___x_2861_, 2);
v___x_2864_ = lean_apply_2(v___f_2792_, v_res_2863_, v_pos_2862_);
if (lean_obj_tag(v___x_2864_) == 0)
{
lean_object* v_pos_2865_; lean_object* v_res_2866_; lean_object* v___x_2868_; uint8_t v_isShared_2869_; uint8_t v_isSharedCheck_2874_; 
lean_dec_ref(v___y_2795_);
v_pos_2865_ = lean_ctor_get(v___x_2864_, 0);
v_res_2866_ = lean_ctor_get(v___x_2864_, 1);
v_isSharedCheck_2874_ = !lean_is_exclusive(v___x_2864_);
if (v_isSharedCheck_2874_ == 0)
{
v___x_2868_ = v___x_2864_;
v_isShared_2869_ = v_isSharedCheck_2874_;
goto v_resetjp_2867_;
}
else
{
lean_inc(v_res_2866_);
lean_inc(v_pos_2865_);
lean_dec(v___x_2864_);
v___x_2868_ = lean_box(0);
v_isShared_2869_ = v_isSharedCheck_2874_;
goto v_resetjp_2867_;
}
v_resetjp_2867_:
{
lean_object* v___x_2870_; lean_object* v___x_2872_; 
v___x_2870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2870_, 0, v_res_2866_);
if (v_isShared_2869_ == 0)
{
lean_ctor_set(v___x_2868_, 1, v___x_2870_);
v___x_2872_ = v___x_2868_;
goto v_reusejp_2871_;
}
else
{
lean_object* v_reuseFailAlloc_2873_; 
v_reuseFailAlloc_2873_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2873_, 0, v_pos_2865_);
lean_ctor_set(v_reuseFailAlloc_2873_, 1, v___x_2870_);
v___x_2872_ = v_reuseFailAlloc_2873_;
goto v_reusejp_2871_;
}
v_reusejp_2871_:
{
return v___x_2872_;
}
}
}
else
{
lean_object* v_pos_2875_; lean_object* v_err_2876_; 
v_pos_2875_ = lean_ctor_get(v___x_2864_, 0);
lean_inc(v_pos_2875_);
v_err_2876_ = lean_ctor_get(v___x_2864_, 1);
lean_inc(v_err_2876_);
lean_dec_ref_known(v___x_2864_, 2);
v_pos_2797_ = v_pos_2875_;
v_err_2798_ = v_err_2876_;
goto v___jp_2796_;
}
}
else
{
lean_object* v_pos_2877_; lean_object* v_err_2878_; 
lean_dec_ref(v___f_2792_);
v_pos_2877_ = lean_ctor_get(v___x_2861_, 0);
lean_inc(v_pos_2877_);
v_err_2878_ = lean_ctor_get(v___x_2861_, 1);
lean_inc(v_err_2878_);
lean_dec_ref_known(v___x_2861_, 2);
v_pos_2797_ = v_pos_2877_;
v_err_2798_ = v_err_2878_;
goto v___jp_2796_;
}
}
else
{
lean_object* v_pos_2879_; lean_object* v_err_2880_; 
lean_dec_ref(v___f_2792_);
v_pos_2879_ = lean_ctor_get(v___x_2859_, 0);
lean_inc(v_pos_2879_);
v_err_2880_ = lean_ctor_get(v___x_2859_, 1);
lean_inc(v_err_2880_);
lean_dec_ref_known(v___x_2859_, 2);
v_pos_2797_ = v_pos_2879_;
v_err_2798_ = v_err_2880_;
goto v___jp_2796_;
}
}
}
v___jp_2796_:
{
lean_object* v_snd_2799_; lean_object* v___x_2801_; uint8_t v_isShared_2802_; uint8_t v_isSharedCheck_2812_; 
v_snd_2799_ = lean_ctor_get(v___y_2795_, 1);
v_isSharedCheck_2812_ = !lean_is_exclusive(v___y_2795_);
if (v_isSharedCheck_2812_ == 0)
{
lean_object* v_unused_2813_; 
v_unused_2813_ = lean_ctor_get(v___y_2795_, 0);
lean_dec(v_unused_2813_);
v___x_2801_ = v___y_2795_;
v_isShared_2802_ = v_isSharedCheck_2812_;
goto v_resetjp_2800_;
}
else
{
lean_inc(v_snd_2799_);
lean_dec(v___y_2795_);
v___x_2801_ = lean_box(0);
v_isShared_2802_ = v_isSharedCheck_2812_;
goto v_resetjp_2800_;
}
v_resetjp_2800_:
{
lean_object* v_snd_2803_; uint8_t v_decide_2804_; 
v_snd_2803_ = lean_ctor_get(v_pos_2797_, 1);
v_decide_2804_ = lean_nat_dec_eq(v_snd_2799_, v_snd_2803_);
lean_dec(v_snd_2799_);
if (v_decide_2804_ == 0)
{
lean_object* v___x_2806_; 
if (v_isShared_2802_ == 0)
{
lean_ctor_set_tag(v___x_2801_, 1);
lean_ctor_set(v___x_2801_, 1, v_err_2798_);
lean_ctor_set(v___x_2801_, 0, v_pos_2797_);
v___x_2806_ = v___x_2801_;
goto v_reusejp_2805_;
}
else
{
lean_object* v_reuseFailAlloc_2807_; 
v_reuseFailAlloc_2807_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2807_, 0, v_pos_2797_);
lean_ctor_set(v_reuseFailAlloc_2807_, 1, v_err_2798_);
v___x_2806_ = v_reuseFailAlloc_2807_;
goto v_reusejp_2805_;
}
v_reusejp_2805_:
{
return v___x_2806_;
}
}
else
{
lean_object* v___x_2808_; lean_object* v___x_2810_; 
lean_dec(v_err_2798_);
v___x_2808_ = lean_box(0);
if (v_isShared_2802_ == 0)
{
lean_ctor_set(v___x_2801_, 1, v___x_2808_);
lean_ctor_set(v___x_2801_, 0, v_pos_2797_);
v___x_2810_ = v___x_2801_;
goto v_reusejp_2809_;
}
else
{
lean_object* v_reuseFailAlloc_2811_; 
v_reuseFailAlloc_2811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2811_, 0, v_pos_2797_);
lean_ctor_set(v_reuseFailAlloc_2811_, 1, v___x_2808_);
v___x_2810_ = v_reuseFailAlloc_2811_;
goto v_reusejp_2809_;
}
v_reusejp_2809_:
{
return v___x_2810_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__2___boxed(lean_object* v___y_2881_, lean_object* v___f_2882_, lean_object* v_n_2883_, lean_object* v_reason_2884_, lean_object* v___y_2885_){
_start:
{
uint8_t v_reason_boxed_2886_; lean_object* v_res_2887_; 
v_reason_boxed_2886_ = lean_unbox(v_reason_2884_);
v_res_2887_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__2(v___y_2881_, v___f_2882_, v_n_2883_, v_reason_boxed_2886_, v___y_2885_);
lean_dec_ref(v_n_2883_);
return v_res_2887_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__2(void){
_start:
{
lean_object* v___x_2890_; lean_object* v___x_2891_; 
v___x_2890_ = lean_unsigned_to_nat(3600u);
v___x_2891_ = lean_nat_to_int(v___x_2890_);
return v___x_2891_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__4(void){
_start:
{
lean_object* v___x_2893_; lean_object* v___x_2894_; 
v___x_2893_ = lean_unsigned_to_nat(1u);
v___x_2894_ = l_Nat_cast___at___00__private_Std_Time_Format_Basic_0__Std_Time_dropSeconds_spec__0(v___x_2893_);
return v___x_2894_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__5(void){
_start:
{
lean_object* v___x_2895_; lean_object* v___x_2896_; 
v___x_2895_ = lean_unsigned_to_nat(59u);
v___x_2896_ = lean_nat_to_int(v___x_2895_);
return v___x_2896_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__8(void){
_start:
{
lean_object* v___x_2899_; lean_object* v___x_2900_; 
v___x_2899_ = lean_unsigned_to_nat(23u);
v___x_2900_ = lean_nat_to_int(v___x_2899_);
return v___x_2900_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__9(void){
_start:
{
lean_object* v___x_2901_; lean_object* v___x_2902_; 
v___x_2901_ = lean_unsigned_to_nat(60u);
v___x_2902_ = l_Nat_cast___at___00__private_Std_Time_Format_Basic_0__Std_Time_dropSeconds_spec__0(v___x_2901_);
return v___x_2902_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset(uint8_t v_withMinutes_2904_, uint8_t v_withSeconds_2905_, uint8_t v_withColon_2906_, lean_object* v_a_2907_){
_start:
{
lean_object* v___y_2909_; lean_object* v___y_2910_; lean_object* v___y_2919_; lean_object* v___y_2920_; lean_object* v___y_2921_; lean_object* v___y_2922_; lean_object* v___y_2927_; lean_object* v___y_2928_; lean_object* v___y_2929_; lean_object* v___y_2930_; lean_object* v___y_2931_; lean_object* v___y_2932_; lean_object* v___y_2933_; lean_object* v___y_2939_; lean_object* v___y_2940_; lean_object* v___y_2941_; lean_object* v___y_2942_; lean_object* v___y_2943_; lean_object* v___y_2944_; lean_object* v___y_2945_; lean_object* v_fst_2949_; lean_object* v_snd_2950_; lean_object* v___x_2951_; lean_object* v___y_2952_; lean_object* v___f_2953_; lean_object* v___y_2955_; lean_object* v___y_2956_; lean_object* v___y_2957_; lean_object* v___y_2958_; lean_object* v___y_2959_; lean_object* v___y_2960_; lean_object* v_pos_3000_; lean_object* v_res_3001_; lean_object* v_pos_3059_; lean_object* v_fst_3060_; lean_object* v_snd_3061_; lean_object* v_err_3062_; lean_object* v___x_3077_; uint8_t v_decide_3078_; 
v_fst_2949_ = lean_ctor_get(v_a_2907_, 0);
lean_inc(v_fst_2949_);
v_snd_2950_ = lean_ctor_get(v_a_2907_, 1);
lean_inc(v_snd_2950_);
v___x_2951_ = lean_box(v_withColon_2906_);
v___y_2952_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__0___boxed), 2, 1);
lean_closure_set(v___y_2952_, 0, v___x_2951_);
v___f_2953_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__3));
v___x_3077_ = lean_string_utf8_byte_size(v_fst_2949_);
v_decide_3078_ = lean_nat_dec_eq(v_snd_2950_, v___x_3077_);
if (v_decide_3078_ == 0)
{
uint32_t v___x_3079_; uint32_t v_c_3080_; uint8_t v___x_3081_; 
v___x_3079_ = 43;
v_c_3080_ = lean_string_utf8_get_fast(v_fst_2949_, v_snd_2950_);
v___x_3081_ = lean_uint32_dec_eq(v_c_3080_, v___x_3079_);
if (v___x_3081_ == 0)
{
lean_object* v___x_3082_; 
v___x_3082_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___closed__5));
lean_inc(v_snd_2950_);
v_pos_3059_ = v_a_2907_;
v_fst_3060_ = v_fst_2949_;
v_snd_3061_ = v_snd_2950_;
v_err_3062_ = v___x_3082_;
goto v___jp_3058_;
}
else
{
lean_object* v___x_3084_; uint8_t v_isShared_3085_; uint8_t v_isSharedCheck_3091_; 
v_isSharedCheck_3091_ = !lean_is_exclusive(v_a_2907_);
if (v_isSharedCheck_3091_ == 0)
{
lean_object* v_unused_3092_; lean_object* v_unused_3093_; 
v_unused_3092_ = lean_ctor_get(v_a_2907_, 1);
lean_dec(v_unused_3092_);
v_unused_3093_ = lean_ctor_get(v_a_2907_, 0);
lean_dec(v_unused_3093_);
v___x_3084_ = v_a_2907_;
v_isShared_3085_ = v_isSharedCheck_3091_;
goto v_resetjp_3083_;
}
else
{
lean_dec(v_a_2907_);
v___x_3084_ = lean_box(0);
v_isShared_3085_ = v_isSharedCheck_3091_;
goto v_resetjp_3083_;
}
v_resetjp_3083_:
{
lean_object* v___x_3086_; lean_object* v_it_x27_3088_; 
v___x_3086_ = lean_string_utf8_next_fast(v_fst_2949_, v_snd_2950_);
lean_dec(v_snd_2950_);
if (v_isShared_3085_ == 0)
{
lean_ctor_set(v___x_3084_, 1, v___x_3086_);
v_it_x27_3088_ = v___x_3084_;
goto v_reusejp_3087_;
}
else
{
lean_object* v_reuseFailAlloc_3090_; 
v_reuseFailAlloc_3090_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3090_, 0, v_fst_2949_);
lean_ctor_set(v_reuseFailAlloc_3090_, 1, v___x_3086_);
v_it_x27_3088_ = v_reuseFailAlloc_3090_;
goto v_reusejp_3087_;
}
v_reusejp_3087_:
{
lean_object* v___x_3089_; 
v___x_3089_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v_pos_3000_ = v_it_x27_3088_;
v_res_3001_ = v___x_3089_;
goto v___jp_2999_;
}
}
}
}
else
{
lean_object* v___x_3094_; 
v___x_3094_ = lean_box(0);
lean_inc(v_snd_2950_);
v_pos_3059_ = v_a_2907_;
v_fst_3060_ = v_fst_2949_;
v_snd_3061_ = v_snd_2950_;
v_err_3062_ = v___x_3094_;
goto v___jp_3058_;
}
v___jp_2908_:
{
lean_object* v___x_2911_; lean_object* v___x_2912_; lean_object* v___x_2913_; lean_object* v___x_2914_; lean_object* v___x_2915_; lean_object* v___x_2916_; lean_object* v___x_2917_; 
v___x_2911_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__0));
v___x_2912_ = l_Int_repr(v___y_2910_);
lean_dec(v___y_2910_);
v___x_2913_ = lean_string_append(v___x_2911_, v___x_2912_);
lean_dec_ref(v___x_2912_);
v___x_2914_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__1));
v___x_2915_ = lean_string_append(v___x_2913_, v___x_2914_);
v___x_2916_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2916_, 0, v___x_2915_);
v___x_2917_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2917_, 0, v___y_2909_);
lean_ctor_set(v___x_2917_, 1, v___x_2916_);
return v___x_2917_;
}
v___jp_2918_:
{
lean_object* v___x_2923_; lean_object* v___x_2924_; lean_object* v___x_2925_; 
v___x_2923_ = lean_int_add(v___y_2919_, v___y_2922_);
lean_dec(v___y_2922_);
lean_dec(v___y_2919_);
v___x_2924_ = lean_int_mul(v___x_2923_, v___y_2920_);
lean_dec(v___x_2923_);
v___x_2925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2925_, 0, v___y_2921_);
lean_ctor_set(v___x_2925_, 1, v___x_2924_);
return v___x_2925_;
}
v___jp_2926_:
{
lean_object* v___x_2934_; lean_object* v___x_2935_; lean_object* v___x_2936_; 
v___x_2934_ = lean_nat_to_int(v___y_2931_);
v___x_2935_ = lean_int_mul(v___y_2933_, v___x_2934_);
lean_dec(v___x_2934_);
lean_dec(v___y_2933_);
v___x_2936_ = lean_int_add(v___y_2928_, v___x_2935_);
lean_dec(v___x_2935_);
lean_dec(v___y_2928_);
if (lean_obj_tag(v___y_2927_) == 0)
{
lean_inc(v___y_2929_);
v___y_2919_ = v___x_2936_;
v___y_2920_ = v___y_2930_;
v___y_2921_ = v___y_2932_;
v___y_2922_ = v___y_2929_;
goto v___jp_2918_;
}
else
{
lean_object* v_val_2937_; 
v_val_2937_ = lean_ctor_get(v___y_2927_, 0);
lean_inc(v_val_2937_);
lean_dec_ref_known(v___y_2927_, 1);
v___y_2919_ = v___x_2936_;
v___y_2920_ = v___y_2930_;
v___y_2921_ = v___y_2932_;
v___y_2922_ = v_val_2937_;
goto v___jp_2918_;
}
}
v___jp_2938_:
{
lean_object* v___x_2946_; lean_object* v___x_2947_; 
v___x_2946_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__2, &l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__2_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__2);
v___x_2947_ = lean_int_mul(v___y_2944_, v___x_2946_);
lean_dec(v___y_2944_);
if (lean_obj_tag(v___y_2940_) == 0)
{
lean_inc(v___y_2941_);
v___y_2927_ = v___y_2939_;
v___y_2928_ = v___x_2947_;
v___y_2929_ = v___y_2941_;
v___y_2930_ = v___y_2943_;
v___y_2931_ = v___y_2942_;
v___y_2932_ = v___y_2945_;
v___y_2933_ = v___y_2941_;
goto v___jp_2926_;
}
else
{
lean_object* v_val_2948_; 
v_val_2948_ = lean_ctor_get(v___y_2940_, 0);
lean_inc(v_val_2948_);
lean_dec_ref_known(v___y_2940_, 1);
v___y_2927_ = v___y_2939_;
v___y_2928_ = v___x_2947_;
v___y_2929_ = v___y_2941_;
v___y_2930_ = v___y_2943_;
v___y_2931_ = v___y_2942_;
v___y_2932_ = v___y_2945_;
v___y_2933_ = v_val_2948_;
goto v___jp_2926_;
}
}
v___jp_2954_:
{
lean_object* v___x_2961_; lean_object* v___x_2962_; 
v___x_2961_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__4, &l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__4_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__4);
v___x_2962_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__2(v___y_2952_, v___f_2953_, v___x_2961_, v_withSeconds_2905_, v___y_2960_);
if (lean_obj_tag(v___x_2962_) == 0)
{
lean_object* v_res_2963_; 
v_res_2963_ = lean_ctor_get(v___x_2962_, 1);
lean_inc(v_res_2963_);
if (lean_obj_tag(v_res_2963_) == 0)
{
lean_object* v_pos_2964_; 
v_pos_2964_ = lean_ctor_get(v___x_2962_, 0);
lean_inc(v_pos_2964_);
lean_dec_ref_known(v___x_2962_, 2);
v___y_2939_ = v_res_2963_;
v___y_2940_ = v___y_2955_;
v___y_2941_ = v___y_2956_;
v___y_2942_ = v___y_2958_;
v___y_2943_ = v___y_2957_;
v___y_2944_ = v___y_2959_;
v___y_2945_ = v_pos_2964_;
goto v___jp_2938_;
}
else
{
lean_object* v_pos_2965_; lean_object* v___x_2967_; uint8_t v_isShared_2968_; uint8_t v_isSharedCheck_2988_; 
v_pos_2965_ = lean_ctor_get(v___x_2962_, 0);
v_isSharedCheck_2988_ = !lean_is_exclusive(v___x_2962_);
if (v_isSharedCheck_2988_ == 0)
{
lean_object* v_unused_2989_; 
v_unused_2989_ = lean_ctor_get(v___x_2962_, 1);
lean_dec(v_unused_2989_);
v___x_2967_ = v___x_2962_;
v_isShared_2968_ = v_isSharedCheck_2988_;
goto v_resetjp_2966_;
}
else
{
lean_inc(v_pos_2965_);
lean_dec(v___x_2962_);
v___x_2967_ = lean_box(0);
v_isShared_2968_ = v_isSharedCheck_2988_;
goto v_resetjp_2966_;
}
v_resetjp_2966_:
{
lean_object* v_val_2969_; lean_object* v___x_2970_; uint8_t v___x_2971_; 
v_val_2969_ = lean_ctor_get(v_res_2963_, 0);
v___x_2970_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__5, &l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__5_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__5);
v___x_2971_ = lean_int_dec_lt(v___x_2970_, v_val_2969_);
if (v___x_2971_ == 0)
{
lean_del_object(v___x_2967_);
v___y_2939_ = v_res_2963_;
v___y_2940_ = v___y_2955_;
v___y_2941_ = v___y_2956_;
v___y_2942_ = v___y_2958_;
v___y_2943_ = v___y_2957_;
v___y_2944_ = v___y_2959_;
v___y_2945_ = v_pos_2965_;
goto v___jp_2938_;
}
else
{
lean_object* v___x_2973_; uint8_t v_isShared_2974_; uint8_t v_isSharedCheck_2986_; 
lean_inc(v_val_2969_);
lean_dec(v___y_2959_);
lean_dec(v___y_2958_);
lean_dec(v___y_2955_);
v_isSharedCheck_2986_ = !lean_is_exclusive(v_res_2963_);
if (v_isSharedCheck_2986_ == 0)
{
lean_object* v_unused_2987_; 
v_unused_2987_ = lean_ctor_get(v_res_2963_, 0);
lean_dec(v_unused_2987_);
v___x_2973_ = v_res_2963_;
v_isShared_2974_ = v_isSharedCheck_2986_;
goto v_resetjp_2972_;
}
else
{
lean_dec(v_res_2963_);
v___x_2973_ = lean_box(0);
v_isShared_2974_ = v_isSharedCheck_2986_;
goto v_resetjp_2972_;
}
v_resetjp_2972_:
{
lean_object* v___x_2975_; lean_object* v___x_2976_; lean_object* v___x_2977_; lean_object* v___x_2978_; lean_object* v___x_2979_; lean_object* v___x_2981_; 
v___x_2975_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__6));
v___x_2976_ = l_Int_repr(v_val_2969_);
lean_dec(v_val_2969_);
v___x_2977_ = lean_string_append(v___x_2975_, v___x_2976_);
lean_dec_ref(v___x_2976_);
v___x_2978_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__7));
v___x_2979_ = lean_string_append(v___x_2977_, v___x_2978_);
if (v_isShared_2974_ == 0)
{
lean_ctor_set(v___x_2973_, 0, v___x_2979_);
v___x_2981_ = v___x_2973_;
goto v_reusejp_2980_;
}
else
{
lean_object* v_reuseFailAlloc_2985_; 
v_reuseFailAlloc_2985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2985_, 0, v___x_2979_);
v___x_2981_ = v_reuseFailAlloc_2985_;
goto v_reusejp_2980_;
}
v_reusejp_2980_:
{
lean_object* v___x_2983_; 
if (v_isShared_2968_ == 0)
{
lean_ctor_set_tag(v___x_2967_, 1);
lean_ctor_set(v___x_2967_, 1, v___x_2981_);
v___x_2983_ = v___x_2967_;
goto v_reusejp_2982_;
}
else
{
lean_object* v_reuseFailAlloc_2984_; 
v_reuseFailAlloc_2984_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2984_, 0, v_pos_2965_);
lean_ctor_set(v_reuseFailAlloc_2984_, 1, v___x_2981_);
v___x_2983_ = v_reuseFailAlloc_2984_;
goto v_reusejp_2982_;
}
v_reusejp_2982_:
{
return v___x_2983_;
}
}
}
}
}
}
}
else
{
lean_object* v_pos_2990_; lean_object* v_err_2991_; lean_object* v___x_2993_; uint8_t v_isShared_2994_; uint8_t v_isSharedCheck_2998_; 
lean_dec(v___y_2959_);
lean_dec(v___y_2958_);
lean_dec(v___y_2955_);
v_pos_2990_ = lean_ctor_get(v___x_2962_, 0);
v_err_2991_ = lean_ctor_get(v___x_2962_, 1);
v_isSharedCheck_2998_ = !lean_is_exclusive(v___x_2962_);
if (v_isSharedCheck_2998_ == 0)
{
v___x_2993_ = v___x_2962_;
v_isShared_2994_ = v_isSharedCheck_2998_;
goto v_resetjp_2992_;
}
else
{
lean_inc(v_err_2991_);
lean_inc(v_pos_2990_);
lean_dec(v___x_2962_);
v___x_2993_ = lean_box(0);
v_isShared_2994_ = v_isSharedCheck_2998_;
goto v_resetjp_2992_;
}
v_resetjp_2992_:
{
lean_object* v___x_2996_; 
if (v_isShared_2994_ == 0)
{
v___x_2996_ = v___x_2993_;
goto v_reusejp_2995_;
}
else
{
lean_object* v_reuseFailAlloc_2997_; 
v_reuseFailAlloc_2997_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2997_, 0, v_pos_2990_);
lean_ctor_set(v_reuseFailAlloc_2997_, 1, v_err_2991_);
v___x_2996_ = v_reuseFailAlloc_2997_;
goto v_reusejp_2995_;
}
v_reusejp_2995_:
{
return v___x_2996_;
}
}
}
}
v___jp_2999_:
{
lean_object* v___x_3002_; 
v___x_3002_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseOneOrTwoNum(v_pos_3000_);
if (lean_obj_tag(v___x_3002_) == 0)
{
lean_object* v_pos_3003_; lean_object* v_res_3004_; lean_object* v___x_3005_; lean_object* v___x_3006_; uint8_t v___x_3007_; 
v_pos_3003_ = lean_ctor_get(v___x_3002_, 0);
lean_inc(v_pos_3003_);
v_res_3004_ = lean_ctor_get(v___x_3002_, 1);
lean_inc(v_res_3004_);
lean_dec_ref_known(v___x_3002_, 2);
v___x_3005_ = lean_nat_to_int(v_res_3004_);
v___x_3006_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___x_3007_ = lean_int_dec_lt(v___x_3005_, v___x_3006_);
if (v___x_3007_ == 0)
{
lean_object* v___x_3008_; uint8_t v___x_3009_; 
v___x_3008_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__8, &l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__8_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__8);
v___x_3009_ = lean_int_dec_lt(v___x_3008_, v___x_3005_);
if (v___x_3009_ == 0)
{
lean_object* v___x_3010_; lean_object* v___x_3011_; lean_object* v___x_3012_; 
v___x_3010_ = lean_unsigned_to_nat(60u);
v___x_3011_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__9, &l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__9_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__9);
lean_inc_ref(v___y_2952_);
v___x_3012_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__2(v___y_2952_, v___f_2953_, v___x_3011_, v_withMinutes_2904_, v_pos_3003_);
if (lean_obj_tag(v___x_3012_) == 0)
{
lean_object* v_res_3013_; 
v_res_3013_ = lean_ctor_get(v___x_3012_, 1);
lean_inc(v_res_3013_);
if (lean_obj_tag(v_res_3013_) == 0)
{
lean_object* v_pos_3014_; 
v_pos_3014_ = lean_ctor_get(v___x_3012_, 0);
lean_inc(v_pos_3014_);
lean_dec_ref_known(v___x_3012_, 2);
v___y_2955_ = v_res_3013_;
v___y_2956_ = v___x_3006_;
v___y_2957_ = v_res_3001_;
v___y_2958_ = v___x_3010_;
v___y_2959_ = v___x_3005_;
v___y_2960_ = v_pos_3014_;
goto v___jp_2954_;
}
else
{
lean_object* v_pos_3015_; lean_object* v___x_3017_; uint8_t v_isShared_3018_; uint8_t v_isSharedCheck_3038_; 
v_pos_3015_ = lean_ctor_get(v___x_3012_, 0);
v_isSharedCheck_3038_ = !lean_is_exclusive(v___x_3012_);
if (v_isSharedCheck_3038_ == 0)
{
lean_object* v_unused_3039_; 
v_unused_3039_ = lean_ctor_get(v___x_3012_, 1);
lean_dec(v_unused_3039_);
v___x_3017_ = v___x_3012_;
v_isShared_3018_ = v_isSharedCheck_3038_;
goto v_resetjp_3016_;
}
else
{
lean_inc(v_pos_3015_);
lean_dec(v___x_3012_);
v___x_3017_ = lean_box(0);
v_isShared_3018_ = v_isSharedCheck_3038_;
goto v_resetjp_3016_;
}
v_resetjp_3016_:
{
lean_object* v_val_3019_; lean_object* v___x_3020_; uint8_t v___x_3021_; 
v_val_3019_ = lean_ctor_get(v_res_3013_, 0);
v___x_3020_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__5, &l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__5_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__5);
v___x_3021_ = lean_int_dec_lt(v___x_3020_, v_val_3019_);
if (v___x_3021_ == 0)
{
lean_del_object(v___x_3017_);
v___y_2955_ = v_res_3013_;
v___y_2956_ = v___x_3006_;
v___y_2957_ = v_res_3001_;
v___y_2958_ = v___x_3010_;
v___y_2959_ = v___x_3005_;
v___y_2960_ = v_pos_3015_;
goto v___jp_2954_;
}
else
{
lean_object* v___x_3023_; uint8_t v_isShared_3024_; uint8_t v_isSharedCheck_3036_; 
lean_inc(v_val_3019_);
lean_dec(v___x_3005_);
lean_dec_ref(v___y_2952_);
v_isSharedCheck_3036_ = !lean_is_exclusive(v_res_3013_);
if (v_isSharedCheck_3036_ == 0)
{
lean_object* v_unused_3037_; 
v_unused_3037_ = lean_ctor_get(v_res_3013_, 0);
lean_dec(v_unused_3037_);
v___x_3023_ = v_res_3013_;
v_isShared_3024_ = v_isSharedCheck_3036_;
goto v_resetjp_3022_;
}
else
{
lean_dec(v_res_3013_);
v___x_3023_ = lean_box(0);
v_isShared_3024_ = v_isSharedCheck_3036_;
goto v_resetjp_3022_;
}
v_resetjp_3022_:
{
lean_object* v___x_3025_; lean_object* v___x_3026_; lean_object* v___x_3027_; lean_object* v___x_3028_; lean_object* v___x_3029_; lean_object* v___x_3031_; 
v___x_3025_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__10));
v___x_3026_ = l_Int_repr(v_val_3019_);
lean_dec(v_val_3019_);
v___x_3027_ = lean_string_append(v___x_3025_, v___x_3026_);
lean_dec_ref(v___x_3026_);
v___x_3028_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__7));
v___x_3029_ = lean_string_append(v___x_3027_, v___x_3028_);
if (v_isShared_3024_ == 0)
{
lean_ctor_set(v___x_3023_, 0, v___x_3029_);
v___x_3031_ = v___x_3023_;
goto v_reusejp_3030_;
}
else
{
lean_object* v_reuseFailAlloc_3035_; 
v_reuseFailAlloc_3035_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3035_, 0, v___x_3029_);
v___x_3031_ = v_reuseFailAlloc_3035_;
goto v_reusejp_3030_;
}
v_reusejp_3030_:
{
lean_object* v___x_3033_; 
if (v_isShared_3018_ == 0)
{
lean_ctor_set_tag(v___x_3017_, 1);
lean_ctor_set(v___x_3017_, 1, v___x_3031_);
v___x_3033_ = v___x_3017_;
goto v_reusejp_3032_;
}
else
{
lean_object* v_reuseFailAlloc_3034_; 
v_reuseFailAlloc_3034_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3034_, 0, v_pos_3015_);
lean_ctor_set(v_reuseFailAlloc_3034_, 1, v___x_3031_);
v___x_3033_ = v_reuseFailAlloc_3034_;
goto v_reusejp_3032_;
}
v_reusejp_3032_:
{
return v___x_3033_;
}
}
}
}
}
}
}
else
{
lean_object* v_pos_3040_; lean_object* v_err_3041_; lean_object* v___x_3043_; uint8_t v_isShared_3044_; uint8_t v_isSharedCheck_3048_; 
lean_dec(v___x_3005_);
lean_dec_ref(v___y_2952_);
v_pos_3040_ = lean_ctor_get(v___x_3012_, 0);
v_err_3041_ = lean_ctor_get(v___x_3012_, 1);
v_isSharedCheck_3048_ = !lean_is_exclusive(v___x_3012_);
if (v_isSharedCheck_3048_ == 0)
{
v___x_3043_ = v___x_3012_;
v_isShared_3044_ = v_isSharedCheck_3048_;
goto v_resetjp_3042_;
}
else
{
lean_inc(v_err_3041_);
lean_inc(v_pos_3040_);
lean_dec(v___x_3012_);
v___x_3043_ = lean_box(0);
v_isShared_3044_ = v_isSharedCheck_3048_;
goto v_resetjp_3042_;
}
v_resetjp_3042_:
{
lean_object* v___x_3046_; 
if (v_isShared_3044_ == 0)
{
v___x_3046_ = v___x_3043_;
goto v_reusejp_3045_;
}
else
{
lean_object* v_reuseFailAlloc_3047_; 
v_reuseFailAlloc_3047_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3047_, 0, v_pos_3040_);
lean_ctor_set(v_reuseFailAlloc_3047_, 1, v_err_3041_);
v___x_3046_ = v_reuseFailAlloc_3047_;
goto v_reusejp_3045_;
}
v_reusejp_3045_:
{
return v___x_3046_;
}
}
}
}
else
{
lean_dec_ref(v___y_2952_);
v___y_2909_ = v_pos_3003_;
v___y_2910_ = v___x_3005_;
goto v___jp_2908_;
}
}
else
{
lean_dec_ref(v___y_2952_);
v___y_2909_ = v_pos_3003_;
v___y_2910_ = v___x_3005_;
goto v___jp_2908_;
}
}
else
{
lean_object* v_pos_3049_; lean_object* v_err_3050_; lean_object* v___x_3052_; uint8_t v_isShared_3053_; uint8_t v_isSharedCheck_3057_; 
lean_dec_ref(v___y_2952_);
v_pos_3049_ = lean_ctor_get(v___x_3002_, 0);
v_err_3050_ = lean_ctor_get(v___x_3002_, 1);
v_isSharedCheck_3057_ = !lean_is_exclusive(v___x_3002_);
if (v_isSharedCheck_3057_ == 0)
{
v___x_3052_ = v___x_3002_;
v_isShared_3053_ = v_isSharedCheck_3057_;
goto v_resetjp_3051_;
}
else
{
lean_inc(v_err_3050_);
lean_inc(v_pos_3049_);
lean_dec(v___x_3002_);
v___x_3052_ = lean_box(0);
v_isShared_3053_ = v_isSharedCheck_3057_;
goto v_resetjp_3051_;
}
v_resetjp_3051_:
{
lean_object* v___x_3055_; 
if (v_isShared_3053_ == 0)
{
v___x_3055_ = v___x_3052_;
goto v_reusejp_3054_;
}
else
{
lean_object* v_reuseFailAlloc_3056_; 
v_reuseFailAlloc_3056_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3056_, 0, v_pos_3049_);
lean_ctor_set(v_reuseFailAlloc_3056_, 1, v_err_3050_);
v___x_3055_ = v_reuseFailAlloc_3056_;
goto v_reusejp_3054_;
}
v_reusejp_3054_:
{
return v___x_3055_;
}
}
}
}
v___jp_3058_:
{
uint8_t v_decide_3063_; 
v_decide_3063_ = lean_nat_dec_eq(v_snd_2950_, v_snd_3061_);
lean_dec(v_snd_2950_);
if (v_decide_3063_ == 0)
{
lean_object* v___x_3064_; 
lean_dec(v_snd_3061_);
lean_dec(v_fst_3060_);
lean_dec_ref(v___y_2952_);
lean_inc(v_err_3062_);
v___x_3064_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3064_, 0, v_pos_3059_);
lean_ctor_set(v___x_3064_, 1, v_err_3062_);
return v___x_3064_;
}
else
{
lean_object* v___x_3065_; uint8_t v_decide_3066_; 
v___x_3065_ = lean_string_utf8_byte_size(v_fst_3060_);
v_decide_3066_ = lean_nat_dec_eq(v_snd_3061_, v___x_3065_);
if (v_decide_3066_ == 0)
{
uint32_t v___x_3067_; uint32_t v_c_3068_; uint8_t v___x_3069_; 
v___x_3067_ = 45;
v_c_3068_ = lean_string_utf8_get_fast(v_fst_3060_, v_snd_3061_);
v___x_3069_ = lean_uint32_dec_eq(v_c_3068_, v___x_3067_);
if (v___x_3069_ == 0)
{
lean_object* v___x_3070_; lean_object* v___x_3071_; 
lean_dec(v_snd_3061_);
lean_dec(v_fst_3060_);
lean_dec_ref(v___y_2952_);
v___x_3070_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear___closed__3));
v___x_3071_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3071_, 0, v_pos_3059_);
lean_ctor_set(v___x_3071_, 1, v___x_3070_);
return v___x_3071_;
}
else
{
lean_object* v___x_3072_; lean_object* v_it_x27_3073_; lean_object* v___x_3074_; 
lean_dec_ref(v_pos_3059_);
v___x_3072_ = lean_string_utf8_next_fast(v_fst_3060_, v_snd_3061_);
lean_dec(v_snd_3061_);
v_it_x27_3073_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_3073_, 0, v_fst_3060_);
lean_ctor_set(v_it_x27_3073_, 1, v___x_3072_);
v___x_3074_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_monthIndex___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_monthIndex___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_monthIndex___closed__0);
v_pos_3000_ = v_it_x27_3073_;
v_res_3001_ = v___x_3074_;
goto v___jp_2999_;
}
}
else
{
lean_object* v___x_3075_; lean_object* v___x_3076_; 
lean_dec(v_snd_3061_);
lean_dec(v_fst_3060_);
lean_dec_ref(v___y_2952_);
v___x_3075_ = lean_box(0);
v___x_3076_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3076_, 0, v_pos_3059_);
lean_ctor_set(v___x_3076_, 1, v___x_3075_);
return v___x_3076_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___boxed(lean_object* v_withMinutes_3095_, lean_object* v_withSeconds_3096_, lean_object* v_withColon_3097_, lean_object* v_a_3098_){
_start:
{
uint8_t v_withMinutes_boxed_3099_; uint8_t v_withSeconds_boxed_3100_; uint8_t v_withColon_boxed_3101_; lean_object* v_res_3102_; 
v_withMinutes_boxed_3099_ = lean_unbox(v_withMinutes_3095_);
v_withSeconds_boxed_3100_ = lean_unbox(v_withSeconds_3096_);
v_withColon_boxed_3101_ = lean_unbox(v_withColon_3097_);
v_res_3102_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset(v_withMinutes_boxed_3099_, v_withSeconds_boxed_3100_, v_withColon_boxed_3101_, v_a_3098_);
return v_res_3102_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffsetX(uint8_t v_x_3103_, lean_object* v_a_3104_){
_start:
{
lean_object* v___y_3106_; 
switch(v_x_3103_)
{
case 0:
{
uint8_t v___x_3111_; uint8_t v___x_3112_; uint8_t v___x_3113_; lean_object* v___x_3114_; 
v___x_3111_ = 2;
v___x_3112_ = 1;
v___x_3113_ = 0;
v___x_3114_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset(v___x_3111_, v___x_3112_, v___x_3113_, v_a_3104_);
return v___x_3114_;
}
case 1:
{
uint8_t v___x_3115_; uint8_t v___x_3116_; uint8_t v___x_3117_; lean_object* v___x_3118_; 
v___x_3115_ = 0;
v___x_3116_ = 1;
v___x_3117_ = 0;
v___x_3118_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset(v___x_3115_, v___x_3116_, v___x_3117_, v_a_3104_);
return v___x_3118_;
}
case 3:
{
uint8_t v___x_3119_; uint8_t v___x_3120_; uint8_t v___x_3121_; lean_object* v___x_3122_; 
v___x_3119_ = 0;
v___x_3120_ = 2;
v___x_3121_ = 0;
v___x_3122_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset(v___x_3119_, v___x_3120_, v___x_3121_, v_a_3104_);
return v___x_3122_;
}
default: 
{
v___y_3106_ = v_a_3104_;
goto v___jp_3105_;
}
}
v___jp_3105_:
{
uint8_t v___x_3107_; uint8_t v___x_3108_; uint8_t v___x_3109_; lean_object* v___x_3110_; 
v___x_3107_ = 0;
v___x_3108_ = 2;
v___x_3109_ = 1;
v___x_3110_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset(v___x_3107_, v___x_3108_, v___x_3109_, v___y_3106_);
return v___x_3110_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseOffsetX___boxed(lean_object* v_x_3123_, lean_object* v_a_3124_){
_start:
{
uint8_t v_x_88__boxed_3125_; lean_object* v_res_3126_; 
v_x_88__boxed_3125_ = lean_unbox(v_x_3123_);
v_res_3126_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseOffsetX(v_x_88__boxed_3125_, v_a_3124_);
return v_res_3126_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseGmtOffset(uint8_t v_minutes_3127_, lean_object* v_a_3128_){
_start:
{
lean_object* v___x_3129_; lean_object* v___x_3130_; 
v___x_3129_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_formatGmtOffset___closed__0));
v___x_3130_ = l_Std_Internal_Parsec_String_pstring(v___x_3129_, v_a_3128_);
if (lean_obj_tag(v___x_3130_) == 0)
{
lean_object* v_pos_3131_; uint8_t v___x_3132_; uint8_t v___x_3133_; lean_object* v___x_3134_; 
v_pos_3131_ = lean_ctor_get(v___x_3130_, 0);
lean_inc_n(v_pos_3131_, 2);
lean_dec_ref_known(v___x_3130_, 2);
v___x_3132_ = 2;
v___x_3133_ = 1;
v___x_3134_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset(v_minutes_3127_, v___x_3132_, v___x_3133_, v_pos_3131_);
if (lean_obj_tag(v___x_3134_) == 0)
{
lean_dec(v_pos_3131_);
return v___x_3134_;
}
else
{
lean_object* v_pos_3135_; lean_object* v_snd_3136_; lean_object* v_snd_3137_; uint8_t v_decide_3138_; 
v_pos_3135_ = lean_ctor_get(v___x_3134_, 0);
v_snd_3136_ = lean_ctor_get(v_pos_3131_, 1);
lean_inc(v_snd_3136_);
lean_dec(v_pos_3131_);
v_snd_3137_ = lean_ctor_get(v_pos_3135_, 1);
v_decide_3138_ = lean_nat_dec_eq(v_snd_3136_, v_snd_3137_);
lean_dec(v_snd_3136_);
if (v_decide_3138_ == 0)
{
return v___x_3134_;
}
else
{
lean_object* v___x_3140_; uint8_t v_isShared_3141_; uint8_t v_isSharedCheck_3146_; 
lean_inc(v_pos_3135_);
v_isSharedCheck_3146_ = !lean_is_exclusive(v___x_3134_);
if (v_isSharedCheck_3146_ == 0)
{
lean_object* v_unused_3147_; lean_object* v_unused_3148_; 
v_unused_3147_ = lean_ctor_get(v___x_3134_, 1);
lean_dec(v_unused_3147_);
v_unused_3148_ = lean_ctor_get(v___x_3134_, 0);
lean_dec(v_unused_3148_);
v___x_3140_ = v___x_3134_;
v_isShared_3141_ = v_isSharedCheck_3146_;
goto v_resetjp_3139_;
}
else
{
lean_dec(v___x_3134_);
v___x_3140_ = lean_box(0);
v_isShared_3141_ = v_isSharedCheck_3146_;
goto v_resetjp_3139_;
}
v_resetjp_3139_:
{
lean_object* v___x_3142_; lean_object* v___x_3144_; 
v___x_3142_ = l_Std_Time_TimeZone_Offset_zero;
if (v_isShared_3141_ == 0)
{
lean_ctor_set_tag(v___x_3140_, 0);
lean_ctor_set(v___x_3140_, 1, v___x_3142_);
v___x_3144_ = v___x_3140_;
goto v_reusejp_3143_;
}
else
{
lean_object* v_reuseFailAlloc_3145_; 
v_reuseFailAlloc_3145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3145_, 0, v_pos_3135_);
lean_ctor_set(v_reuseFailAlloc_3145_, 1, v___x_3142_);
v___x_3144_ = v_reuseFailAlloc_3145_;
goto v_reusejp_3143_;
}
v_reusejp_3143_:
{
return v___x_3144_;
}
}
}
}
}
else
{
lean_object* v_pos_3149_; lean_object* v_err_3150_; lean_object* v___x_3152_; uint8_t v_isShared_3153_; uint8_t v_isSharedCheck_3157_; 
v_pos_3149_ = lean_ctor_get(v___x_3130_, 0);
v_err_3150_ = lean_ctor_get(v___x_3130_, 1);
v_isSharedCheck_3157_ = !lean_is_exclusive(v___x_3130_);
if (v_isSharedCheck_3157_ == 0)
{
v___x_3152_ = v___x_3130_;
v_isShared_3153_ = v_isSharedCheck_3157_;
goto v_resetjp_3151_;
}
else
{
lean_inc(v_err_3150_);
lean_inc(v_pos_3149_);
lean_dec(v___x_3130_);
v___x_3152_ = lean_box(0);
v_isShared_3153_ = v_isSharedCheck_3157_;
goto v_resetjp_3151_;
}
v_resetjp_3151_:
{
lean_object* v___x_3155_; 
if (v_isShared_3153_ == 0)
{
v___x_3155_ = v___x_3152_;
goto v_reusejp_3154_;
}
else
{
lean_object* v_reuseFailAlloc_3156_; 
v_reuseFailAlloc_3156_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3156_, 0, v_pos_3149_);
lean_ctor_set(v_reuseFailAlloc_3156_, 1, v_err_3150_);
v___x_3155_ = v_reuseFailAlloc_3156_;
goto v_reusejp_3154_;
}
v_reusejp_3154_:
{
return v___x_3155_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseGmtOffset___boxed(lean_object* v_minutes_3158_, lean_object* v_a_3159_){
_start:
{
uint8_t v_minutes_boxed_3160_; lean_object* v_res_3161_; 
v_minutes_boxed_3160_ = lean_unbox(v_minutes_3158_);
v_res_3161_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseGmtOffset(v_minutes_boxed_3160_, v_a_3159_);
return v_res_3161_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Time_Format_Basic_0__Std_Time_isNumericModifier(lean_object* v_x_3162_){
_start:
{
switch(lean_obj_tag(v_x_3162_))
{
case 1:
{
uint8_t v___x_3163_; 
v___x_3163_ = 1;
return v___x_3163_;
}
case 2:
{
uint8_t v___x_3164_; 
v___x_3164_ = 1;
return v___x_3164_;
}
case 3:
{
uint8_t v___x_3165_; 
v___x_3165_ = 1;
return v___x_3165_;
}
case 4:
{
lean_object* v_presentation_3166_; 
v_presentation_3166_ = lean_ctor_get(v_x_3162_, 0);
if (lean_obj_tag(v_presentation_3166_) == 0)
{
uint8_t v___x_3167_; 
v___x_3167_ = 1;
return v___x_3167_;
}
else
{
uint8_t v___x_3168_; 
v___x_3168_ = 0;
return v___x_3168_;
}
}
case 5:
{
lean_object* v_presentation_3169_; 
v_presentation_3169_ = lean_ctor_get(v_x_3162_, 0);
if (lean_obj_tag(v_presentation_3169_) == 0)
{
uint8_t v___x_3170_; 
v___x_3170_ = 1;
return v___x_3170_;
}
else
{
uint8_t v___x_3171_; 
v___x_3171_ = 0;
return v___x_3171_;
}
}
case 6:
{
uint8_t v___x_3172_; 
v___x_3172_ = 1;
return v___x_3172_;
}
case 7:
{
lean_object* v_presentation_3173_; 
v_presentation_3173_ = lean_ctor_get(v_x_3162_, 0);
if (lean_obj_tag(v_presentation_3173_) == 0)
{
uint8_t v___x_3174_; 
v___x_3174_ = 1;
return v___x_3174_;
}
else
{
uint8_t v___x_3175_; 
v___x_3175_ = 0;
return v___x_3175_;
}
}
case 8:
{
lean_object* v_presentation_3176_; 
v_presentation_3176_ = lean_ctor_get(v_x_3162_, 0);
if (lean_obj_tag(v_presentation_3176_) == 0)
{
uint8_t v___x_3177_; 
v___x_3177_ = 1;
return v___x_3177_;
}
else
{
uint8_t v___x_3178_; 
v___x_3178_ = 0;
return v___x_3178_;
}
}
case 9:
{
uint8_t v___x_3179_; 
v___x_3179_ = 1;
return v___x_3179_;
}
case 10:
{
uint8_t v___x_3180_; 
v___x_3180_ = 1;
return v___x_3180_;
}
case 11:
{
uint8_t v___x_3181_; 
v___x_3181_ = 1;
return v___x_3181_;
}
case 13:
{
lean_object* v_presentation_3182_; 
v_presentation_3182_ = lean_ctor_get(v_x_3162_, 0);
if (lean_obj_tag(v_presentation_3182_) == 0)
{
uint8_t v___x_3183_; 
v___x_3183_ = 1;
return v___x_3183_;
}
else
{
uint8_t v___x_3184_; 
v___x_3184_ = 0;
return v___x_3184_;
}
}
case 14:
{
lean_object* v_presentation_3185_; 
v_presentation_3185_ = lean_ctor_get(v_x_3162_, 0);
if (lean_obj_tag(v_presentation_3185_) == 0)
{
uint8_t v___x_3186_; 
v___x_3186_ = 1;
return v___x_3186_;
}
else
{
uint8_t v___x_3187_; 
v___x_3187_ = 0;
return v___x_3187_;
}
}
case 15:
{
uint8_t v___x_3188_; 
v___x_3188_ = 1;
return v___x_3188_;
}
case 19:
{
uint8_t v___x_3189_; 
v___x_3189_ = 1;
return v___x_3189_;
}
case 20:
{
uint8_t v___x_3190_; 
v___x_3190_ = 1;
return v___x_3190_;
}
case 21:
{
uint8_t v___x_3191_; 
v___x_3191_ = 1;
return v___x_3191_;
}
case 22:
{
uint8_t v___x_3192_; 
v___x_3192_ = 1;
return v___x_3192_;
}
case 23:
{
uint8_t v___x_3193_; 
v___x_3193_ = 1;
return v___x_3193_;
}
case 24:
{
uint8_t v___x_3194_; 
v___x_3194_ = 1;
return v___x_3194_;
}
case 25:
{
uint8_t v___x_3195_; 
v___x_3195_ = 1;
return v___x_3195_;
}
case 26:
{
uint8_t v___x_3196_; 
v___x_3196_ = 1;
return v___x_3196_;
}
case 27:
{
uint8_t v___x_3197_; 
v___x_3197_ = 1;
return v___x_3197_;
}
case 28:
{
uint8_t v___x_3198_; 
v___x_3198_ = 1;
return v___x_3198_;
}
default: 
{
uint8_t v___x_3199_; 
v___x_3199_ = 0;
return v___x_3199_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_isNumericModifier___boxed(lean_object* v_x_3200_){
_start:
{
uint8_t v_res_3201_; lean_object* v_r_3202_; 
v_res_3201_ = l___private_Std_Time_Format_Basic_0__Std_Time_isNumericModifier(v_x_3200_);
lean_dec_ref(v_x_3200_);
v_r_3202_ = lean_box(v_res_3201_);
return v_r_3202_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_fixedDigits_covering(lean_object* v_digits_3203_, lean_object* v_p_3204_){
_start:
{
uint8_t v___x_3205_; 
v___x_3205_ = lean_nat_dec_le(v_digits_3203_, v_p_3204_);
if (v___x_3205_ == 0)
{
lean_object* v___x_3206_; 
lean_dec(v_p_3204_);
v___x_3206_ = lean_box(0);
return v___x_3206_;
}
else
{
lean_object* v___x_3207_; 
v___x_3207_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3207_, 0, v_p_3204_);
return v___x_3207_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_fixedDigits_covering___boxed(lean_object* v_digits_3208_, lean_object* v_p_3209_){
_start:
{
lean_object* v_res_3210_; 
v_res_3210_ = l___private_Std_Time_Format_Basic_0__Std_Time_fixedDigits_covering(v_digits_3208_, v_p_3209_);
lean_dec(v_digits_3208_);
return v_res_3210_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_fixedDigits(lean_object* v_x_3217_){
_start:
{
lean_object* v_p_3223_; lean_object* v_p_3227_; 
switch(lean_obj_tag(v_x_3217_))
{
case 1:
{
lean_object* v_presentation_3230_; 
v_presentation_3230_ = lean_ctor_get(v_x_3217_, 0);
lean_inc(v_presentation_3230_);
lean_dec_ref_known(v_x_3217_, 1);
switch(lean_obj_tag(v_presentation_3230_))
{
case 1:
{
goto v___jp_3218_;
}
case 2:
{
goto v___jp_3220_;
}
default: 
{
lean_object* v___x_3231_; 
lean_dec(v_presentation_3230_);
v___x_3231_ = lean_box(0);
return v___x_3231_;
}
}
}
case 2:
{
lean_object* v_presentation_3232_; 
v_presentation_3232_ = lean_ctor_get(v_x_3217_, 0);
lean_inc(v_presentation_3232_);
lean_dec_ref_known(v_x_3217_, 1);
switch(lean_obj_tag(v_presentation_3232_))
{
case 1:
{
goto v___jp_3218_;
}
case 2:
{
goto v___jp_3220_;
}
default: 
{
lean_object* v___x_3233_; 
lean_dec(v_presentation_3232_);
v___x_3233_ = lean_box(0);
return v___x_3233_;
}
}
}
case 3:
{
lean_object* v_presentation_3234_; lean_object* v___x_3235_; lean_object* v___x_3236_; 
v_presentation_3234_ = lean_ctor_get(v_x_3217_, 0);
lean_inc(v_presentation_3234_);
lean_dec_ref_known(v_x_3217_, 1);
v___x_3235_ = lean_unsigned_to_nat(3u);
v___x_3236_ = l___private_Std_Time_Format_Basic_0__Std_Time_fixedDigits_covering(v___x_3235_, v_presentation_3234_);
return v___x_3236_;
}
case 4:
{
lean_object* v_presentation_3237_; 
v_presentation_3237_ = lean_ctor_get(v_x_3217_, 0);
lean_inc_ref(v_presentation_3237_);
lean_dec_ref_known(v_x_3217_, 1);
if (lean_obj_tag(v_presentation_3237_) == 0)
{
lean_object* v_val_3238_; 
v_val_3238_ = lean_ctor_get(v_presentation_3237_, 0);
lean_inc(v_val_3238_);
lean_dec_ref_known(v_presentation_3237_, 1);
v_p_3227_ = v_val_3238_;
goto v___jp_3226_;
}
else
{
lean_object* v___x_3239_; 
lean_dec_ref_known(v_presentation_3237_, 1);
v___x_3239_ = lean_box(0);
return v___x_3239_;
}
}
case 5:
{
lean_object* v_presentation_3240_; 
v_presentation_3240_ = lean_ctor_get(v_x_3217_, 0);
lean_inc_ref(v_presentation_3240_);
lean_dec_ref_known(v_x_3217_, 1);
if (lean_obj_tag(v_presentation_3240_) == 0)
{
lean_object* v_val_3241_; 
v_val_3241_ = lean_ctor_get(v_presentation_3240_, 0);
lean_inc(v_val_3241_);
lean_dec_ref_known(v_presentation_3240_, 1);
v_p_3227_ = v_val_3241_;
goto v___jp_3226_;
}
else
{
lean_object* v___x_3242_; 
lean_dec_ref_known(v_presentation_3240_, 1);
v___x_3242_ = lean_box(0);
return v___x_3242_;
}
}
case 6:
{
lean_object* v_presentation_3243_; 
v_presentation_3243_ = lean_ctor_get(v_x_3217_, 0);
lean_inc(v_presentation_3243_);
lean_dec_ref_known(v_x_3217_, 1);
v_p_3227_ = v_presentation_3243_;
goto v___jp_3226_;
}
case 7:
{
lean_object* v_presentation_3244_; 
v_presentation_3244_ = lean_ctor_get(v_x_3217_, 0);
lean_inc_ref(v_presentation_3244_);
lean_dec_ref_known(v_x_3217_, 1);
if (lean_obj_tag(v_presentation_3244_) == 0)
{
lean_object* v_val_3245_; 
v_val_3245_ = lean_ctor_get(v_presentation_3244_, 0);
lean_inc(v_val_3245_);
lean_dec_ref_known(v_presentation_3244_, 1);
v_p_3223_ = v_val_3245_;
goto v___jp_3222_;
}
else
{
lean_object* v___x_3246_; 
lean_dec_ref_known(v_presentation_3244_, 1);
v___x_3246_ = lean_box(0);
return v___x_3246_;
}
}
case 8:
{
lean_object* v_presentation_3247_; 
v_presentation_3247_ = lean_ctor_get(v_x_3217_, 0);
lean_inc_ref(v_presentation_3247_);
lean_dec_ref_known(v_x_3217_, 1);
if (lean_obj_tag(v_presentation_3247_) == 0)
{
lean_object* v_val_3248_; 
v_val_3248_ = lean_ctor_get(v_presentation_3247_, 0);
lean_inc(v_val_3248_);
lean_dec_ref_known(v_presentation_3247_, 1);
v_p_3223_ = v_val_3248_;
goto v___jp_3222_;
}
else
{
lean_object* v___x_3249_; 
lean_dec_ref_known(v_presentation_3247_, 1);
v___x_3249_ = lean_box(0);
return v___x_3249_;
}
}
case 9:
{
lean_object* v_presentation_3250_; 
v_presentation_3250_ = lean_ctor_get(v_x_3217_, 0);
lean_inc(v_presentation_3250_);
lean_dec_ref_known(v_x_3217_, 1);
switch(lean_obj_tag(v_presentation_3250_))
{
case 1:
{
goto v___jp_3218_;
}
case 2:
{
goto v___jp_3220_;
}
default: 
{
lean_object* v___x_3251_; 
lean_dec(v_presentation_3250_);
v___x_3251_ = lean_box(0);
return v___x_3251_;
}
}
}
case 10:
{
lean_object* v_presentation_3252_; 
v_presentation_3252_ = lean_ctor_get(v_x_3217_, 0);
lean_inc(v_presentation_3252_);
lean_dec_ref_known(v_x_3217_, 1);
v_p_3227_ = v_presentation_3252_;
goto v___jp_3226_;
}
case 11:
{
lean_object* v_presentation_3253_; 
v_presentation_3253_ = lean_ctor_get(v_x_3217_, 0);
lean_inc(v_presentation_3253_);
lean_dec_ref_known(v_x_3217_, 1);
v_p_3223_ = v_presentation_3253_;
goto v___jp_3222_;
}
case 13:
{
lean_object* v_presentation_3254_; 
v_presentation_3254_ = lean_ctor_get(v_x_3217_, 0);
lean_inc_ref(v_presentation_3254_);
lean_dec_ref_known(v_x_3217_, 1);
if (lean_obj_tag(v_presentation_3254_) == 0)
{
lean_object* v_val_3255_; 
v_val_3255_ = lean_ctor_get(v_presentation_3254_, 0);
lean_inc(v_val_3255_);
lean_dec_ref_known(v_presentation_3254_, 1);
v_p_3223_ = v_val_3255_;
goto v___jp_3222_;
}
else
{
lean_object* v___x_3256_; 
lean_dec_ref_known(v_presentation_3254_, 1);
v___x_3256_ = lean_box(0);
return v___x_3256_;
}
}
case 14:
{
lean_object* v_presentation_3257_; 
v_presentation_3257_ = lean_ctor_get(v_x_3217_, 0);
lean_inc_ref(v_presentation_3257_);
lean_dec_ref_known(v_x_3217_, 1);
if (lean_obj_tag(v_presentation_3257_) == 0)
{
lean_object* v_val_3258_; 
v_val_3258_ = lean_ctor_get(v_presentation_3257_, 0);
lean_inc(v_val_3258_);
lean_dec_ref_known(v_presentation_3257_, 1);
v_p_3223_ = v_val_3258_;
goto v___jp_3222_;
}
else
{
lean_object* v___x_3259_; 
lean_dec_ref_known(v_presentation_3257_, 1);
v___x_3259_ = lean_box(0);
return v___x_3259_;
}
}
case 15:
{
lean_object* v_presentation_3260_; 
v_presentation_3260_ = lean_ctor_get(v_x_3217_, 0);
lean_inc(v_presentation_3260_);
lean_dec_ref_known(v_x_3217_, 1);
v_p_3223_ = v_presentation_3260_;
goto v___jp_3222_;
}
case 19:
{
lean_object* v_presentation_3261_; 
v_presentation_3261_ = lean_ctor_get(v_x_3217_, 0);
lean_inc(v_presentation_3261_);
lean_dec_ref_known(v_x_3217_, 1);
v_p_3227_ = v_presentation_3261_;
goto v___jp_3226_;
}
case 20:
{
lean_object* v_presentation_3262_; 
v_presentation_3262_ = lean_ctor_get(v_x_3217_, 0);
lean_inc(v_presentation_3262_);
lean_dec_ref_known(v_x_3217_, 1);
v_p_3227_ = v_presentation_3262_;
goto v___jp_3226_;
}
case 21:
{
lean_object* v_presentation_3263_; 
v_presentation_3263_ = lean_ctor_get(v_x_3217_, 0);
lean_inc(v_presentation_3263_);
lean_dec_ref_known(v_x_3217_, 1);
v_p_3227_ = v_presentation_3263_;
goto v___jp_3226_;
}
case 22:
{
lean_object* v_presentation_3264_; 
v_presentation_3264_ = lean_ctor_get(v_x_3217_, 0);
lean_inc(v_presentation_3264_);
lean_dec_ref_known(v_x_3217_, 1);
v_p_3227_ = v_presentation_3264_;
goto v___jp_3226_;
}
case 23:
{
lean_object* v_presentation_3265_; 
v_presentation_3265_ = lean_ctor_get(v_x_3217_, 0);
lean_inc(v_presentation_3265_);
lean_dec_ref_known(v_x_3217_, 1);
v_p_3227_ = v_presentation_3265_;
goto v___jp_3226_;
}
case 24:
{
lean_object* v_presentation_3266_; 
v_presentation_3266_ = lean_ctor_get(v_x_3217_, 0);
lean_inc(v_presentation_3266_);
lean_dec_ref_known(v_x_3217_, 1);
v_p_3227_ = v_presentation_3266_;
goto v___jp_3226_;
}
case 25:
{
lean_object* v_presentation_3267_; 
v_presentation_3267_ = lean_ctor_get(v_x_3217_, 0);
lean_inc(v_presentation_3267_);
lean_dec_ref_known(v_x_3217_, 1);
if (lean_obj_tag(v_presentation_3267_) == 0)
{
lean_object* v___x_3268_; 
v___x_3268_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_fixedDigits___closed__2));
return v___x_3268_;
}
else
{
lean_object* v_digits_3269_; lean_object* v___x_3271_; uint8_t v_isShared_3272_; uint8_t v_isSharedCheck_3276_; 
v_digits_3269_ = lean_ctor_get(v_presentation_3267_, 0);
v_isSharedCheck_3276_ = !lean_is_exclusive(v_presentation_3267_);
if (v_isSharedCheck_3276_ == 0)
{
v___x_3271_ = v_presentation_3267_;
v_isShared_3272_ = v_isSharedCheck_3276_;
goto v_resetjp_3270_;
}
else
{
lean_inc(v_digits_3269_);
lean_dec(v_presentation_3267_);
v___x_3271_ = lean_box(0);
v_isShared_3272_ = v_isSharedCheck_3276_;
goto v_resetjp_3270_;
}
v_resetjp_3270_:
{
lean_object* v___x_3274_; 
if (v_isShared_3272_ == 0)
{
v___x_3274_ = v___x_3271_;
goto v_reusejp_3273_;
}
else
{
lean_object* v_reuseFailAlloc_3275_; 
v_reuseFailAlloc_3275_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3275_, 0, v_digits_3269_);
v___x_3274_ = v_reuseFailAlloc_3275_;
goto v_reusejp_3273_;
}
v_reusejp_3273_:
{
return v___x_3274_;
}
}
}
}
case 26:
{
lean_object* v_presentation_3277_; lean_object* v___x_3278_; lean_object* v___x_3279_; 
v_presentation_3277_ = lean_ctor_get(v_x_3217_, 0);
lean_inc(v_presentation_3277_);
lean_dec_ref_known(v_x_3217_, 1);
v___x_3278_ = lean_unsigned_to_nat(8u);
v___x_3279_ = l___private_Std_Time_Format_Basic_0__Std_Time_fixedDigits_covering(v___x_3278_, v_presentation_3277_);
return v___x_3279_;
}
case 27:
{
lean_object* v_presentation_3280_; lean_object* v___x_3281_; lean_object* v___x_3282_; 
v_presentation_3280_ = lean_ctor_get(v_x_3217_, 0);
lean_inc(v_presentation_3280_);
lean_dec_ref_known(v_x_3217_, 1);
v___x_3281_ = lean_unsigned_to_nat(9u);
v___x_3282_ = l___private_Std_Time_Format_Basic_0__Std_Time_fixedDigits_covering(v___x_3281_, v_presentation_3280_);
return v___x_3282_;
}
case 28:
{
lean_object* v_presentation_3283_; lean_object* v___x_3284_; lean_object* v___x_3285_; 
v_presentation_3283_ = lean_ctor_get(v_x_3217_, 0);
lean_inc(v_presentation_3283_);
lean_dec_ref_known(v_x_3217_, 1);
v___x_3284_ = lean_unsigned_to_nat(14u);
v___x_3285_ = l___private_Std_Time_Format_Basic_0__Std_Time_fixedDigits_covering(v___x_3284_, v_presentation_3283_);
return v___x_3285_;
}
default: 
{
lean_object* v___x_3286_; 
lean_dec_ref(v_x_3217_);
v___x_3286_ = lean_box(0);
return v___x_3286_;
}
}
v___jp_3218_:
{
lean_object* v___x_3219_; 
v___x_3219_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_fixedDigits___closed__0));
return v___x_3219_;
}
v___jp_3220_:
{
lean_object* v___x_3221_; 
v___x_3221_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_fixedDigits___closed__1));
return v___x_3221_;
}
v___jp_3222_:
{
lean_object* v___x_3224_; lean_object* v___x_3225_; 
v___x_3224_ = lean_unsigned_to_nat(1u);
v___x_3225_ = l___private_Std_Time_Format_Basic_0__Std_Time_fixedDigits_covering(v___x_3224_, v_p_3223_);
return v___x_3225_;
}
v___jp_3226_:
{
lean_object* v___x_3228_; lean_object* v___x_3229_; 
v___x_3228_ = lean_unsigned_to_nat(2u);
v___x_3229_ = l___private_Std_Time_Format_Basic_0__Std_Time_fixedDigits_covering(v___x_3228_, v_p_3227_);
return v___x_3229_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseField(lean_object* v_m_3287_, lean_object* v_width_3288_, lean_object* v_reserve_3289_, lean_object* v_a_3290_){
_start:
{
lean_object* v___x_3291_; 
v___x_3291_ = l___private_Std_Time_Format_Basic_0__Std_Time_fixedDigits(v_m_3287_);
if (lean_obj_tag(v___x_3291_) == 0)
{
lean_object* v___x_3292_; 
v___x_3292_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseVarWidthNum(v_width_3288_, v_reserve_3289_, v_a_3290_);
return v___x_3292_;
}
else
{
lean_object* v_val_3293_; lean_object* v___x_3294_; 
lean_dec(v_width_3288_);
v_val_3293_ = lean_ctor_get(v___x_3291_, 0);
lean_inc(v_val_3293_);
lean_dec_ref_known(v___x_3291_, 1);
v___x_3294_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNum(v_val_3293_, v_a_3290_);
return v___x_3294_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseField___boxed(lean_object* v_m_3295_, lean_object* v_width_3296_, lean_object* v_reserve_3297_, lean_object* v_a_3298_){
_start:
{
lean_object* v_res_3299_; 
v_res_3299_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseField(v_m_3295_, v_width_3296_, v_reserve_3297_, v_a_3298_);
lean_dec(v_reserve_3297_);
return v_res_3299_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_reservedDigits(lean_object* v_x_3302_){
_start:
{
if (lean_obj_tag(v_x_3302_) == 0)
{
goto v___jp_3303_;
}
else
{
lean_object* v_head_3305_; 
v_head_3305_ = lean_ctor_get(v_x_3302_, 0);
lean_inc(v_head_3305_);
if (lean_obj_tag(v_head_3305_) == 0)
{
lean_dec_ref_known(v_head_3305_, 1);
lean_dec_ref_known(v_x_3302_, 2);
goto v___jp_3303_;
}
else
{
lean_object* v_tail_3306_; lean_object* v_modifier_3307_; uint8_t v___x_3308_; 
v_tail_3306_ = lean_ctor_get(v_x_3302_, 1);
lean_inc(v_tail_3306_);
lean_dec_ref_known(v_x_3302_, 2);
v_modifier_3307_ = lean_ctor_get(v_head_3305_, 0);
lean_inc_ref(v_modifier_3307_);
lean_dec_ref_known(v_head_3305_, 1);
v___x_3308_ = l___private_Std_Time_Format_Basic_0__Std_Time_isNumericModifier(v_modifier_3307_);
if (v___x_3308_ == 0)
{
lean_object* v___x_3309_; 
lean_dec_ref(v_modifier_3307_);
lean_dec(v_tail_3306_);
v___x_3309_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_reservedDigits___closed__0));
return v___x_3309_;
}
else
{
lean_object* v___x_3310_; 
v___x_3310_ = l___private_Std_Time_Format_Basic_0__Std_Time_fixedDigits(v_modifier_3307_);
if (lean_obj_tag(v___x_3310_) == 0)
{
lean_dec(v_tail_3306_);
return v___x_3310_;
}
else
{
lean_object* v_val_3311_; lean_object* v___x_3312_; 
v_val_3311_ = lean_ctor_get(v___x_3310_, 0);
lean_inc(v_val_3311_);
lean_dec_ref_known(v___x_3310_, 1);
v___x_3312_ = l___private_Std_Time_Format_Basic_0__Std_Time_reservedDigits(v_tail_3306_);
if (lean_obj_tag(v___x_3312_) == 0)
{
lean_dec(v_val_3311_);
return v___x_3312_;
}
else
{
lean_object* v_val_3313_; lean_object* v___x_3315_; uint8_t v_isShared_3316_; uint8_t v_isSharedCheck_3321_; 
v_val_3313_ = lean_ctor_get(v___x_3312_, 0);
v_isSharedCheck_3321_ = !lean_is_exclusive(v___x_3312_);
if (v_isSharedCheck_3321_ == 0)
{
v___x_3315_ = v___x_3312_;
v_isShared_3316_ = v_isSharedCheck_3321_;
goto v_resetjp_3314_;
}
else
{
lean_inc(v_val_3313_);
lean_dec(v___x_3312_);
v___x_3315_ = lean_box(0);
v_isShared_3316_ = v_isSharedCheck_3321_;
goto v_resetjp_3314_;
}
v_resetjp_3314_:
{
lean_object* v___x_3317_; lean_object* v___x_3319_; 
v___x_3317_ = lean_nat_add(v_val_3311_, v_val_3313_);
lean_dec(v_val_3313_);
lean_dec(v_val_3311_);
if (v_isShared_3316_ == 0)
{
lean_ctor_set(v___x_3315_, 0, v___x_3317_);
v___x_3319_ = v___x_3315_;
goto v_reusejp_3318_;
}
else
{
lean_object* v_reuseFailAlloc_3320_; 
v_reuseFailAlloc_3320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3320_, 0, v___x_3317_);
v___x_3319_ = v_reuseFailAlloc_3320_;
goto v_reusejp_3318_;
}
v_reusejp_3318_:
{
return v___x_3319_;
}
}
}
}
}
}
}
v___jp_3303_:
{
lean_object* v___x_3304_; 
v___x_3304_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_reservedDigits___closed__0));
return v___x_3304_;
}
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__0(void){
_start:
{
lean_object* v___x_3322_; lean_object* v___x_3323_; 
v___x_3322_ = lean_unsigned_to_nat(2000u);
v___x_3323_ = lean_nat_to_int(v___x_3322_);
return v___x_3323_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__3(void){
_start:
{
lean_object* v___x_3327_; lean_object* v___x_3328_; lean_object* v___x_3329_; 
v___x_3327_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_3328_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__1, &l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__1_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__1);
v___x_3329_ = lean_int_sub(v___x_3328_, v___x_3327_);
return v___x_3329_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__4(void){
_start:
{
lean_object* v___x_3330_; lean_object* v___x_3331_; lean_object* v_range_3332_; 
v___x_3330_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_3331_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__3, &l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__3_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__3);
v_range_3332_ = lean_int_add(v___x_3331_, v___x_3330_);
return v_range_3332_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_parseWith(lean_object* v_config_3335_, lean_object* v_reserve_3336_, lean_object* v_x_3337_, lean_object* v_a_3338_){
_start:
{
lean_object* v___y_3340_; 
switch(lean_obj_tag(v_x_3337_))
{
case 0:
{
lean_object* v_dateformat_3343_; uint8_t v_presentation_3344_; lean_object* v_symbols_3345_; lean_object* v___x_3346_; lean_object* v___x_3347_; lean_object* v___x_3348_; 
lean_dec(v_reserve_3336_);
v_dateformat_3343_ = lean_ctor_get(v_config_3335_, 0);
lean_inc_ref(v_dateformat_3343_);
lean_dec_ref(v_config_3335_);
v_presentation_3344_ = lean_ctor_get_uint8(v_x_3337_, 0);
lean_dec_ref_known(v_x_3337_, 0);
v_symbols_3345_ = lean_ctor_get(v_dateformat_3343_, 1);
lean_inc_ref(v_symbols_3345_);
lean_dec_ref(v_dateformat_3343_);
v___x_3346_ = lean_unsigned_to_nat(2u);
v___x_3347_ = l___private_Std_Time_Format_Basic_0__Std_Time_eraNames(v_symbols_3345_, v_presentation_3344_);
lean_dec_ref(v_symbols_3345_);
v___x_3348_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseName(v___x_3346_, v___x_3347_, v_a_3338_);
if (lean_obj_tag(v___x_3348_) == 0)
{
lean_object* v_pos_3349_; lean_object* v_res_3350_; lean_object* v___x_3352_; uint8_t v_isShared_3353_; uint8_t v_isSharedCheck_3359_; 
v_pos_3349_ = lean_ctor_get(v___x_3348_, 0);
v_res_3350_ = lean_ctor_get(v___x_3348_, 1);
v_isSharedCheck_3359_ = !lean_is_exclusive(v___x_3348_);
if (v_isSharedCheck_3359_ == 0)
{
v___x_3352_ = v___x_3348_;
v_isShared_3353_ = v_isSharedCheck_3359_;
goto v_resetjp_3351_;
}
else
{
lean_inc(v_res_3350_);
lean_inc(v_pos_3349_);
lean_dec(v___x_3348_);
v___x_3352_ = lean_box(0);
v_isShared_3353_ = v_isSharedCheck_3359_;
goto v_resetjp_3351_;
}
v_resetjp_3351_:
{
uint8_t v___x_3354_; lean_object* v___x_3355_; lean_object* v___x_3357_; 
v___x_3354_ = l___private_Std_Time_Format_Basic_0__Std_Time_eraOfIndex(v_res_3350_);
lean_dec(v_res_3350_);
v___x_3355_ = lean_box(v___x_3354_);
if (v_isShared_3353_ == 0)
{
lean_ctor_set(v___x_3352_, 1, v___x_3355_);
v___x_3357_ = v___x_3352_;
goto v_reusejp_3356_;
}
else
{
lean_object* v_reuseFailAlloc_3358_; 
v_reuseFailAlloc_3358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3358_, 0, v_pos_3349_);
lean_ctor_set(v_reuseFailAlloc_3358_, 1, v___x_3355_);
v___x_3357_ = v_reuseFailAlloc_3358_;
goto v_reusejp_3356_;
}
v_reusejp_3356_:
{
return v___x_3357_;
}
}
}
else
{
lean_object* v_pos_3360_; lean_object* v_err_3361_; lean_object* v___x_3363_; uint8_t v_isShared_3364_; uint8_t v_isSharedCheck_3368_; 
v_pos_3360_ = lean_ctor_get(v___x_3348_, 0);
v_err_3361_ = lean_ctor_get(v___x_3348_, 1);
v_isSharedCheck_3368_ = !lean_is_exclusive(v___x_3348_);
if (v_isSharedCheck_3368_ == 0)
{
v___x_3363_ = v___x_3348_;
v_isShared_3364_ = v_isSharedCheck_3368_;
goto v_resetjp_3362_;
}
else
{
lean_inc(v_err_3361_);
lean_inc(v_pos_3360_);
lean_dec(v___x_3348_);
v___x_3363_ = lean_box(0);
v_isShared_3364_ = v_isSharedCheck_3368_;
goto v_resetjp_3362_;
}
v_resetjp_3362_:
{
lean_object* v___x_3366_; 
if (v_isShared_3364_ == 0)
{
v___x_3366_ = v___x_3363_;
goto v_reusejp_3365_;
}
else
{
lean_object* v_reuseFailAlloc_3367_; 
v_reuseFailAlloc_3367_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3367_, 0, v_pos_3360_);
lean_ctor_set(v_reuseFailAlloc_3367_, 1, v_err_3361_);
v___x_3366_ = v_reuseFailAlloc_3367_;
goto v_reusejp_3365_;
}
v_reusejp_3365_:
{
return v___x_3366_;
}
}
}
}
case 1:
{
lean_object* v_presentation_3369_; 
lean_dec_ref(v_config_3335_);
v_presentation_3369_ = lean_ctor_get(v_x_3337_, 0);
lean_inc(v_presentation_3369_);
lean_dec_ref_known(v_x_3337_, 1);
switch(lean_obj_tag(v_presentation_3369_))
{
case 0:
{
lean_object* v___x_3370_; lean_object* v___x_3371_; lean_object* v___x_3372_; 
v___x_3370_ = lean_unsigned_to_nat(1u);
v___x_3371_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseVarWidthNum___boxed), 3, 2);
lean_closure_set(v___x_3371_, 0, v___x_3370_);
lean_closure_set(v___x_3371_, 1, v_reserve_3336_);
v___x_3372_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseSigned(v___x_3371_, v_a_3338_);
return v___x_3372_;
}
case 1:
{
lean_object* v___x_3373_; lean_object* v___x_3374_; 
lean_dec(v_reserve_3336_);
v___x_3373_ = lean_unsigned_to_nat(2u);
v___x_3374_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNum(v___x_3373_, v_a_3338_);
if (lean_obj_tag(v___x_3374_) == 0)
{
lean_object* v_pos_3375_; lean_object* v_res_3376_; lean_object* v___x_3378_; uint8_t v_isShared_3379_; uint8_t v_isSharedCheck_3386_; 
v_pos_3375_ = lean_ctor_get(v___x_3374_, 0);
v_res_3376_ = lean_ctor_get(v___x_3374_, 1);
v_isSharedCheck_3386_ = !lean_is_exclusive(v___x_3374_);
if (v_isSharedCheck_3386_ == 0)
{
v___x_3378_ = v___x_3374_;
v_isShared_3379_ = v_isSharedCheck_3386_;
goto v_resetjp_3377_;
}
else
{
lean_inc(v_res_3376_);
lean_inc(v_pos_3375_);
lean_dec(v___x_3374_);
v___x_3378_ = lean_box(0);
v_isShared_3379_ = v_isSharedCheck_3386_;
goto v_resetjp_3377_;
}
v_resetjp_3377_:
{
lean_object* v___x_3380_; lean_object* v___x_3381_; lean_object* v___x_3382_; lean_object* v___x_3384_; 
v___x_3380_ = lean_nat_to_int(v_res_3376_);
v___x_3381_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__0);
v___x_3382_ = lean_int_add(v___x_3381_, v___x_3380_);
lean_dec(v___x_3380_);
if (v_isShared_3379_ == 0)
{
lean_ctor_set(v___x_3378_, 1, v___x_3382_);
v___x_3384_ = v___x_3378_;
goto v_reusejp_3383_;
}
else
{
lean_object* v_reuseFailAlloc_3385_; 
v_reuseFailAlloc_3385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3385_, 0, v_pos_3375_);
lean_ctor_set(v_reuseFailAlloc_3385_, 1, v___x_3382_);
v___x_3384_ = v_reuseFailAlloc_3385_;
goto v_reusejp_3383_;
}
v_reusejp_3383_:
{
return v___x_3384_;
}
}
}
else
{
lean_object* v_pos_3387_; lean_object* v_err_3388_; lean_object* v___x_3390_; uint8_t v_isShared_3391_; uint8_t v_isSharedCheck_3395_; 
v_pos_3387_ = lean_ctor_get(v___x_3374_, 0);
v_err_3388_ = lean_ctor_get(v___x_3374_, 1);
v_isSharedCheck_3395_ = !lean_is_exclusive(v___x_3374_);
if (v_isSharedCheck_3395_ == 0)
{
v___x_3390_ = v___x_3374_;
v_isShared_3391_ = v_isSharedCheck_3395_;
goto v_resetjp_3389_;
}
else
{
lean_inc(v_err_3388_);
lean_inc(v_pos_3387_);
lean_dec(v___x_3374_);
v___x_3390_ = lean_box(0);
v_isShared_3391_ = v_isSharedCheck_3395_;
goto v_resetjp_3389_;
}
v_resetjp_3389_:
{
lean_object* v___x_3393_; 
if (v_isShared_3391_ == 0)
{
v___x_3393_ = v___x_3390_;
goto v_reusejp_3392_;
}
else
{
lean_object* v_reuseFailAlloc_3394_; 
v_reuseFailAlloc_3394_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3394_, 0, v_pos_3387_);
lean_ctor_set(v_reuseFailAlloc_3394_, 1, v_err_3388_);
v___x_3393_ = v_reuseFailAlloc_3394_;
goto v_reusejp_3392_;
}
v_reusejp_3392_:
{
return v___x_3393_;
}
}
}
}
case 2:
{
uint8_t v___x_3396_; lean_object* v___x_3397_; 
v___x_3396_ = 1;
v___x_3397_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear(v___x_3396_, v_reserve_3336_, v_a_3338_);
lean_dec(v_reserve_3336_);
return v___x_3397_;
}
default: 
{
lean_object* v_num_3398_; lean_object* v___x_3399_; lean_object* v___x_3400_; 
v_num_3398_ = lean_ctor_get(v_presentation_3369_, 0);
lean_inc(v_num_3398_);
lean_dec_ref_known(v_presentation_3369_, 1);
v___x_3399_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseVarWidthNum___boxed), 3, 2);
lean_closure_set(v___x_3399_, 0, v_num_3398_);
lean_closure_set(v___x_3399_, 1, v_reserve_3336_);
v___x_3400_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseSigned(v___x_3399_, v_a_3338_);
return v___x_3400_;
}
}
}
case 2:
{
lean_object* v_presentation_3401_; 
lean_dec_ref(v_config_3335_);
v_presentation_3401_ = lean_ctor_get(v_x_3337_, 0);
lean_inc(v_presentation_3401_);
lean_dec_ref_known(v_x_3337_, 1);
switch(lean_obj_tag(v_presentation_3401_))
{
case 0:
{
lean_object* v___x_3402_; lean_object* v___x_3403_; 
v___x_3402_ = lean_unsigned_to_nat(1u);
v___x_3403_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseVarWidthNum(v___x_3402_, v_reserve_3336_, v_a_3338_);
lean_dec(v_reserve_3336_);
if (lean_obj_tag(v___x_3403_) == 0)
{
lean_object* v_pos_3404_; lean_object* v_res_3405_; lean_object* v___x_3407_; uint8_t v_isShared_3408_; uint8_t v_isSharedCheck_3413_; 
v_pos_3404_ = lean_ctor_get(v___x_3403_, 0);
v_res_3405_ = lean_ctor_get(v___x_3403_, 1);
v_isSharedCheck_3413_ = !lean_is_exclusive(v___x_3403_);
if (v_isSharedCheck_3413_ == 0)
{
v___x_3407_ = v___x_3403_;
v_isShared_3408_ = v_isSharedCheck_3413_;
goto v_resetjp_3406_;
}
else
{
lean_inc(v_res_3405_);
lean_inc(v_pos_3404_);
lean_dec(v___x_3403_);
v___x_3407_ = lean_box(0);
v_isShared_3408_ = v_isSharedCheck_3413_;
goto v_resetjp_3406_;
}
v_resetjp_3406_:
{
lean_object* v___x_3409_; lean_object* v___x_3411_; 
v___x_3409_ = lean_nat_to_int(v_res_3405_);
if (v_isShared_3408_ == 0)
{
lean_ctor_set(v___x_3407_, 1, v___x_3409_);
v___x_3411_ = v___x_3407_;
goto v_reusejp_3410_;
}
else
{
lean_object* v_reuseFailAlloc_3412_; 
v_reuseFailAlloc_3412_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3412_, 0, v_pos_3404_);
lean_ctor_set(v_reuseFailAlloc_3412_, 1, v___x_3409_);
v___x_3411_ = v_reuseFailAlloc_3412_;
goto v_reusejp_3410_;
}
v_reusejp_3410_:
{
return v___x_3411_;
}
}
}
else
{
lean_object* v_pos_3414_; lean_object* v_err_3415_; lean_object* v___x_3417_; uint8_t v_isShared_3418_; uint8_t v_isSharedCheck_3422_; 
v_pos_3414_ = lean_ctor_get(v___x_3403_, 0);
v_err_3415_ = lean_ctor_get(v___x_3403_, 1);
v_isSharedCheck_3422_ = !lean_is_exclusive(v___x_3403_);
if (v_isSharedCheck_3422_ == 0)
{
v___x_3417_ = v___x_3403_;
v_isShared_3418_ = v_isSharedCheck_3422_;
goto v_resetjp_3416_;
}
else
{
lean_inc(v_err_3415_);
lean_inc(v_pos_3414_);
lean_dec(v___x_3403_);
v___x_3417_ = lean_box(0);
v_isShared_3418_ = v_isSharedCheck_3422_;
goto v_resetjp_3416_;
}
v_resetjp_3416_:
{
lean_object* v___x_3420_; 
if (v_isShared_3418_ == 0)
{
v___x_3420_ = v___x_3417_;
goto v_reusejp_3419_;
}
else
{
lean_object* v_reuseFailAlloc_3421_; 
v_reuseFailAlloc_3421_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3421_, 0, v_pos_3414_);
lean_ctor_set(v_reuseFailAlloc_3421_, 1, v_err_3415_);
v___x_3420_ = v_reuseFailAlloc_3421_;
goto v_reusejp_3419_;
}
v_reusejp_3419_:
{
return v___x_3420_;
}
}
}
}
case 1:
{
lean_object* v___x_3423_; lean_object* v___x_3424_; 
lean_dec(v_reserve_3336_);
v___x_3423_ = lean_unsigned_to_nat(2u);
v___x_3424_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNum(v___x_3423_, v_a_3338_);
if (lean_obj_tag(v___x_3424_) == 0)
{
lean_object* v_pos_3425_; lean_object* v_res_3426_; lean_object* v___x_3428_; uint8_t v_isShared_3429_; uint8_t v_isSharedCheck_3436_; 
v_pos_3425_ = lean_ctor_get(v___x_3424_, 0);
v_res_3426_ = lean_ctor_get(v___x_3424_, 1);
v_isSharedCheck_3436_ = !lean_is_exclusive(v___x_3424_);
if (v_isSharedCheck_3436_ == 0)
{
v___x_3428_ = v___x_3424_;
v_isShared_3429_ = v_isSharedCheck_3436_;
goto v_resetjp_3427_;
}
else
{
lean_inc(v_res_3426_);
lean_inc(v_pos_3425_);
lean_dec(v___x_3424_);
v___x_3428_ = lean_box(0);
v_isShared_3429_ = v_isSharedCheck_3436_;
goto v_resetjp_3427_;
}
v_resetjp_3427_:
{
lean_object* v___x_3430_; lean_object* v___x_3431_; lean_object* v___x_3432_; lean_object* v___x_3434_; 
v___x_3430_ = lean_nat_to_int(v_res_3426_);
v___x_3431_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__0);
v___x_3432_ = lean_int_add(v___x_3431_, v___x_3430_);
lean_dec(v___x_3430_);
if (v_isShared_3429_ == 0)
{
lean_ctor_set(v___x_3428_, 1, v___x_3432_);
v___x_3434_ = v___x_3428_;
goto v_reusejp_3433_;
}
else
{
lean_object* v_reuseFailAlloc_3435_; 
v_reuseFailAlloc_3435_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3435_, 0, v_pos_3425_);
lean_ctor_set(v_reuseFailAlloc_3435_, 1, v___x_3432_);
v___x_3434_ = v_reuseFailAlloc_3435_;
goto v_reusejp_3433_;
}
v_reusejp_3433_:
{
return v___x_3434_;
}
}
}
else
{
lean_object* v_pos_3437_; lean_object* v_err_3438_; lean_object* v___x_3440_; uint8_t v_isShared_3441_; uint8_t v_isSharedCheck_3445_; 
v_pos_3437_ = lean_ctor_get(v___x_3424_, 0);
v_err_3438_ = lean_ctor_get(v___x_3424_, 1);
v_isSharedCheck_3445_ = !lean_is_exclusive(v___x_3424_);
if (v_isSharedCheck_3445_ == 0)
{
v___x_3440_ = v___x_3424_;
v_isShared_3441_ = v_isSharedCheck_3445_;
goto v_resetjp_3439_;
}
else
{
lean_inc(v_err_3438_);
lean_inc(v_pos_3437_);
lean_dec(v___x_3424_);
v___x_3440_ = lean_box(0);
v_isShared_3441_ = v_isSharedCheck_3445_;
goto v_resetjp_3439_;
}
v_resetjp_3439_:
{
lean_object* v___x_3443_; 
if (v_isShared_3441_ == 0)
{
v___x_3443_ = v___x_3440_;
goto v_reusejp_3442_;
}
else
{
lean_object* v_reuseFailAlloc_3444_; 
v_reuseFailAlloc_3444_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3444_, 0, v_pos_3437_);
lean_ctor_set(v_reuseFailAlloc_3444_, 1, v_err_3438_);
v___x_3443_ = v_reuseFailAlloc_3444_;
goto v_reusejp_3442_;
}
v_reusejp_3442_:
{
return v___x_3443_;
}
}
}
}
case 2:
{
uint8_t v___x_3446_; lean_object* v___x_3447_; 
v___x_3446_ = 0;
v___x_3447_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear(v___x_3446_, v_reserve_3336_, v_a_3338_);
lean_dec(v_reserve_3336_);
return v___x_3447_;
}
default: 
{
lean_object* v_num_3448_; lean_object* v___x_3449_; 
v_num_3448_ = lean_ctor_get(v_presentation_3401_, 0);
lean_inc(v_num_3448_);
lean_dec_ref_known(v_presentation_3401_, 1);
v___x_3449_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseVarWidthNum(v_num_3448_, v_reserve_3336_, v_a_3338_);
lean_dec(v_reserve_3336_);
if (lean_obj_tag(v___x_3449_) == 0)
{
lean_object* v_pos_3450_; lean_object* v_res_3451_; lean_object* v___x_3453_; uint8_t v_isShared_3454_; uint8_t v_isSharedCheck_3459_; 
v_pos_3450_ = lean_ctor_get(v___x_3449_, 0);
v_res_3451_ = lean_ctor_get(v___x_3449_, 1);
v_isSharedCheck_3459_ = !lean_is_exclusive(v___x_3449_);
if (v_isSharedCheck_3459_ == 0)
{
v___x_3453_ = v___x_3449_;
v_isShared_3454_ = v_isSharedCheck_3459_;
goto v_resetjp_3452_;
}
else
{
lean_inc(v_res_3451_);
lean_inc(v_pos_3450_);
lean_dec(v___x_3449_);
v___x_3453_ = lean_box(0);
v_isShared_3454_ = v_isSharedCheck_3459_;
goto v_resetjp_3452_;
}
v_resetjp_3452_:
{
lean_object* v___x_3455_; lean_object* v___x_3457_; 
v___x_3455_ = lean_nat_to_int(v_res_3451_);
if (v_isShared_3454_ == 0)
{
lean_ctor_set(v___x_3453_, 1, v___x_3455_);
v___x_3457_ = v___x_3453_;
goto v_reusejp_3456_;
}
else
{
lean_object* v_reuseFailAlloc_3458_; 
v_reuseFailAlloc_3458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3458_, 0, v_pos_3450_);
lean_ctor_set(v_reuseFailAlloc_3458_, 1, v___x_3455_);
v___x_3457_ = v_reuseFailAlloc_3458_;
goto v_reusejp_3456_;
}
v_reusejp_3456_:
{
return v___x_3457_;
}
}
}
else
{
lean_object* v_pos_3460_; lean_object* v_err_3461_; lean_object* v___x_3463_; uint8_t v_isShared_3464_; uint8_t v_isSharedCheck_3468_; 
v_pos_3460_ = lean_ctor_get(v___x_3449_, 0);
v_err_3461_ = lean_ctor_get(v___x_3449_, 1);
v_isSharedCheck_3468_ = !lean_is_exclusive(v___x_3449_);
if (v_isSharedCheck_3468_ == 0)
{
v___x_3463_ = v___x_3449_;
v_isShared_3464_ = v_isSharedCheck_3468_;
goto v_resetjp_3462_;
}
else
{
lean_inc(v_err_3461_);
lean_inc(v_pos_3460_);
lean_dec(v___x_3449_);
v___x_3463_ = lean_box(0);
v_isShared_3464_ = v_isSharedCheck_3468_;
goto v_resetjp_3462_;
}
v_resetjp_3462_:
{
lean_object* v___x_3466_; 
if (v_isShared_3464_ == 0)
{
v___x_3466_ = v___x_3463_;
goto v_reusejp_3465_;
}
else
{
lean_object* v_reuseFailAlloc_3467_; 
v_reuseFailAlloc_3467_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3467_, 0, v_pos_3460_);
lean_ctor_set(v_reuseFailAlloc_3467_, 1, v_err_3461_);
v___x_3466_ = v_reuseFailAlloc_3467_;
goto v_reusejp_3465_;
}
v_reusejp_3465_:
{
return v___x_3466_;
}
}
}
}
}
}
case 3:
{
lean_object* v_presentation_3469_; lean_object* v___x_3470_; lean_object* v___x_3471_; lean_object* v___x_3472_; lean_object* v___x_3473_; 
lean_dec_ref(v_config_3335_);
v_presentation_3469_ = lean_ctor_get(v_x_3337_, 0);
lean_inc(v_presentation_3469_);
v___x_3470_ = lean_unsigned_to_nat(1u);
v___x_3471_ = lean_unsigned_to_nat(366u);
v___x_3472_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseField___boxed), 4, 3);
lean_closure_set(v___x_3472_, 0, v_x_3337_);
lean_closure_set(v___x_3472_, 1, v_presentation_3469_);
lean_closure_set(v___x_3472_, 2, v_reserve_3336_);
v___x_3473_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded(v___x_3470_, v___x_3471_, v___x_3472_, v_a_3338_);
if (lean_obj_tag(v___x_3473_) == 0)
{
lean_object* v_pos_3474_; lean_object* v_res_3475_; lean_object* v___x_3477_; uint8_t v_isShared_3478_; uint8_t v_isSharedCheck_3485_; 
v_pos_3474_ = lean_ctor_get(v___x_3473_, 0);
v_res_3475_ = lean_ctor_get(v___x_3473_, 1);
v_isSharedCheck_3485_ = !lean_is_exclusive(v___x_3473_);
if (v_isSharedCheck_3485_ == 0)
{
v___x_3477_ = v___x_3473_;
v_isShared_3478_ = v_isSharedCheck_3485_;
goto v_resetjp_3476_;
}
else
{
lean_inc(v_res_3475_);
lean_inc(v_pos_3474_);
lean_dec(v___x_3473_);
v___x_3477_ = lean_box(0);
v_isShared_3478_ = v_isSharedCheck_3485_;
goto v_resetjp_3476_;
}
v_resetjp_3476_:
{
uint8_t v___x_3479_; lean_object* v___x_3480_; lean_object* v___x_3481_; lean_object* v___x_3483_; 
v___x_3479_ = 1;
v___x_3480_ = lean_box(v___x_3479_);
v___x_3481_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3481_, 0, v___x_3480_);
lean_ctor_set(v___x_3481_, 1, v_res_3475_);
if (v_isShared_3478_ == 0)
{
lean_ctor_set(v___x_3477_, 1, v___x_3481_);
v___x_3483_ = v___x_3477_;
goto v_reusejp_3482_;
}
else
{
lean_object* v_reuseFailAlloc_3484_; 
v_reuseFailAlloc_3484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3484_, 0, v_pos_3474_);
lean_ctor_set(v_reuseFailAlloc_3484_, 1, v___x_3481_);
v___x_3483_ = v_reuseFailAlloc_3484_;
goto v_reusejp_3482_;
}
v_reusejp_3482_:
{
return v___x_3483_;
}
}
}
else
{
lean_object* v_pos_3486_; lean_object* v_err_3487_; lean_object* v___x_3489_; uint8_t v_isShared_3490_; uint8_t v_isSharedCheck_3494_; 
v_pos_3486_ = lean_ctor_get(v___x_3473_, 0);
v_err_3487_ = lean_ctor_get(v___x_3473_, 1);
v_isSharedCheck_3494_ = !lean_is_exclusive(v___x_3473_);
if (v_isSharedCheck_3494_ == 0)
{
v___x_3489_ = v___x_3473_;
v_isShared_3490_ = v_isSharedCheck_3494_;
goto v_resetjp_3488_;
}
else
{
lean_inc(v_err_3487_);
lean_inc(v_pos_3486_);
lean_dec(v___x_3473_);
v___x_3489_ = lean_box(0);
v_isShared_3490_ = v_isSharedCheck_3494_;
goto v_resetjp_3488_;
}
v_resetjp_3488_:
{
lean_object* v___x_3492_; 
if (v_isShared_3490_ == 0)
{
v___x_3492_ = v___x_3489_;
goto v_reusejp_3491_;
}
else
{
lean_object* v_reuseFailAlloc_3493_; 
v_reuseFailAlloc_3493_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3493_, 0, v_pos_3486_);
lean_ctor_set(v_reuseFailAlloc_3493_, 1, v_err_3487_);
v___x_3492_ = v_reuseFailAlloc_3493_;
goto v_reusejp_3491_;
}
v_reusejp_3491_:
{
return v___x_3492_;
}
}
}
}
case 4:
{
lean_object* v_presentation_3495_; 
v_presentation_3495_ = lean_ctor_get(v_x_3337_, 0);
if (lean_obj_tag(v_presentation_3495_) == 0)
{
lean_object* v_val_3496_; lean_object* v___x_3497_; lean_object* v___x_3498_; lean_object* v___x_3499_; lean_object* v___x_3500_; 
lean_dec_ref(v_config_3335_);
v_val_3496_ = lean_ctor_get(v_presentation_3495_, 0);
lean_inc(v_val_3496_);
v___x_3497_ = lean_unsigned_to_nat(1u);
v___x_3498_ = lean_unsigned_to_nat(12u);
v___x_3499_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseField___boxed), 4, 3);
lean_closure_set(v___x_3499_, 0, v_x_3337_);
lean_closure_set(v___x_3499_, 1, v_val_3496_);
lean_closure_set(v___x_3499_, 2, v_reserve_3336_);
v___x_3500_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded(v___x_3497_, v___x_3498_, v___x_3499_, v_a_3338_);
return v___x_3500_;
}
else
{
lean_object* v_dateformat_3501_; lean_object* v_val_3502_; lean_object* v_symbols_3503_; lean_object* v___x_3504_; uint8_t v___x_3505_; lean_object* v___x_3506_; lean_object* v___x_3507_; 
lean_inc_ref(v_presentation_3495_);
lean_dec_ref_known(v_x_3337_, 1);
lean_dec(v_reserve_3336_);
v_dateformat_3501_ = lean_ctor_get(v_config_3335_, 0);
lean_inc_ref(v_dateformat_3501_);
lean_dec_ref(v_config_3335_);
v_val_3502_ = lean_ctor_get(v_presentation_3495_, 0);
lean_inc(v_val_3502_);
lean_dec_ref_known(v_presentation_3495_, 1);
v_symbols_3503_ = lean_ctor_get(v_dateformat_3501_, 1);
lean_inc_ref(v_symbols_3503_);
lean_dec_ref(v_dateformat_3501_);
v___x_3504_ = lean_unsigned_to_nat(12u);
v___x_3505_ = lean_unbox(v_val_3502_);
lean_dec(v_val_3502_);
v___x_3506_ = l___private_Std_Time_Format_Basic_0__Std_Time_monthNames(v_symbols_3503_, v___x_3505_);
lean_dec_ref(v_symbols_3503_);
v___x_3507_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseName(v___x_3504_, v___x_3506_, v_a_3338_);
if (lean_obj_tag(v___x_3507_) == 0)
{
lean_object* v_pos_3508_; lean_object* v_res_3509_; lean_object* v___x_3511_; uint8_t v_isShared_3512_; uint8_t v_isSharedCheck_3517_; 
v_pos_3508_ = lean_ctor_get(v___x_3507_, 0);
v_res_3509_ = lean_ctor_get(v___x_3507_, 1);
v_isSharedCheck_3517_ = !lean_is_exclusive(v___x_3507_);
if (v_isSharedCheck_3517_ == 0)
{
v___x_3511_ = v___x_3507_;
v_isShared_3512_ = v_isSharedCheck_3517_;
goto v_resetjp_3510_;
}
else
{
lean_inc(v_res_3509_);
lean_inc(v_pos_3508_);
lean_dec(v___x_3507_);
v___x_3511_ = lean_box(0);
v_isShared_3512_ = v_isSharedCheck_3517_;
goto v_resetjp_3510_;
}
v_resetjp_3510_:
{
lean_object* v___x_3513_; lean_object* v___x_3515_; 
v___x_3513_ = l___private_Std_Time_Format_Basic_0__Std_Time_monthOfIndex(v_res_3509_);
if (v_isShared_3512_ == 0)
{
lean_ctor_set(v___x_3511_, 1, v___x_3513_);
v___x_3515_ = v___x_3511_;
goto v_reusejp_3514_;
}
else
{
lean_object* v_reuseFailAlloc_3516_; 
v_reuseFailAlloc_3516_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3516_, 0, v_pos_3508_);
lean_ctor_set(v_reuseFailAlloc_3516_, 1, v___x_3513_);
v___x_3515_ = v_reuseFailAlloc_3516_;
goto v_reusejp_3514_;
}
v_reusejp_3514_:
{
return v___x_3515_;
}
}
}
else
{
lean_object* v_pos_3518_; lean_object* v_err_3519_; lean_object* v___x_3521_; uint8_t v_isShared_3522_; uint8_t v_isSharedCheck_3526_; 
v_pos_3518_ = lean_ctor_get(v___x_3507_, 0);
v_err_3519_ = lean_ctor_get(v___x_3507_, 1);
v_isSharedCheck_3526_ = !lean_is_exclusive(v___x_3507_);
if (v_isSharedCheck_3526_ == 0)
{
v___x_3521_ = v___x_3507_;
v_isShared_3522_ = v_isSharedCheck_3526_;
goto v_resetjp_3520_;
}
else
{
lean_inc(v_err_3519_);
lean_inc(v_pos_3518_);
lean_dec(v___x_3507_);
v___x_3521_ = lean_box(0);
v_isShared_3522_ = v_isSharedCheck_3526_;
goto v_resetjp_3520_;
}
v_resetjp_3520_:
{
lean_object* v___x_3524_; 
if (v_isShared_3522_ == 0)
{
v___x_3524_ = v___x_3521_;
goto v_reusejp_3523_;
}
else
{
lean_object* v_reuseFailAlloc_3525_; 
v_reuseFailAlloc_3525_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3525_, 0, v_pos_3518_);
lean_ctor_set(v_reuseFailAlloc_3525_, 1, v_err_3519_);
v___x_3524_ = v_reuseFailAlloc_3525_;
goto v_reusejp_3523_;
}
v_reusejp_3523_:
{
return v___x_3524_;
}
}
}
}
}
case 5:
{
lean_object* v_presentation_3527_; lean_object* v___x_3529_; uint8_t v_isShared_3530_; uint8_t v_isSharedCheck_3565_; 
v_presentation_3527_ = lean_ctor_get(v_x_3337_, 0);
v_isSharedCheck_3565_ = !lean_is_exclusive(v_x_3337_);
if (v_isSharedCheck_3565_ == 0)
{
v___x_3529_ = v_x_3337_;
v_isShared_3530_ = v_isSharedCheck_3565_;
goto v_resetjp_3528_;
}
else
{
lean_inc(v_presentation_3527_);
lean_dec(v_x_3337_);
v___x_3529_ = lean_box(0);
v_isShared_3530_ = v_isSharedCheck_3565_;
goto v_resetjp_3528_;
}
v_resetjp_3528_:
{
if (lean_obj_tag(v_presentation_3527_) == 0)
{
lean_object* v_val_3531_; lean_object* v___x_3532_; lean_object* v___x_3533_; lean_object* v___x_3535_; 
lean_dec_ref(v_config_3335_);
v_val_3531_ = lean_ctor_get(v_presentation_3527_, 0);
lean_inc(v_val_3531_);
v___x_3532_ = lean_unsigned_to_nat(1u);
v___x_3533_ = lean_unsigned_to_nat(12u);
if (v_isShared_3530_ == 0)
{
lean_ctor_set_tag(v___x_3529_, 4);
v___x_3535_ = v___x_3529_;
goto v_reusejp_3534_;
}
else
{
lean_object* v_reuseFailAlloc_3538_; 
v_reuseFailAlloc_3538_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3538_, 0, v_presentation_3527_);
v___x_3535_ = v_reuseFailAlloc_3538_;
goto v_reusejp_3534_;
}
v_reusejp_3534_:
{
lean_object* v___x_3536_; lean_object* v___x_3537_; 
v___x_3536_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseField___boxed), 4, 3);
lean_closure_set(v___x_3536_, 0, v___x_3535_);
lean_closure_set(v___x_3536_, 1, v_val_3531_);
lean_closure_set(v___x_3536_, 2, v_reserve_3336_);
v___x_3537_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded(v___x_3532_, v___x_3533_, v___x_3536_, v_a_3338_);
return v___x_3537_;
}
}
else
{
lean_object* v_dateformat_3539_; lean_object* v_val_3540_; lean_object* v_symbols_3541_; lean_object* v___x_3542_; uint8_t v___x_3543_; lean_object* v___x_3544_; lean_object* v___x_3545_; 
lean_del_object(v___x_3529_);
lean_dec(v_reserve_3336_);
v_dateformat_3539_ = lean_ctor_get(v_config_3335_, 0);
lean_inc_ref(v_dateformat_3539_);
lean_dec_ref(v_config_3335_);
v_val_3540_ = lean_ctor_get(v_presentation_3527_, 0);
lean_inc(v_val_3540_);
lean_dec_ref_known(v_presentation_3527_, 1);
v_symbols_3541_ = lean_ctor_get(v_dateformat_3539_, 1);
lean_inc_ref(v_symbols_3541_);
lean_dec_ref(v_dateformat_3539_);
v___x_3542_ = lean_unsigned_to_nat(12u);
v___x_3543_ = lean_unbox(v_val_3540_);
lean_dec(v_val_3540_);
v___x_3544_ = l___private_Std_Time_Format_Basic_0__Std_Time_monthNames(v_symbols_3541_, v___x_3543_);
lean_dec_ref(v_symbols_3541_);
v___x_3545_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseName(v___x_3542_, v___x_3544_, v_a_3338_);
if (lean_obj_tag(v___x_3545_) == 0)
{
lean_object* v_pos_3546_; lean_object* v_res_3547_; lean_object* v___x_3549_; uint8_t v_isShared_3550_; uint8_t v_isSharedCheck_3555_; 
v_pos_3546_ = lean_ctor_get(v___x_3545_, 0);
v_res_3547_ = lean_ctor_get(v___x_3545_, 1);
v_isSharedCheck_3555_ = !lean_is_exclusive(v___x_3545_);
if (v_isSharedCheck_3555_ == 0)
{
v___x_3549_ = v___x_3545_;
v_isShared_3550_ = v_isSharedCheck_3555_;
goto v_resetjp_3548_;
}
else
{
lean_inc(v_res_3547_);
lean_inc(v_pos_3546_);
lean_dec(v___x_3545_);
v___x_3549_ = lean_box(0);
v_isShared_3550_ = v_isSharedCheck_3555_;
goto v_resetjp_3548_;
}
v_resetjp_3548_:
{
lean_object* v___x_3551_; lean_object* v___x_3553_; 
v___x_3551_ = l___private_Std_Time_Format_Basic_0__Std_Time_monthOfIndex(v_res_3547_);
if (v_isShared_3550_ == 0)
{
lean_ctor_set(v___x_3549_, 1, v___x_3551_);
v___x_3553_ = v___x_3549_;
goto v_reusejp_3552_;
}
else
{
lean_object* v_reuseFailAlloc_3554_; 
v_reuseFailAlloc_3554_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3554_, 0, v_pos_3546_);
lean_ctor_set(v_reuseFailAlloc_3554_, 1, v___x_3551_);
v___x_3553_ = v_reuseFailAlloc_3554_;
goto v_reusejp_3552_;
}
v_reusejp_3552_:
{
return v___x_3553_;
}
}
}
else
{
lean_object* v_pos_3556_; lean_object* v_err_3557_; lean_object* v___x_3559_; uint8_t v_isShared_3560_; uint8_t v_isSharedCheck_3564_; 
v_pos_3556_ = lean_ctor_get(v___x_3545_, 0);
v_err_3557_ = lean_ctor_get(v___x_3545_, 1);
v_isSharedCheck_3564_ = !lean_is_exclusive(v___x_3545_);
if (v_isSharedCheck_3564_ == 0)
{
v___x_3559_ = v___x_3545_;
v_isShared_3560_ = v_isSharedCheck_3564_;
goto v_resetjp_3558_;
}
else
{
lean_inc(v_err_3557_);
lean_inc(v_pos_3556_);
lean_dec(v___x_3545_);
v___x_3559_ = lean_box(0);
v_isShared_3560_ = v_isSharedCheck_3564_;
goto v_resetjp_3558_;
}
v_resetjp_3558_:
{
lean_object* v___x_3562_; 
if (v_isShared_3560_ == 0)
{
v___x_3562_ = v___x_3559_;
goto v_reusejp_3561_;
}
else
{
lean_object* v_reuseFailAlloc_3563_; 
v_reuseFailAlloc_3563_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3563_, 0, v_pos_3556_);
lean_ctor_set(v_reuseFailAlloc_3563_, 1, v_err_3557_);
v___x_3562_ = v_reuseFailAlloc_3563_;
goto v_reusejp_3561_;
}
v_reusejp_3561_:
{
return v___x_3562_;
}
}
}
}
}
}
case 6:
{
lean_object* v_presentation_3566_; lean_object* v___x_3567_; lean_object* v___x_3568_; lean_object* v___x_3569_; lean_object* v___x_3570_; 
lean_dec_ref(v_config_3335_);
v_presentation_3566_ = lean_ctor_get(v_x_3337_, 0);
lean_inc(v_presentation_3566_);
v___x_3567_ = lean_unsigned_to_nat(1u);
v___x_3568_ = lean_unsigned_to_nat(31u);
v___x_3569_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseField___boxed), 4, 3);
lean_closure_set(v___x_3569_, 0, v_x_3337_);
lean_closure_set(v___x_3569_, 1, v_presentation_3566_);
lean_closure_set(v___x_3569_, 2, v_reserve_3336_);
v___x_3570_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded(v___x_3567_, v___x_3568_, v___x_3569_, v_a_3338_);
return v___x_3570_;
}
case 7:
{
lean_object* v_presentation_3571_; 
v_presentation_3571_ = lean_ctor_get(v_x_3337_, 0);
if (lean_obj_tag(v_presentation_3571_) == 0)
{
lean_object* v_val_3572_; lean_object* v___x_3573_; lean_object* v___x_3574_; lean_object* v___x_3575_; lean_object* v___x_3576_; 
lean_dec_ref(v_config_3335_);
v_val_3572_ = lean_ctor_get(v_presentation_3571_, 0);
lean_inc(v_val_3572_);
v___x_3573_ = lean_unsigned_to_nat(1u);
v___x_3574_ = lean_unsigned_to_nat(4u);
v___x_3575_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseField___boxed), 4, 3);
lean_closure_set(v___x_3575_, 0, v_x_3337_);
lean_closure_set(v___x_3575_, 1, v_val_3572_);
lean_closure_set(v___x_3575_, 2, v_reserve_3336_);
v___x_3576_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded(v___x_3573_, v___x_3574_, v___x_3575_, v_a_3338_);
return v___x_3576_;
}
else
{
lean_object* v_dateformat_3577_; lean_object* v_val_3578_; lean_object* v_symbols_3579_; lean_object* v___x_3580_; uint8_t v___x_3581_; lean_object* v___x_3582_; lean_object* v___x_3583_; 
lean_inc_ref(v_presentation_3571_);
lean_dec_ref_known(v_x_3337_, 1);
lean_dec(v_reserve_3336_);
v_dateformat_3577_ = lean_ctor_get(v_config_3335_, 0);
lean_inc_ref(v_dateformat_3577_);
lean_dec_ref(v_config_3335_);
v_val_3578_ = lean_ctor_get(v_presentation_3571_, 0);
lean_inc(v_val_3578_);
lean_dec_ref_known(v_presentation_3571_, 1);
v_symbols_3579_ = lean_ctor_get(v_dateformat_3577_, 1);
lean_inc_ref(v_symbols_3579_);
lean_dec_ref(v_dateformat_3577_);
v___x_3580_ = lean_unsigned_to_nat(4u);
v___x_3581_ = lean_unbox(v_val_3578_);
lean_dec(v_val_3578_);
v___x_3582_ = l___private_Std_Time_Format_Basic_0__Std_Time_quarterNames(v_symbols_3579_, v___x_3581_);
lean_dec_ref(v_symbols_3579_);
v___x_3583_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseName(v___x_3580_, v___x_3582_, v_a_3338_);
if (lean_obj_tag(v___x_3583_) == 0)
{
lean_object* v_pos_3584_; lean_object* v_res_3585_; lean_object* v___x_3587_; uint8_t v_isShared_3588_; uint8_t v_isSharedCheck_3593_; 
v_pos_3584_ = lean_ctor_get(v___x_3583_, 0);
v_res_3585_ = lean_ctor_get(v___x_3583_, 1);
v_isSharedCheck_3593_ = !lean_is_exclusive(v___x_3583_);
if (v_isSharedCheck_3593_ == 0)
{
v___x_3587_ = v___x_3583_;
v_isShared_3588_ = v_isSharedCheck_3593_;
goto v_resetjp_3586_;
}
else
{
lean_inc(v_res_3585_);
lean_inc(v_pos_3584_);
lean_dec(v___x_3583_);
v___x_3587_ = lean_box(0);
v_isShared_3588_ = v_isSharedCheck_3593_;
goto v_resetjp_3586_;
}
v_resetjp_3586_:
{
lean_object* v___x_3589_; lean_object* v___x_3591_; 
v___x_3589_ = l___private_Std_Time_Format_Basic_0__Std_Time_quarterOfIndex(v_res_3585_);
if (v_isShared_3588_ == 0)
{
lean_ctor_set(v___x_3587_, 1, v___x_3589_);
v___x_3591_ = v___x_3587_;
goto v_reusejp_3590_;
}
else
{
lean_object* v_reuseFailAlloc_3592_; 
v_reuseFailAlloc_3592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3592_, 0, v_pos_3584_);
lean_ctor_set(v_reuseFailAlloc_3592_, 1, v___x_3589_);
v___x_3591_ = v_reuseFailAlloc_3592_;
goto v_reusejp_3590_;
}
v_reusejp_3590_:
{
return v___x_3591_;
}
}
}
else
{
lean_object* v_pos_3594_; lean_object* v_err_3595_; lean_object* v___x_3597_; uint8_t v_isShared_3598_; uint8_t v_isSharedCheck_3602_; 
v_pos_3594_ = lean_ctor_get(v___x_3583_, 0);
v_err_3595_ = lean_ctor_get(v___x_3583_, 1);
v_isSharedCheck_3602_ = !lean_is_exclusive(v___x_3583_);
if (v_isSharedCheck_3602_ == 0)
{
v___x_3597_ = v___x_3583_;
v_isShared_3598_ = v_isSharedCheck_3602_;
goto v_resetjp_3596_;
}
else
{
lean_inc(v_err_3595_);
lean_inc(v_pos_3594_);
lean_dec(v___x_3583_);
v___x_3597_ = lean_box(0);
v_isShared_3598_ = v_isSharedCheck_3602_;
goto v_resetjp_3596_;
}
v_resetjp_3596_:
{
lean_object* v___x_3600_; 
if (v_isShared_3598_ == 0)
{
v___x_3600_ = v___x_3597_;
goto v_reusejp_3599_;
}
else
{
lean_object* v_reuseFailAlloc_3601_; 
v_reuseFailAlloc_3601_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3601_, 0, v_pos_3594_);
lean_ctor_set(v_reuseFailAlloc_3601_, 1, v_err_3595_);
v___x_3600_ = v_reuseFailAlloc_3601_;
goto v_reusejp_3599_;
}
v_reusejp_3599_:
{
return v___x_3600_;
}
}
}
}
}
case 8:
{
lean_object* v_presentation_3603_; lean_object* v___x_3605_; uint8_t v_isShared_3606_; uint8_t v_isSharedCheck_3641_; 
v_presentation_3603_ = lean_ctor_get(v_x_3337_, 0);
v_isSharedCheck_3641_ = !lean_is_exclusive(v_x_3337_);
if (v_isSharedCheck_3641_ == 0)
{
v___x_3605_ = v_x_3337_;
v_isShared_3606_ = v_isSharedCheck_3641_;
goto v_resetjp_3604_;
}
else
{
lean_inc(v_presentation_3603_);
lean_dec(v_x_3337_);
v___x_3605_ = lean_box(0);
v_isShared_3606_ = v_isSharedCheck_3641_;
goto v_resetjp_3604_;
}
v_resetjp_3604_:
{
if (lean_obj_tag(v_presentation_3603_) == 0)
{
lean_object* v_val_3607_; lean_object* v___x_3608_; lean_object* v___x_3609_; lean_object* v___x_3611_; 
lean_dec_ref(v_config_3335_);
v_val_3607_ = lean_ctor_get(v_presentation_3603_, 0);
lean_inc(v_val_3607_);
v___x_3608_ = lean_unsigned_to_nat(1u);
v___x_3609_ = lean_unsigned_to_nat(4u);
if (v_isShared_3606_ == 0)
{
lean_ctor_set_tag(v___x_3605_, 7);
v___x_3611_ = v___x_3605_;
goto v_reusejp_3610_;
}
else
{
lean_object* v_reuseFailAlloc_3614_; 
v_reuseFailAlloc_3614_ = lean_alloc_ctor(7, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3614_, 0, v_presentation_3603_);
v___x_3611_ = v_reuseFailAlloc_3614_;
goto v_reusejp_3610_;
}
v_reusejp_3610_:
{
lean_object* v___x_3612_; lean_object* v___x_3613_; 
v___x_3612_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseField___boxed), 4, 3);
lean_closure_set(v___x_3612_, 0, v___x_3611_);
lean_closure_set(v___x_3612_, 1, v_val_3607_);
lean_closure_set(v___x_3612_, 2, v_reserve_3336_);
v___x_3613_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded(v___x_3608_, v___x_3609_, v___x_3612_, v_a_3338_);
return v___x_3613_;
}
}
else
{
lean_object* v_dateformat_3615_; lean_object* v_val_3616_; lean_object* v_symbols_3617_; lean_object* v___x_3618_; uint8_t v___x_3619_; lean_object* v___x_3620_; lean_object* v___x_3621_; 
lean_del_object(v___x_3605_);
lean_dec(v_reserve_3336_);
v_dateformat_3615_ = lean_ctor_get(v_config_3335_, 0);
lean_inc_ref(v_dateformat_3615_);
lean_dec_ref(v_config_3335_);
v_val_3616_ = lean_ctor_get(v_presentation_3603_, 0);
lean_inc(v_val_3616_);
lean_dec_ref_known(v_presentation_3603_, 1);
v_symbols_3617_ = lean_ctor_get(v_dateformat_3615_, 1);
lean_inc_ref(v_symbols_3617_);
lean_dec_ref(v_dateformat_3615_);
v___x_3618_ = lean_unsigned_to_nat(4u);
v___x_3619_ = lean_unbox(v_val_3616_);
lean_dec(v_val_3616_);
v___x_3620_ = l___private_Std_Time_Format_Basic_0__Std_Time_quarterNames(v_symbols_3617_, v___x_3619_);
lean_dec_ref(v_symbols_3617_);
v___x_3621_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseName(v___x_3618_, v___x_3620_, v_a_3338_);
if (lean_obj_tag(v___x_3621_) == 0)
{
lean_object* v_pos_3622_; lean_object* v_res_3623_; lean_object* v___x_3625_; uint8_t v_isShared_3626_; uint8_t v_isSharedCheck_3631_; 
v_pos_3622_ = lean_ctor_get(v___x_3621_, 0);
v_res_3623_ = lean_ctor_get(v___x_3621_, 1);
v_isSharedCheck_3631_ = !lean_is_exclusive(v___x_3621_);
if (v_isSharedCheck_3631_ == 0)
{
v___x_3625_ = v___x_3621_;
v_isShared_3626_ = v_isSharedCheck_3631_;
goto v_resetjp_3624_;
}
else
{
lean_inc(v_res_3623_);
lean_inc(v_pos_3622_);
lean_dec(v___x_3621_);
v___x_3625_ = lean_box(0);
v_isShared_3626_ = v_isSharedCheck_3631_;
goto v_resetjp_3624_;
}
v_resetjp_3624_:
{
lean_object* v___x_3627_; lean_object* v___x_3629_; 
v___x_3627_ = l___private_Std_Time_Format_Basic_0__Std_Time_quarterOfIndex(v_res_3623_);
if (v_isShared_3626_ == 0)
{
lean_ctor_set(v___x_3625_, 1, v___x_3627_);
v___x_3629_ = v___x_3625_;
goto v_reusejp_3628_;
}
else
{
lean_object* v_reuseFailAlloc_3630_; 
v_reuseFailAlloc_3630_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3630_, 0, v_pos_3622_);
lean_ctor_set(v_reuseFailAlloc_3630_, 1, v___x_3627_);
v___x_3629_ = v_reuseFailAlloc_3630_;
goto v_reusejp_3628_;
}
v_reusejp_3628_:
{
return v___x_3629_;
}
}
}
else
{
lean_object* v_pos_3632_; lean_object* v_err_3633_; lean_object* v___x_3635_; uint8_t v_isShared_3636_; uint8_t v_isSharedCheck_3640_; 
v_pos_3632_ = lean_ctor_get(v___x_3621_, 0);
v_err_3633_ = lean_ctor_get(v___x_3621_, 1);
v_isSharedCheck_3640_ = !lean_is_exclusive(v___x_3621_);
if (v_isSharedCheck_3640_ == 0)
{
v___x_3635_ = v___x_3621_;
v_isShared_3636_ = v_isSharedCheck_3640_;
goto v_resetjp_3634_;
}
else
{
lean_inc(v_err_3633_);
lean_inc(v_pos_3632_);
lean_dec(v___x_3621_);
v___x_3635_ = lean_box(0);
v_isShared_3636_ = v_isSharedCheck_3640_;
goto v_resetjp_3634_;
}
v_resetjp_3634_:
{
lean_object* v___x_3638_; 
if (v_isShared_3636_ == 0)
{
v___x_3638_ = v___x_3635_;
goto v_reusejp_3637_;
}
else
{
lean_object* v_reuseFailAlloc_3639_; 
v_reuseFailAlloc_3639_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3639_, 0, v_pos_3632_);
lean_ctor_set(v_reuseFailAlloc_3639_, 1, v_err_3633_);
v___x_3638_ = v_reuseFailAlloc_3639_;
goto v_reusejp_3637_;
}
v_reusejp_3637_:
{
return v___x_3638_;
}
}
}
}
}
}
case 9:
{
lean_object* v_presentation_3642_; 
lean_dec_ref(v_config_3335_);
v_presentation_3642_ = lean_ctor_get(v_x_3337_, 0);
lean_inc(v_presentation_3642_);
lean_dec_ref_known(v_x_3337_, 1);
switch(lean_obj_tag(v_presentation_3642_))
{
case 0:
{
lean_object* v___x_3643_; lean_object* v___x_3644_; lean_object* v___x_3645_; 
v___x_3643_ = lean_unsigned_to_nat(1u);
v___x_3644_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseVarWidthNum___boxed), 3, 2);
lean_closure_set(v___x_3644_, 0, v___x_3643_);
lean_closure_set(v___x_3644_, 1, v_reserve_3336_);
v___x_3645_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseSigned(v___x_3644_, v_a_3338_);
return v___x_3645_;
}
case 1:
{
lean_object* v___x_3646_; lean_object* v___x_3647_; 
lean_dec(v_reserve_3336_);
v___x_3646_ = lean_unsigned_to_nat(2u);
v___x_3647_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNum(v___x_3646_, v_a_3338_);
if (lean_obj_tag(v___x_3647_) == 0)
{
lean_object* v_pos_3648_; lean_object* v_res_3649_; lean_object* v___x_3651_; uint8_t v_isShared_3652_; uint8_t v_isSharedCheck_3659_; 
v_pos_3648_ = lean_ctor_get(v___x_3647_, 0);
v_res_3649_ = lean_ctor_get(v___x_3647_, 1);
v_isSharedCheck_3659_ = !lean_is_exclusive(v___x_3647_);
if (v_isSharedCheck_3659_ == 0)
{
v___x_3651_ = v___x_3647_;
v_isShared_3652_ = v_isSharedCheck_3659_;
goto v_resetjp_3650_;
}
else
{
lean_inc(v_res_3649_);
lean_inc(v_pos_3648_);
lean_dec(v___x_3647_);
v___x_3651_ = lean_box(0);
v_isShared_3652_ = v_isSharedCheck_3659_;
goto v_resetjp_3650_;
}
v_resetjp_3650_:
{
lean_object* v___x_3653_; lean_object* v___x_3654_; lean_object* v___x_3655_; lean_object* v___x_3657_; 
v___x_3653_ = lean_nat_to_int(v_res_3649_);
v___x_3654_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__0);
v___x_3655_ = lean_int_add(v___x_3654_, v___x_3653_);
lean_dec(v___x_3653_);
if (v_isShared_3652_ == 0)
{
lean_ctor_set(v___x_3651_, 1, v___x_3655_);
v___x_3657_ = v___x_3651_;
goto v_reusejp_3656_;
}
else
{
lean_object* v_reuseFailAlloc_3658_; 
v_reuseFailAlloc_3658_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3658_, 0, v_pos_3648_);
lean_ctor_set(v_reuseFailAlloc_3658_, 1, v___x_3655_);
v___x_3657_ = v_reuseFailAlloc_3658_;
goto v_reusejp_3656_;
}
v_reusejp_3656_:
{
return v___x_3657_;
}
}
}
else
{
lean_object* v_pos_3660_; lean_object* v_err_3661_; lean_object* v___x_3663_; uint8_t v_isShared_3664_; uint8_t v_isSharedCheck_3668_; 
v_pos_3660_ = lean_ctor_get(v___x_3647_, 0);
v_err_3661_ = lean_ctor_get(v___x_3647_, 1);
v_isSharedCheck_3668_ = !lean_is_exclusive(v___x_3647_);
if (v_isSharedCheck_3668_ == 0)
{
v___x_3663_ = v___x_3647_;
v_isShared_3664_ = v_isSharedCheck_3668_;
goto v_resetjp_3662_;
}
else
{
lean_inc(v_err_3661_);
lean_inc(v_pos_3660_);
lean_dec(v___x_3647_);
v___x_3663_ = lean_box(0);
v_isShared_3664_ = v_isSharedCheck_3668_;
goto v_resetjp_3662_;
}
v_resetjp_3662_:
{
lean_object* v___x_3666_; 
if (v_isShared_3664_ == 0)
{
v___x_3666_ = v___x_3663_;
goto v_reusejp_3665_;
}
else
{
lean_object* v_reuseFailAlloc_3667_; 
v_reuseFailAlloc_3667_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3667_, 0, v_pos_3660_);
lean_ctor_set(v_reuseFailAlloc_3667_, 1, v_err_3661_);
v___x_3666_ = v_reuseFailAlloc_3667_;
goto v_reusejp_3665_;
}
v_reusejp_3665_:
{
return v___x_3666_;
}
}
}
}
case 2:
{
uint8_t v___x_3669_; lean_object* v___x_3670_; 
v___x_3669_ = 1;
v___x_3670_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseFourDigitYear(v___x_3669_, v_reserve_3336_, v_a_3338_);
lean_dec(v_reserve_3336_);
return v___x_3670_;
}
default: 
{
lean_object* v_num_3671_; lean_object* v___x_3672_; lean_object* v___x_3673_; 
v_num_3671_ = lean_ctor_get(v_presentation_3642_, 0);
lean_inc(v_num_3671_);
lean_dec_ref_known(v_presentation_3642_, 1);
v___x_3672_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseVarWidthNum___boxed), 3, 2);
lean_closure_set(v___x_3672_, 0, v_num_3671_);
lean_closure_set(v___x_3672_, 1, v_reserve_3336_);
v___x_3673_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseSigned(v___x_3672_, v_a_3338_);
return v___x_3673_;
}
}
}
case 10:
{
lean_object* v_presentation_3674_; lean_object* v___x_3675_; lean_object* v___x_3676_; lean_object* v___x_3677_; lean_object* v___x_3678_; 
lean_dec_ref(v_config_3335_);
v_presentation_3674_ = lean_ctor_get(v_x_3337_, 0);
lean_inc(v_presentation_3674_);
v___x_3675_ = lean_unsigned_to_nat(1u);
v___x_3676_ = lean_unsigned_to_nat(53u);
v___x_3677_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseField___boxed), 4, 3);
lean_closure_set(v___x_3677_, 0, v_x_3337_);
lean_closure_set(v___x_3677_, 1, v_presentation_3674_);
lean_closure_set(v___x_3677_, 2, v_reserve_3336_);
v___x_3678_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded(v___x_3675_, v___x_3676_, v___x_3677_, v_a_3338_);
return v___x_3678_;
}
case 11:
{
lean_object* v_presentation_3679_; lean_object* v___x_3680_; lean_object* v___x_3681_; lean_object* v___x_3682_; lean_object* v___x_3683_; 
lean_dec_ref(v_config_3335_);
v_presentation_3679_ = lean_ctor_get(v_x_3337_, 0);
lean_inc(v_presentation_3679_);
v___x_3680_ = lean_unsigned_to_nat(1u);
v___x_3681_ = lean_unsigned_to_nat(6u);
v___x_3682_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseField___boxed), 4, 3);
lean_closure_set(v___x_3682_, 0, v_x_3337_);
lean_closure_set(v___x_3682_, 1, v_presentation_3679_);
lean_closure_set(v___x_3682_, 2, v_reserve_3336_);
v___x_3683_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded(v___x_3680_, v___x_3681_, v___x_3682_, v_a_3338_);
return v___x_3683_;
}
case 12:
{
lean_object* v_dateformat_3684_; uint8_t v_presentation_3685_; lean_object* v_symbols_3686_; lean_object* v___x_3687_; lean_object* v___x_3688_; lean_object* v___x_3689_; 
lean_dec(v_reserve_3336_);
v_dateformat_3684_ = lean_ctor_get(v_config_3335_, 0);
lean_inc_ref(v_dateformat_3684_);
lean_dec_ref(v_config_3335_);
v_presentation_3685_ = lean_ctor_get_uint8(v_x_3337_, 0);
lean_dec_ref_known(v_x_3337_, 0);
v_symbols_3686_ = lean_ctor_get(v_dateformat_3684_, 1);
lean_inc_ref(v_symbols_3686_);
lean_dec_ref(v_dateformat_3684_);
v___x_3687_ = lean_unsigned_to_nat(7u);
v___x_3688_ = l___private_Std_Time_Format_Basic_0__Std_Time_weekdayNames(v_symbols_3686_, v_presentation_3685_);
lean_dec_ref(v_symbols_3686_);
v___x_3689_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseName(v___x_3687_, v___x_3688_, v_a_3338_);
if (lean_obj_tag(v___x_3689_) == 0)
{
lean_object* v_pos_3690_; lean_object* v_res_3691_; lean_object* v___x_3693_; uint8_t v_isShared_3694_; uint8_t v_isSharedCheck_3700_; 
v_pos_3690_ = lean_ctor_get(v___x_3689_, 0);
v_res_3691_ = lean_ctor_get(v___x_3689_, 1);
v_isSharedCheck_3700_ = !lean_is_exclusive(v___x_3689_);
if (v_isSharedCheck_3700_ == 0)
{
v___x_3693_ = v___x_3689_;
v_isShared_3694_ = v_isSharedCheck_3700_;
goto v_resetjp_3692_;
}
else
{
lean_inc(v_res_3691_);
lean_inc(v_pos_3690_);
lean_dec(v___x_3689_);
v___x_3693_ = lean_box(0);
v_isShared_3694_ = v_isSharedCheck_3700_;
goto v_resetjp_3692_;
}
v_resetjp_3692_:
{
uint8_t v___x_3695_; lean_object* v___x_3696_; lean_object* v___x_3698_; 
v___x_3695_ = l___private_Std_Time_Format_Basic_0__Std_Time_weekdayOfIndex(v_res_3691_);
v___x_3696_ = lean_box(v___x_3695_);
if (v_isShared_3694_ == 0)
{
lean_ctor_set(v___x_3693_, 1, v___x_3696_);
v___x_3698_ = v___x_3693_;
goto v_reusejp_3697_;
}
else
{
lean_object* v_reuseFailAlloc_3699_; 
v_reuseFailAlloc_3699_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3699_, 0, v_pos_3690_);
lean_ctor_set(v_reuseFailAlloc_3699_, 1, v___x_3696_);
v___x_3698_ = v_reuseFailAlloc_3699_;
goto v_reusejp_3697_;
}
v_reusejp_3697_:
{
return v___x_3698_;
}
}
}
else
{
lean_object* v_pos_3701_; lean_object* v_err_3702_; lean_object* v___x_3704_; uint8_t v_isShared_3705_; uint8_t v_isSharedCheck_3709_; 
v_pos_3701_ = lean_ctor_get(v___x_3689_, 0);
v_err_3702_ = lean_ctor_get(v___x_3689_, 1);
v_isSharedCheck_3709_ = !lean_is_exclusive(v___x_3689_);
if (v_isSharedCheck_3709_ == 0)
{
v___x_3704_ = v___x_3689_;
v_isShared_3705_ = v_isSharedCheck_3709_;
goto v_resetjp_3703_;
}
else
{
lean_inc(v_err_3702_);
lean_inc(v_pos_3701_);
lean_dec(v___x_3689_);
v___x_3704_ = lean_box(0);
v_isShared_3705_ = v_isSharedCheck_3709_;
goto v_resetjp_3703_;
}
v_resetjp_3703_:
{
lean_object* v___x_3707_; 
if (v_isShared_3705_ == 0)
{
v___x_3707_ = v___x_3704_;
goto v_reusejp_3706_;
}
else
{
lean_object* v_reuseFailAlloc_3708_; 
v_reuseFailAlloc_3708_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3708_, 0, v_pos_3701_);
lean_ctor_set(v_reuseFailAlloc_3708_, 1, v_err_3702_);
v___x_3707_ = v_reuseFailAlloc_3708_;
goto v_reusejp_3706_;
}
v_reusejp_3706_:
{
return v___x_3707_;
}
}
}
}
case 13:
{
lean_object* v_presentation_3710_; 
v_presentation_3710_ = lean_ctor_get(v_x_3337_, 0);
if (lean_obj_tag(v_presentation_3710_) == 0)
{
lean_object* v_val_3711_; lean_object* v___x_3712_; 
v_val_3711_ = lean_ctor_get(v_presentation_3710_, 0);
lean_inc(v_val_3711_);
v___x_3712_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseField(v_x_3337_, v_val_3711_, v_reserve_3336_, v_a_3338_);
lean_dec(v_reserve_3336_);
if (lean_obj_tag(v___x_3712_) == 0)
{
lean_object* v_pos_3713_; lean_object* v_res_3714_; lean_object* v___x_3716_; uint8_t v_isShared_3717_; uint8_t v_isSharedCheck_3747_; 
v_pos_3713_ = lean_ctor_get(v___x_3712_, 0);
v_res_3714_ = lean_ctor_get(v___x_3712_, 1);
v_isSharedCheck_3747_ = !lean_is_exclusive(v___x_3712_);
if (v_isSharedCheck_3747_ == 0)
{
v___x_3716_ = v___x_3712_;
v_isShared_3717_ = v_isSharedCheck_3747_;
goto v_resetjp_3715_;
}
else
{
lean_inc(v_res_3714_);
lean_inc(v_pos_3713_);
lean_dec(v___x_3712_);
v___x_3716_ = lean_box(0);
v_isShared_3717_ = v_isSharedCheck_3747_;
goto v_resetjp_3715_;
}
v_resetjp_3715_:
{
lean_object* v___x_3723_; uint8_t v___x_3724_; 
v___x_3723_ = lean_unsigned_to_nat(1u);
v___x_3724_ = lean_nat_dec_le(v___x_3723_, v_res_3714_);
if (v___x_3724_ == 0)
{
lean_dec(v_res_3714_);
lean_dec_ref(v_config_3335_);
goto v___jp_3718_;
}
else
{
lean_object* v___x_3725_; uint8_t v___x_3726_; 
v___x_3725_ = lean_unsigned_to_nat(7u);
v___x_3726_ = lean_nat_dec_le(v_res_3714_, v___x_3725_);
if (v___x_3726_ == 0)
{
lean_dec(v_res_3714_);
lean_dec_ref(v_config_3335_);
goto v___jp_3718_;
}
else
{
lean_object* v_dateformat_3727_; uint8_t v_firstDayOfWeek_3728_; lean_object* v___x_3729_; lean_object* v___x_3730_; lean_object* v___x_3731_; lean_object* v___x_3732_; lean_object* v___x_3733_; lean_object* v___x_3734_; lean_object* v___x_3735_; lean_object* v___x_3736_; lean_object* v___x_3737_; lean_object* v_range_3738_; lean_object* v___x_3739_; lean_object* v___x_3740_; lean_object* v___x_3741_; lean_object* v___x_3742_; lean_object* v___x_3743_; uint8_t v___x_3744_; lean_object* v___x_3745_; lean_object* v___x_3746_; 
lean_del_object(v___x_3716_);
v_dateformat_3727_ = lean_ctor_get(v_config_3335_, 0);
lean_inc_ref(v_dateformat_3727_);
lean_dec_ref(v_config_3335_);
v_firstDayOfWeek_3728_ = lean_ctor_get_uint8(v_dateformat_3727_, sizeof(void*)*2);
lean_dec_ref(v_dateformat_3727_);
v___x_3729_ = l_Std_Time_Weekday_toOrdinal(v_firstDayOfWeek_3728_);
v___x_3730_ = lean_nat_to_int(v_res_3714_);
v___x_3731_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_3732_ = lean_int_sub(v___x_3730_, v___x_3731_);
lean_dec(v___x_3730_);
v___x_3733_ = lean_int_add(v___x_3732_, v___x_3729_);
lean_dec(v___x_3729_);
lean_dec(v___x_3732_);
v___x_3734_ = lean_int_sub(v___x_3733_, v___x_3731_);
lean_dec(v___x_3733_);
v___x_3735_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__1, &l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__1_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__1);
v___x_3736_ = lean_int_emod(v___x_3734_, v___x_3735_);
lean_dec(v___x_3734_);
v___x_3737_ = lean_int_add(v___x_3736_, v___x_3731_);
lean_dec(v___x_3736_);
v_range_3738_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__4, &l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__4_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__4);
v___x_3739_ = lean_int_sub(v___x_3737_, v___x_3731_);
lean_dec(v___x_3737_);
v___x_3740_ = lean_int_emod(v___x_3739_, v_range_3738_);
lean_dec(v___x_3739_);
v___x_3741_ = lean_int_add(v___x_3740_, v_range_3738_);
lean_dec(v___x_3740_);
v___x_3742_ = lean_int_emod(v___x_3741_, v_range_3738_);
lean_dec(v___x_3741_);
v___x_3743_ = lean_int_add(v___x_3742_, v___x_3731_);
lean_dec(v___x_3742_);
v___x_3744_ = l_Std_Time_Weekday_ofOrdinal(v___x_3743_);
lean_dec(v___x_3743_);
v___x_3745_ = lean_box(v___x_3744_);
v___x_3746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3746_, 0, v_pos_3713_);
lean_ctor_set(v___x_3746_, 1, v___x_3745_);
return v___x_3746_;
}
}
v___jp_3718_:
{
lean_object* v___x_3719_; lean_object* v___x_3721_; 
v___x_3719_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__2));
if (v_isShared_3717_ == 0)
{
lean_ctor_set_tag(v___x_3716_, 1);
lean_ctor_set(v___x_3716_, 1, v___x_3719_);
v___x_3721_ = v___x_3716_;
goto v_reusejp_3720_;
}
else
{
lean_object* v_reuseFailAlloc_3722_; 
v_reuseFailAlloc_3722_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3722_, 0, v_pos_3713_);
lean_ctor_set(v_reuseFailAlloc_3722_, 1, v___x_3719_);
v___x_3721_ = v_reuseFailAlloc_3722_;
goto v_reusejp_3720_;
}
v_reusejp_3720_:
{
return v___x_3721_;
}
}
}
}
else
{
lean_object* v_pos_3748_; lean_object* v_err_3749_; lean_object* v___x_3751_; uint8_t v_isShared_3752_; uint8_t v_isSharedCheck_3756_; 
lean_dec_ref(v_config_3335_);
v_pos_3748_ = lean_ctor_get(v___x_3712_, 0);
v_err_3749_ = lean_ctor_get(v___x_3712_, 1);
v_isSharedCheck_3756_ = !lean_is_exclusive(v___x_3712_);
if (v_isSharedCheck_3756_ == 0)
{
v___x_3751_ = v___x_3712_;
v_isShared_3752_ = v_isSharedCheck_3756_;
goto v_resetjp_3750_;
}
else
{
lean_inc(v_err_3749_);
lean_inc(v_pos_3748_);
lean_dec(v___x_3712_);
v___x_3751_ = lean_box(0);
v_isShared_3752_ = v_isSharedCheck_3756_;
goto v_resetjp_3750_;
}
v_resetjp_3750_:
{
lean_object* v___x_3754_; 
if (v_isShared_3752_ == 0)
{
v___x_3754_ = v___x_3751_;
goto v_reusejp_3753_;
}
else
{
lean_object* v_reuseFailAlloc_3755_; 
v_reuseFailAlloc_3755_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3755_, 0, v_pos_3748_);
lean_ctor_set(v_reuseFailAlloc_3755_, 1, v_err_3749_);
v___x_3754_ = v_reuseFailAlloc_3755_;
goto v_reusejp_3753_;
}
v_reusejp_3753_:
{
return v___x_3754_;
}
}
}
}
else
{
lean_object* v_dateformat_3757_; lean_object* v_val_3758_; lean_object* v_symbols_3759_; lean_object* v___x_3760_; uint8_t v___x_3761_; lean_object* v___x_3762_; lean_object* v___x_3763_; 
lean_inc_ref(v_presentation_3710_);
lean_dec_ref_known(v_x_3337_, 1);
lean_dec(v_reserve_3336_);
v_dateformat_3757_ = lean_ctor_get(v_config_3335_, 0);
lean_inc_ref(v_dateformat_3757_);
lean_dec_ref(v_config_3335_);
v_val_3758_ = lean_ctor_get(v_presentation_3710_, 0);
lean_inc(v_val_3758_);
lean_dec_ref_known(v_presentation_3710_, 1);
v_symbols_3759_ = lean_ctor_get(v_dateformat_3757_, 1);
lean_inc_ref(v_symbols_3759_);
lean_dec_ref(v_dateformat_3757_);
v___x_3760_ = lean_unsigned_to_nat(7u);
v___x_3761_ = lean_unbox(v_val_3758_);
lean_dec(v_val_3758_);
v___x_3762_ = l___private_Std_Time_Format_Basic_0__Std_Time_weekdayNames(v_symbols_3759_, v___x_3761_);
lean_dec_ref(v_symbols_3759_);
v___x_3763_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseName(v___x_3760_, v___x_3762_, v_a_3338_);
if (lean_obj_tag(v___x_3763_) == 0)
{
lean_object* v_pos_3764_; lean_object* v_res_3765_; lean_object* v___x_3767_; uint8_t v_isShared_3768_; uint8_t v_isSharedCheck_3774_; 
v_pos_3764_ = lean_ctor_get(v___x_3763_, 0);
v_res_3765_ = lean_ctor_get(v___x_3763_, 1);
v_isSharedCheck_3774_ = !lean_is_exclusive(v___x_3763_);
if (v_isSharedCheck_3774_ == 0)
{
v___x_3767_ = v___x_3763_;
v_isShared_3768_ = v_isSharedCheck_3774_;
goto v_resetjp_3766_;
}
else
{
lean_inc(v_res_3765_);
lean_inc(v_pos_3764_);
lean_dec(v___x_3763_);
v___x_3767_ = lean_box(0);
v_isShared_3768_ = v_isSharedCheck_3774_;
goto v_resetjp_3766_;
}
v_resetjp_3766_:
{
uint8_t v___x_3769_; lean_object* v___x_3770_; lean_object* v___x_3772_; 
v___x_3769_ = l___private_Std_Time_Format_Basic_0__Std_Time_weekdayOfIndex(v_res_3765_);
v___x_3770_ = lean_box(v___x_3769_);
if (v_isShared_3768_ == 0)
{
lean_ctor_set(v___x_3767_, 1, v___x_3770_);
v___x_3772_ = v___x_3767_;
goto v_reusejp_3771_;
}
else
{
lean_object* v_reuseFailAlloc_3773_; 
v_reuseFailAlloc_3773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3773_, 0, v_pos_3764_);
lean_ctor_set(v_reuseFailAlloc_3773_, 1, v___x_3770_);
v___x_3772_ = v_reuseFailAlloc_3773_;
goto v_reusejp_3771_;
}
v_reusejp_3771_:
{
return v___x_3772_;
}
}
}
else
{
lean_object* v_pos_3775_; lean_object* v_err_3776_; lean_object* v___x_3778_; uint8_t v_isShared_3779_; uint8_t v_isSharedCheck_3783_; 
v_pos_3775_ = lean_ctor_get(v___x_3763_, 0);
v_err_3776_ = lean_ctor_get(v___x_3763_, 1);
v_isSharedCheck_3783_ = !lean_is_exclusive(v___x_3763_);
if (v_isSharedCheck_3783_ == 0)
{
v___x_3778_ = v___x_3763_;
v_isShared_3779_ = v_isSharedCheck_3783_;
goto v_resetjp_3777_;
}
else
{
lean_inc(v_err_3776_);
lean_inc(v_pos_3775_);
lean_dec(v___x_3763_);
v___x_3778_ = lean_box(0);
v_isShared_3779_ = v_isSharedCheck_3783_;
goto v_resetjp_3777_;
}
v_resetjp_3777_:
{
lean_object* v___x_3781_; 
if (v_isShared_3779_ == 0)
{
v___x_3781_ = v___x_3778_;
goto v_reusejp_3780_;
}
else
{
lean_object* v_reuseFailAlloc_3782_; 
v_reuseFailAlloc_3782_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3782_, 0, v_pos_3775_);
lean_ctor_set(v_reuseFailAlloc_3782_, 1, v_err_3776_);
v___x_3781_ = v_reuseFailAlloc_3782_;
goto v_reusejp_3780_;
}
v_reusejp_3780_:
{
return v___x_3781_;
}
}
}
}
}
case 14:
{
lean_object* v_presentation_3784_; lean_object* v___x_3786_; uint8_t v_isShared_3787_; uint8_t v_isSharedCheck_3864_; 
v_presentation_3784_ = lean_ctor_get(v_x_3337_, 0);
v_isSharedCheck_3864_ = !lean_is_exclusive(v_x_3337_);
if (v_isSharedCheck_3864_ == 0)
{
v___x_3786_ = v_x_3337_;
v_isShared_3787_ = v_isSharedCheck_3864_;
goto v_resetjp_3785_;
}
else
{
lean_inc(v_presentation_3784_);
lean_dec(v_x_3337_);
v___x_3786_ = lean_box(0);
v_isShared_3787_ = v_isSharedCheck_3864_;
goto v_resetjp_3785_;
}
v_resetjp_3785_:
{
if (lean_obj_tag(v_presentation_3784_) == 0)
{
lean_object* v_val_3788_; lean_object* v___x_3790_; 
v_val_3788_ = lean_ctor_get(v_presentation_3784_, 0);
lean_inc(v_val_3788_);
if (v_isShared_3787_ == 0)
{
lean_ctor_set_tag(v___x_3786_, 13);
v___x_3790_ = v___x_3786_;
goto v_reusejp_3789_;
}
else
{
lean_object* v_reuseFailAlloc_3836_; 
v_reuseFailAlloc_3836_ = lean_alloc_ctor(13, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3836_, 0, v_presentation_3784_);
v___x_3790_ = v_reuseFailAlloc_3836_;
goto v_reusejp_3789_;
}
v_reusejp_3789_:
{
lean_object* v___x_3791_; 
v___x_3791_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseField(v___x_3790_, v_val_3788_, v_reserve_3336_, v_a_3338_);
lean_dec(v_reserve_3336_);
if (lean_obj_tag(v___x_3791_) == 0)
{
lean_object* v_pos_3792_; lean_object* v_res_3793_; lean_object* v___x_3795_; uint8_t v_isShared_3796_; uint8_t v_isSharedCheck_3826_; 
v_pos_3792_ = lean_ctor_get(v___x_3791_, 0);
v_res_3793_ = lean_ctor_get(v___x_3791_, 1);
v_isSharedCheck_3826_ = !lean_is_exclusive(v___x_3791_);
if (v_isSharedCheck_3826_ == 0)
{
v___x_3795_ = v___x_3791_;
v_isShared_3796_ = v_isSharedCheck_3826_;
goto v_resetjp_3794_;
}
else
{
lean_inc(v_res_3793_);
lean_inc(v_pos_3792_);
lean_dec(v___x_3791_);
v___x_3795_ = lean_box(0);
v_isShared_3796_ = v_isSharedCheck_3826_;
goto v_resetjp_3794_;
}
v_resetjp_3794_:
{
lean_object* v___x_3802_; uint8_t v___x_3803_; 
v___x_3802_ = lean_unsigned_to_nat(1u);
v___x_3803_ = lean_nat_dec_le(v___x_3802_, v_res_3793_);
if (v___x_3803_ == 0)
{
lean_dec(v_res_3793_);
lean_dec_ref(v_config_3335_);
goto v___jp_3797_;
}
else
{
lean_object* v___x_3804_; uint8_t v___x_3805_; 
v___x_3804_ = lean_unsigned_to_nat(7u);
v___x_3805_ = lean_nat_dec_le(v_res_3793_, v___x_3804_);
if (v___x_3805_ == 0)
{
lean_dec(v_res_3793_);
lean_dec_ref(v_config_3335_);
goto v___jp_3797_;
}
else
{
lean_object* v_dateformat_3806_; uint8_t v_firstDayOfWeek_3807_; lean_object* v___x_3808_; lean_object* v___x_3809_; lean_object* v___x_3810_; lean_object* v___x_3811_; lean_object* v___x_3812_; lean_object* v___x_3813_; lean_object* v___x_3814_; lean_object* v___x_3815_; lean_object* v___x_3816_; lean_object* v_range_3817_; lean_object* v___x_3818_; lean_object* v___x_3819_; lean_object* v___x_3820_; lean_object* v___x_3821_; lean_object* v___x_3822_; uint8_t v___x_3823_; lean_object* v___x_3824_; lean_object* v___x_3825_; 
lean_del_object(v___x_3795_);
v_dateformat_3806_ = lean_ctor_get(v_config_3335_, 0);
lean_inc_ref(v_dateformat_3806_);
lean_dec_ref(v_config_3335_);
v_firstDayOfWeek_3807_ = lean_ctor_get_uint8(v_dateformat_3806_, sizeof(void*)*2);
lean_dec_ref(v_dateformat_3806_);
v___x_3808_ = l_Std_Time_Weekday_toOrdinal(v_firstDayOfWeek_3807_);
v___x_3809_ = lean_nat_to_int(v_res_3793_);
v___x_3810_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_3811_ = lean_int_sub(v___x_3809_, v___x_3810_);
lean_dec(v___x_3809_);
v___x_3812_ = lean_int_add(v___x_3811_, v___x_3808_);
lean_dec(v___x_3808_);
lean_dec(v___x_3811_);
v___x_3813_ = lean_int_sub(v___x_3812_, v___x_3810_);
lean_dec(v___x_3812_);
v___x_3814_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__1, &l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__1_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__1);
v___x_3815_ = lean_int_emod(v___x_3813_, v___x_3814_);
lean_dec(v___x_3813_);
v___x_3816_ = lean_int_add(v___x_3815_, v___x_3810_);
lean_dec(v___x_3815_);
v_range_3817_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__4, &l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__4_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__4);
v___x_3818_ = lean_int_sub(v___x_3816_, v___x_3810_);
lean_dec(v___x_3816_);
v___x_3819_ = lean_int_emod(v___x_3818_, v_range_3817_);
lean_dec(v___x_3818_);
v___x_3820_ = lean_int_add(v___x_3819_, v_range_3817_);
lean_dec(v___x_3819_);
v___x_3821_ = lean_int_emod(v___x_3820_, v_range_3817_);
lean_dec(v___x_3820_);
v___x_3822_ = lean_int_add(v___x_3821_, v___x_3810_);
lean_dec(v___x_3821_);
v___x_3823_ = l_Std_Time_Weekday_ofOrdinal(v___x_3822_);
lean_dec(v___x_3822_);
v___x_3824_ = lean_box(v___x_3823_);
v___x_3825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3825_, 0, v_pos_3792_);
lean_ctor_set(v___x_3825_, 1, v___x_3824_);
return v___x_3825_;
}
}
v___jp_3797_:
{
lean_object* v___x_3798_; lean_object* v___x_3800_; 
v___x_3798_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__2));
if (v_isShared_3796_ == 0)
{
lean_ctor_set_tag(v___x_3795_, 1);
lean_ctor_set(v___x_3795_, 1, v___x_3798_);
v___x_3800_ = v___x_3795_;
goto v_reusejp_3799_;
}
else
{
lean_object* v_reuseFailAlloc_3801_; 
v_reuseFailAlloc_3801_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3801_, 0, v_pos_3792_);
lean_ctor_set(v_reuseFailAlloc_3801_, 1, v___x_3798_);
v___x_3800_ = v_reuseFailAlloc_3801_;
goto v_reusejp_3799_;
}
v_reusejp_3799_:
{
return v___x_3800_;
}
}
}
}
else
{
lean_object* v_pos_3827_; lean_object* v_err_3828_; lean_object* v___x_3830_; uint8_t v_isShared_3831_; uint8_t v_isSharedCheck_3835_; 
lean_dec_ref(v_config_3335_);
v_pos_3827_ = lean_ctor_get(v___x_3791_, 0);
v_err_3828_ = lean_ctor_get(v___x_3791_, 1);
v_isSharedCheck_3835_ = !lean_is_exclusive(v___x_3791_);
if (v_isSharedCheck_3835_ == 0)
{
v___x_3830_ = v___x_3791_;
v_isShared_3831_ = v_isSharedCheck_3835_;
goto v_resetjp_3829_;
}
else
{
lean_inc(v_err_3828_);
lean_inc(v_pos_3827_);
lean_dec(v___x_3791_);
v___x_3830_ = lean_box(0);
v_isShared_3831_ = v_isSharedCheck_3835_;
goto v_resetjp_3829_;
}
v_resetjp_3829_:
{
lean_object* v___x_3833_; 
if (v_isShared_3831_ == 0)
{
v___x_3833_ = v___x_3830_;
goto v_reusejp_3832_;
}
else
{
lean_object* v_reuseFailAlloc_3834_; 
v_reuseFailAlloc_3834_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3834_, 0, v_pos_3827_);
lean_ctor_set(v_reuseFailAlloc_3834_, 1, v_err_3828_);
v___x_3833_ = v_reuseFailAlloc_3834_;
goto v_reusejp_3832_;
}
v_reusejp_3832_:
{
return v___x_3833_;
}
}
}
}
}
else
{
lean_object* v_dateformat_3837_; lean_object* v_val_3838_; lean_object* v_symbols_3839_; lean_object* v___x_3840_; uint8_t v___x_3841_; lean_object* v___x_3842_; lean_object* v___x_3843_; 
lean_del_object(v___x_3786_);
lean_dec(v_reserve_3336_);
v_dateformat_3837_ = lean_ctor_get(v_config_3335_, 0);
lean_inc_ref(v_dateformat_3837_);
lean_dec_ref(v_config_3335_);
v_val_3838_ = lean_ctor_get(v_presentation_3784_, 0);
lean_inc(v_val_3838_);
lean_dec_ref_known(v_presentation_3784_, 1);
v_symbols_3839_ = lean_ctor_get(v_dateformat_3837_, 1);
lean_inc_ref(v_symbols_3839_);
lean_dec_ref(v_dateformat_3837_);
v___x_3840_ = lean_unsigned_to_nat(7u);
v___x_3841_ = lean_unbox(v_val_3838_);
lean_dec(v_val_3838_);
v___x_3842_ = l___private_Std_Time_Format_Basic_0__Std_Time_weekdayNames(v_symbols_3839_, v___x_3841_);
lean_dec_ref(v_symbols_3839_);
v___x_3843_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseName(v___x_3840_, v___x_3842_, v_a_3338_);
if (lean_obj_tag(v___x_3843_) == 0)
{
lean_object* v_pos_3844_; lean_object* v_res_3845_; lean_object* v___x_3847_; uint8_t v_isShared_3848_; uint8_t v_isSharedCheck_3854_; 
v_pos_3844_ = lean_ctor_get(v___x_3843_, 0);
v_res_3845_ = lean_ctor_get(v___x_3843_, 1);
v_isSharedCheck_3854_ = !lean_is_exclusive(v___x_3843_);
if (v_isSharedCheck_3854_ == 0)
{
v___x_3847_ = v___x_3843_;
v_isShared_3848_ = v_isSharedCheck_3854_;
goto v_resetjp_3846_;
}
else
{
lean_inc(v_res_3845_);
lean_inc(v_pos_3844_);
lean_dec(v___x_3843_);
v___x_3847_ = lean_box(0);
v_isShared_3848_ = v_isSharedCheck_3854_;
goto v_resetjp_3846_;
}
v_resetjp_3846_:
{
uint8_t v___x_3849_; lean_object* v___x_3850_; lean_object* v___x_3852_; 
v___x_3849_ = l___private_Std_Time_Format_Basic_0__Std_Time_weekdayOfIndex(v_res_3845_);
v___x_3850_ = lean_box(v___x_3849_);
if (v_isShared_3848_ == 0)
{
lean_ctor_set(v___x_3847_, 1, v___x_3850_);
v___x_3852_ = v___x_3847_;
goto v_reusejp_3851_;
}
else
{
lean_object* v_reuseFailAlloc_3853_; 
v_reuseFailAlloc_3853_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3853_, 0, v_pos_3844_);
lean_ctor_set(v_reuseFailAlloc_3853_, 1, v___x_3850_);
v___x_3852_ = v_reuseFailAlloc_3853_;
goto v_reusejp_3851_;
}
v_reusejp_3851_:
{
return v___x_3852_;
}
}
}
else
{
lean_object* v_pos_3855_; lean_object* v_err_3856_; lean_object* v___x_3858_; uint8_t v_isShared_3859_; uint8_t v_isSharedCheck_3863_; 
v_pos_3855_ = lean_ctor_get(v___x_3843_, 0);
v_err_3856_ = lean_ctor_get(v___x_3843_, 1);
v_isSharedCheck_3863_ = !lean_is_exclusive(v___x_3843_);
if (v_isSharedCheck_3863_ == 0)
{
v___x_3858_ = v___x_3843_;
v_isShared_3859_ = v_isSharedCheck_3863_;
goto v_resetjp_3857_;
}
else
{
lean_inc(v_err_3856_);
lean_inc(v_pos_3855_);
lean_dec(v___x_3843_);
v___x_3858_ = lean_box(0);
v_isShared_3859_ = v_isSharedCheck_3863_;
goto v_resetjp_3857_;
}
v_resetjp_3857_:
{
lean_object* v___x_3861_; 
if (v_isShared_3859_ == 0)
{
v___x_3861_ = v___x_3858_;
goto v_reusejp_3860_;
}
else
{
lean_object* v_reuseFailAlloc_3862_; 
v_reuseFailAlloc_3862_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3862_, 0, v_pos_3855_);
lean_ctor_set(v_reuseFailAlloc_3862_, 1, v_err_3856_);
v___x_3861_ = v_reuseFailAlloc_3862_;
goto v_reusejp_3860_;
}
v_reusejp_3860_:
{
return v___x_3861_;
}
}
}
}
}
}
case 15:
{
lean_object* v_presentation_3865_; lean_object* v___x_3866_; lean_object* v___x_3867_; lean_object* v___x_3868_; lean_object* v___x_3869_; 
lean_dec_ref(v_config_3335_);
v_presentation_3865_ = lean_ctor_get(v_x_3337_, 0);
lean_inc(v_presentation_3865_);
v___x_3866_ = lean_unsigned_to_nat(1u);
v___x_3867_ = lean_unsigned_to_nat(5u);
v___x_3868_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseField___boxed), 4, 3);
lean_closure_set(v___x_3868_, 0, v_x_3337_);
lean_closure_set(v___x_3868_, 1, v_presentation_3865_);
lean_closure_set(v___x_3868_, 2, v_reserve_3336_);
v___x_3869_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded(v___x_3866_, v___x_3867_, v___x_3868_, v_a_3338_);
return v___x_3869_;
}
case 16:
{
lean_object* v_dateformat_3870_; uint8_t v_presentation_3871_; lean_object* v_symbols_3872_; lean_object* v___x_3873_; lean_object* v___x_3874_; lean_object* v___x_3875_; 
lean_dec(v_reserve_3336_);
v_dateformat_3870_ = lean_ctor_get(v_config_3335_, 0);
lean_inc_ref(v_dateformat_3870_);
lean_dec_ref(v_config_3335_);
v_presentation_3871_ = lean_ctor_get_uint8(v_x_3337_, 0);
lean_dec_ref_known(v_x_3337_, 0);
v_symbols_3872_ = lean_ctor_get(v_dateformat_3870_, 1);
lean_inc_ref(v_symbols_3872_);
lean_dec_ref(v_dateformat_3870_);
v___x_3873_ = lean_unsigned_to_nat(2u);
v___x_3874_ = l___private_Std_Time_Format_Basic_0__Std_Time_markerNames(v_symbols_3872_, v_presentation_3871_);
v___x_3875_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseName(v___x_3873_, v___x_3874_, v_a_3338_);
if (lean_obj_tag(v___x_3875_) == 0)
{
lean_object* v_pos_3876_; lean_object* v_res_3877_; lean_object* v___x_3879_; uint8_t v_isShared_3880_; uint8_t v_isSharedCheck_3886_; 
v_pos_3876_ = lean_ctor_get(v___x_3875_, 0);
v_res_3877_ = lean_ctor_get(v___x_3875_, 1);
v_isSharedCheck_3886_ = !lean_is_exclusive(v___x_3875_);
if (v_isSharedCheck_3886_ == 0)
{
v___x_3879_ = v___x_3875_;
v_isShared_3880_ = v_isSharedCheck_3886_;
goto v_resetjp_3878_;
}
else
{
lean_inc(v_res_3877_);
lean_inc(v_pos_3876_);
lean_dec(v___x_3875_);
v___x_3879_ = lean_box(0);
v_isShared_3880_ = v_isSharedCheck_3886_;
goto v_resetjp_3878_;
}
v_resetjp_3878_:
{
uint8_t v___x_3881_; lean_object* v___x_3882_; lean_object* v___x_3884_; 
v___x_3881_ = l___private_Std_Time_Format_Basic_0__Std_Time_markerOfIndex(v_res_3877_);
lean_dec(v_res_3877_);
v___x_3882_ = lean_box(v___x_3881_);
if (v_isShared_3880_ == 0)
{
lean_ctor_set(v___x_3879_, 1, v___x_3882_);
v___x_3884_ = v___x_3879_;
goto v_reusejp_3883_;
}
else
{
lean_object* v_reuseFailAlloc_3885_; 
v_reuseFailAlloc_3885_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3885_, 0, v_pos_3876_);
lean_ctor_set(v_reuseFailAlloc_3885_, 1, v___x_3882_);
v___x_3884_ = v_reuseFailAlloc_3885_;
goto v_reusejp_3883_;
}
v_reusejp_3883_:
{
return v___x_3884_;
}
}
}
else
{
lean_object* v_pos_3887_; lean_object* v_err_3888_; lean_object* v___x_3890_; uint8_t v_isShared_3891_; uint8_t v_isSharedCheck_3895_; 
v_pos_3887_ = lean_ctor_get(v___x_3875_, 0);
v_err_3888_ = lean_ctor_get(v___x_3875_, 1);
v_isSharedCheck_3895_ = !lean_is_exclusive(v___x_3875_);
if (v_isSharedCheck_3895_ == 0)
{
v___x_3890_ = v___x_3875_;
v_isShared_3891_ = v_isSharedCheck_3895_;
goto v_resetjp_3889_;
}
else
{
lean_inc(v_err_3888_);
lean_inc(v_pos_3887_);
lean_dec(v___x_3875_);
v___x_3890_ = lean_box(0);
v_isShared_3891_ = v_isSharedCheck_3895_;
goto v_resetjp_3889_;
}
v_resetjp_3889_:
{
lean_object* v___x_3893_; 
if (v_isShared_3891_ == 0)
{
v___x_3893_ = v___x_3890_;
goto v_reusejp_3892_;
}
else
{
lean_object* v_reuseFailAlloc_3894_; 
v_reuseFailAlloc_3894_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3894_, 0, v_pos_3887_);
lean_ctor_set(v_reuseFailAlloc_3894_, 1, v_err_3888_);
v___x_3893_ = v_reuseFailAlloc_3894_;
goto v_reusejp_3892_;
}
v_reusejp_3892_:
{
return v___x_3893_;
}
}
}
}
case 17:
{
lean_object* v_dateformat_3896_; uint8_t v_presentation_3897_; lean_object* v_symbols_3898_; lean_object* v___x_3899_; lean_object* v___x_3900_; lean_object* v___x_3901_; 
lean_dec(v_reserve_3336_);
v_dateformat_3896_ = lean_ctor_get(v_config_3335_, 0);
lean_inc_ref(v_dateformat_3896_);
lean_dec_ref(v_config_3335_);
v_presentation_3897_ = lean_ctor_get_uint8(v_x_3337_, 0);
lean_dec_ref_known(v_x_3337_, 0);
v_symbols_3898_ = lean_ctor_get(v_dateformat_3896_, 1);
lean_inc_ref(v_symbols_3898_);
lean_dec_ref(v_dateformat_3896_);
v___x_3899_ = lean_unsigned_to_nat(4u);
v___x_3900_ = l___private_Std_Time_Format_Basic_0__Std_Time_dayPeriodNames(v_symbols_3898_, v_presentation_3897_);
v___x_3901_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseName(v___x_3899_, v___x_3900_, v_a_3338_);
if (lean_obj_tag(v___x_3901_) == 0)
{
lean_object* v_pos_3902_; lean_object* v_res_3903_; lean_object* v___x_3905_; uint8_t v_isShared_3906_; uint8_t v_isSharedCheck_3912_; 
v_pos_3902_ = lean_ctor_get(v___x_3901_, 0);
v_res_3903_ = lean_ctor_get(v___x_3901_, 1);
v_isSharedCheck_3912_ = !lean_is_exclusive(v___x_3901_);
if (v_isSharedCheck_3912_ == 0)
{
v___x_3905_ = v___x_3901_;
v_isShared_3906_ = v_isSharedCheck_3912_;
goto v_resetjp_3904_;
}
else
{
lean_inc(v_res_3903_);
lean_inc(v_pos_3902_);
lean_dec(v___x_3901_);
v___x_3905_ = lean_box(0);
v_isShared_3906_ = v_isSharedCheck_3912_;
goto v_resetjp_3904_;
}
v_resetjp_3904_:
{
uint8_t v___x_3907_; lean_object* v___x_3908_; lean_object* v___x_3910_; 
v___x_3907_ = l___private_Std_Time_Format_Basic_0__Std_Time_dayPeriodOfIndex(v_res_3903_);
lean_dec(v_res_3903_);
v___x_3908_ = lean_box(v___x_3907_);
if (v_isShared_3906_ == 0)
{
lean_ctor_set(v___x_3905_, 1, v___x_3908_);
v___x_3910_ = v___x_3905_;
goto v_reusejp_3909_;
}
else
{
lean_object* v_reuseFailAlloc_3911_; 
v_reuseFailAlloc_3911_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3911_, 0, v_pos_3902_);
lean_ctor_set(v_reuseFailAlloc_3911_, 1, v___x_3908_);
v___x_3910_ = v_reuseFailAlloc_3911_;
goto v_reusejp_3909_;
}
v_reusejp_3909_:
{
return v___x_3910_;
}
}
}
else
{
lean_object* v_pos_3913_; lean_object* v_err_3914_; lean_object* v___x_3916_; uint8_t v_isShared_3917_; uint8_t v_isSharedCheck_3921_; 
v_pos_3913_ = lean_ctor_get(v___x_3901_, 0);
v_err_3914_ = lean_ctor_get(v___x_3901_, 1);
v_isSharedCheck_3921_ = !lean_is_exclusive(v___x_3901_);
if (v_isSharedCheck_3921_ == 0)
{
v___x_3916_ = v___x_3901_;
v_isShared_3917_ = v_isSharedCheck_3921_;
goto v_resetjp_3915_;
}
else
{
lean_inc(v_err_3914_);
lean_inc(v_pos_3913_);
lean_dec(v___x_3901_);
v___x_3916_ = lean_box(0);
v_isShared_3917_ = v_isSharedCheck_3921_;
goto v_resetjp_3915_;
}
v_resetjp_3915_:
{
lean_object* v___x_3919_; 
if (v_isShared_3917_ == 0)
{
v___x_3919_ = v___x_3916_;
goto v_reusejp_3918_;
}
else
{
lean_object* v_reuseFailAlloc_3920_; 
v_reuseFailAlloc_3920_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3920_, 0, v_pos_3913_);
lean_ctor_set(v_reuseFailAlloc_3920_, 1, v_err_3914_);
v___x_3919_ = v_reuseFailAlloc_3920_;
goto v_reusejp_3918_;
}
v_reusejp_3918_:
{
return v___x_3919_;
}
}
}
}
case 18:
{
lean_object* v_dateformat_3922_; uint8_t v_presentation_3923_; lean_object* v_symbols_3924_; lean_object* v___x_3925_; lean_object* v___x_3926_; lean_object* v___x_3927_; 
lean_dec(v_reserve_3336_);
v_dateformat_3922_ = lean_ctor_get(v_config_3335_, 0);
lean_inc_ref(v_dateformat_3922_);
lean_dec_ref(v_config_3335_);
v_presentation_3923_ = lean_ctor_get_uint8(v_x_3337_, 0);
lean_dec_ref_known(v_x_3337_, 0);
v_symbols_3924_ = lean_ctor_get(v_dateformat_3922_, 1);
lean_inc_ref(v_symbols_3924_);
lean_dec_ref(v_dateformat_3922_);
v___x_3925_ = lean_unsigned_to_nat(6u);
v___x_3926_ = l___private_Std_Time_Format_Basic_0__Std_Time_extendedDayPeriodNames(v_symbols_3924_, v_presentation_3923_);
lean_dec_ref(v_symbols_3924_);
v___x_3927_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseName(v___x_3925_, v___x_3926_, v_a_3338_);
if (lean_obj_tag(v___x_3927_) == 0)
{
lean_object* v_pos_3928_; lean_object* v_res_3929_; lean_object* v___x_3931_; uint8_t v_isShared_3932_; uint8_t v_isSharedCheck_3938_; 
v_pos_3928_ = lean_ctor_get(v___x_3927_, 0);
v_res_3929_ = lean_ctor_get(v___x_3927_, 1);
v_isSharedCheck_3938_ = !lean_is_exclusive(v___x_3927_);
if (v_isSharedCheck_3938_ == 0)
{
v___x_3931_ = v___x_3927_;
v_isShared_3932_ = v_isSharedCheck_3938_;
goto v_resetjp_3930_;
}
else
{
lean_inc(v_res_3929_);
lean_inc(v_pos_3928_);
lean_dec(v___x_3927_);
v___x_3931_ = lean_box(0);
v_isShared_3932_ = v_isSharedCheck_3938_;
goto v_resetjp_3930_;
}
v_resetjp_3930_:
{
uint8_t v___x_3933_; lean_object* v___x_3934_; lean_object* v___x_3936_; 
v___x_3933_ = l___private_Std_Time_Format_Basic_0__Std_Time_extendedDayPeriodOfIndex(v_res_3929_);
lean_dec(v_res_3929_);
v___x_3934_ = lean_box(v___x_3933_);
if (v_isShared_3932_ == 0)
{
lean_ctor_set(v___x_3931_, 1, v___x_3934_);
v___x_3936_ = v___x_3931_;
goto v_reusejp_3935_;
}
else
{
lean_object* v_reuseFailAlloc_3937_; 
v_reuseFailAlloc_3937_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3937_, 0, v_pos_3928_);
lean_ctor_set(v_reuseFailAlloc_3937_, 1, v___x_3934_);
v___x_3936_ = v_reuseFailAlloc_3937_;
goto v_reusejp_3935_;
}
v_reusejp_3935_:
{
return v___x_3936_;
}
}
}
else
{
lean_object* v_pos_3939_; lean_object* v_err_3940_; lean_object* v___x_3942_; uint8_t v_isShared_3943_; uint8_t v_isSharedCheck_3947_; 
v_pos_3939_ = lean_ctor_get(v___x_3927_, 0);
v_err_3940_ = lean_ctor_get(v___x_3927_, 1);
v_isSharedCheck_3947_ = !lean_is_exclusive(v___x_3927_);
if (v_isSharedCheck_3947_ == 0)
{
v___x_3942_ = v___x_3927_;
v_isShared_3943_ = v_isSharedCheck_3947_;
goto v_resetjp_3941_;
}
else
{
lean_inc(v_err_3940_);
lean_inc(v_pos_3939_);
lean_dec(v___x_3927_);
v___x_3942_ = lean_box(0);
v_isShared_3943_ = v_isSharedCheck_3947_;
goto v_resetjp_3941_;
}
v_resetjp_3941_:
{
lean_object* v___x_3945_; 
if (v_isShared_3943_ == 0)
{
v___x_3945_ = v___x_3942_;
goto v_reusejp_3944_;
}
else
{
lean_object* v_reuseFailAlloc_3946_; 
v_reuseFailAlloc_3946_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3946_, 0, v_pos_3939_);
lean_ctor_set(v_reuseFailAlloc_3946_, 1, v_err_3940_);
v___x_3945_ = v_reuseFailAlloc_3946_;
goto v_reusejp_3944_;
}
v_reusejp_3944_:
{
return v___x_3945_;
}
}
}
}
case 19:
{
lean_object* v_presentation_3948_; lean_object* v___x_3949_; lean_object* v___x_3950_; lean_object* v___x_3951_; lean_object* v___x_3952_; 
lean_dec_ref(v_config_3335_);
v_presentation_3948_ = lean_ctor_get(v_x_3337_, 0);
lean_inc(v_presentation_3948_);
v___x_3949_ = lean_unsigned_to_nat(1u);
v___x_3950_ = lean_unsigned_to_nat(12u);
v___x_3951_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseField___boxed), 4, 3);
lean_closure_set(v___x_3951_, 0, v_x_3337_);
lean_closure_set(v___x_3951_, 1, v_presentation_3948_);
lean_closure_set(v___x_3951_, 2, v_reserve_3336_);
v___x_3952_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded(v___x_3949_, v___x_3950_, v___x_3951_, v_a_3338_);
return v___x_3952_;
}
case 20:
{
lean_object* v_presentation_3953_; lean_object* v___x_3954_; lean_object* v___x_3955_; lean_object* v___x_3956_; lean_object* v___x_3957_; 
lean_dec_ref(v_config_3335_);
v_presentation_3953_ = lean_ctor_get(v_x_3337_, 0);
lean_inc(v_presentation_3953_);
v___x_3954_ = lean_unsigned_to_nat(0u);
v___x_3955_ = lean_unsigned_to_nat(11u);
v___x_3956_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseField___boxed), 4, 3);
lean_closure_set(v___x_3956_, 0, v_x_3337_);
lean_closure_set(v___x_3956_, 1, v_presentation_3953_);
lean_closure_set(v___x_3956_, 2, v_reserve_3336_);
v___x_3957_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded(v___x_3954_, v___x_3955_, v___x_3956_, v_a_3338_);
return v___x_3957_;
}
case 21:
{
lean_object* v_presentation_3958_; lean_object* v___x_3959_; lean_object* v___x_3960_; lean_object* v___x_3961_; lean_object* v___x_3962_; 
lean_dec_ref(v_config_3335_);
v_presentation_3958_ = lean_ctor_get(v_x_3337_, 0);
lean_inc(v_presentation_3958_);
v___x_3959_ = lean_unsigned_to_nat(1u);
v___x_3960_ = lean_unsigned_to_nat(24u);
v___x_3961_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseField___boxed), 4, 3);
lean_closure_set(v___x_3961_, 0, v_x_3337_);
lean_closure_set(v___x_3961_, 1, v_presentation_3958_);
lean_closure_set(v___x_3961_, 2, v_reserve_3336_);
v___x_3962_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded(v___x_3959_, v___x_3960_, v___x_3961_, v_a_3338_);
return v___x_3962_;
}
case 22:
{
lean_object* v_presentation_3963_; lean_object* v___x_3964_; lean_object* v___x_3965_; lean_object* v___x_3966_; lean_object* v___x_3967_; 
lean_dec_ref(v_config_3335_);
v_presentation_3963_ = lean_ctor_get(v_x_3337_, 0);
lean_inc(v_presentation_3963_);
v___x_3964_ = lean_unsigned_to_nat(0u);
v___x_3965_ = lean_unsigned_to_nat(23u);
v___x_3966_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseField___boxed), 4, 3);
lean_closure_set(v___x_3966_, 0, v_x_3337_);
lean_closure_set(v___x_3966_, 1, v_presentation_3963_);
lean_closure_set(v___x_3966_, 2, v_reserve_3336_);
v___x_3967_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded(v___x_3964_, v___x_3965_, v___x_3966_, v_a_3338_);
return v___x_3967_;
}
case 23:
{
lean_object* v_presentation_3968_; lean_object* v___x_3969_; lean_object* v___x_3970_; lean_object* v___x_3971_; lean_object* v___x_3972_; 
lean_dec_ref(v_config_3335_);
v_presentation_3968_ = lean_ctor_get(v_x_3337_, 0);
lean_inc(v_presentation_3968_);
v___x_3969_ = lean_unsigned_to_nat(0u);
v___x_3970_ = lean_unsigned_to_nat(59u);
v___x_3971_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseField___boxed), 4, 3);
lean_closure_set(v___x_3971_, 0, v_x_3337_);
lean_closure_set(v___x_3971_, 1, v_presentation_3968_);
lean_closure_set(v___x_3971_, 2, v_reserve_3336_);
v___x_3972_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded(v___x_3969_, v___x_3970_, v___x_3971_, v_a_3338_);
return v___x_3972_;
}
case 24:
{
uint8_t v_allowLeapSeconds_3973_; 
v_allowLeapSeconds_3973_ = lean_ctor_get_uint8(v_config_3335_, sizeof(void*)*1);
lean_dec_ref(v_config_3335_);
if (v_allowLeapSeconds_3973_ == 0)
{
lean_object* v_presentation_3974_; lean_object* v___x_3975_; lean_object* v___x_3976_; lean_object* v___x_3977_; lean_object* v___x_3978_; 
v_presentation_3974_ = lean_ctor_get(v_x_3337_, 0);
lean_inc(v_presentation_3974_);
v___x_3975_ = lean_unsigned_to_nat(0u);
v___x_3976_ = lean_unsigned_to_nat(59u);
v___x_3977_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseField___boxed), 4, 3);
lean_closure_set(v___x_3977_, 0, v_x_3337_);
lean_closure_set(v___x_3977_, 1, v_presentation_3974_);
lean_closure_set(v___x_3977_, 2, v_reserve_3336_);
v___x_3978_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded(v___x_3975_, v___x_3976_, v___x_3977_, v_a_3338_);
if (lean_obj_tag(v___x_3978_) == 0)
{
lean_object* v_pos_3979_; lean_object* v_res_3980_; lean_object* v___x_3982_; uint8_t v_isShared_3983_; uint8_t v_isSharedCheck_3987_; 
v_pos_3979_ = lean_ctor_get(v___x_3978_, 0);
v_res_3980_ = lean_ctor_get(v___x_3978_, 1);
v_isSharedCheck_3987_ = !lean_is_exclusive(v___x_3978_);
if (v_isSharedCheck_3987_ == 0)
{
v___x_3982_ = v___x_3978_;
v_isShared_3983_ = v_isSharedCheck_3987_;
goto v_resetjp_3981_;
}
else
{
lean_inc(v_res_3980_);
lean_inc(v_pos_3979_);
lean_dec(v___x_3978_);
v___x_3982_ = lean_box(0);
v_isShared_3983_ = v_isSharedCheck_3987_;
goto v_resetjp_3981_;
}
v_resetjp_3981_:
{
lean_object* v___x_3985_; 
if (v_isShared_3983_ == 0)
{
v___x_3985_ = v___x_3982_;
goto v_reusejp_3984_;
}
else
{
lean_object* v_reuseFailAlloc_3986_; 
v_reuseFailAlloc_3986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3986_, 0, v_pos_3979_);
lean_ctor_set(v_reuseFailAlloc_3986_, 1, v_res_3980_);
v___x_3985_ = v_reuseFailAlloc_3986_;
goto v_reusejp_3984_;
}
v_reusejp_3984_:
{
return v___x_3985_;
}
}
}
else
{
return v___x_3978_;
}
}
else
{
lean_object* v_presentation_3988_; lean_object* v___x_3989_; lean_object* v___x_3990_; lean_object* v___x_3991_; lean_object* v___x_3992_; 
v_presentation_3988_ = lean_ctor_get(v_x_3337_, 0);
lean_inc(v_presentation_3988_);
v___x_3989_ = lean_unsigned_to_nat(0u);
v___x_3990_ = lean_unsigned_to_nat(60u);
v___x_3991_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseField___boxed), 4, 3);
lean_closure_set(v___x_3991_, 0, v_x_3337_);
lean_closure_set(v___x_3991_, 1, v_presentation_3988_);
lean_closure_set(v___x_3991_, 2, v_reserve_3336_);
v___x_3992_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded(v___x_3989_, v___x_3990_, v___x_3991_, v_a_3338_);
return v___x_3992_;
}
}
case 25:
{
lean_object* v_presentation_3993_; 
lean_dec(v_reserve_3336_);
lean_dec_ref(v_config_3335_);
v_presentation_3993_ = lean_ctor_get(v_x_3337_, 0);
lean_inc(v_presentation_3993_);
lean_dec_ref_known(v_x_3337_, 1);
if (lean_obj_tag(v_presentation_3993_) == 0)
{
lean_object* v___x_3994_; lean_object* v___x_3995_; lean_object* v___x_3996_; lean_object* v___x_3997_; 
v___x_3994_ = lean_unsigned_to_nat(0u);
v___x_3995_ = lean_unsigned_to_nat(999999999u);
v___x_3996_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseWith___closed__5));
v___x_3997_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded(v___x_3994_, v___x_3995_, v___x_3996_, v_a_3338_);
return v___x_3997_;
}
else
{
lean_object* v_digits_3998_; lean_object* v___x_3999_; lean_object* v___x_4000_; lean_object* v___x_4001_; lean_object* v___x_4002_; lean_object* v___x_4003_; 
v_digits_3998_ = lean_ctor_get(v_presentation_3993_, 0);
lean_inc(v_digits_3998_);
lean_dec_ref_known(v_presentation_3993_, 1);
v___x_3999_ = lean_unsigned_to_nat(0u);
v___x_4000_ = lean_unsigned_to_nat(999999999u);
v___x_4001_ = lean_unsigned_to_nat(9u);
v___x_4002_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFractionNum___boxed), 3, 2);
lean_closure_set(v___x_4002_, 0, v_digits_3998_);
lean_closure_set(v___x_4002_, 1, v___x_4001_);
v___x_4003_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded(v___x_3999_, v___x_4000_, v___x_4002_, v_a_3338_);
return v___x_4003_;
}
}
case 26:
{
lean_object* v_presentation_4004_; lean_object* v___x_4005_; 
lean_dec_ref(v_config_3335_);
v_presentation_4004_ = lean_ctor_get(v_x_3337_, 0);
lean_inc(v_presentation_4004_);
v___x_4005_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseField(v_x_3337_, v_presentation_4004_, v_reserve_3336_, v_a_3338_);
lean_dec(v_reserve_3336_);
if (lean_obj_tag(v___x_4005_) == 0)
{
lean_object* v_pos_4006_; lean_object* v_res_4007_; lean_object* v___x_4009_; uint8_t v_isShared_4010_; uint8_t v_isSharedCheck_4015_; 
v_pos_4006_ = lean_ctor_get(v___x_4005_, 0);
v_res_4007_ = lean_ctor_get(v___x_4005_, 1);
v_isSharedCheck_4015_ = !lean_is_exclusive(v___x_4005_);
if (v_isSharedCheck_4015_ == 0)
{
v___x_4009_ = v___x_4005_;
v_isShared_4010_ = v_isSharedCheck_4015_;
goto v_resetjp_4008_;
}
else
{
lean_inc(v_res_4007_);
lean_inc(v_pos_4006_);
lean_dec(v___x_4005_);
v___x_4009_ = lean_box(0);
v_isShared_4010_ = v_isSharedCheck_4015_;
goto v_resetjp_4008_;
}
v_resetjp_4008_:
{
lean_object* v___x_4011_; lean_object* v___x_4013_; 
v___x_4011_ = lean_nat_to_int(v_res_4007_);
if (v_isShared_4010_ == 0)
{
lean_ctor_set(v___x_4009_, 1, v___x_4011_);
v___x_4013_ = v___x_4009_;
goto v_reusejp_4012_;
}
else
{
lean_object* v_reuseFailAlloc_4014_; 
v_reuseFailAlloc_4014_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4014_, 0, v_pos_4006_);
lean_ctor_set(v_reuseFailAlloc_4014_, 1, v___x_4011_);
v___x_4013_ = v_reuseFailAlloc_4014_;
goto v_reusejp_4012_;
}
v_reusejp_4012_:
{
return v___x_4013_;
}
}
}
else
{
lean_object* v_pos_4016_; lean_object* v_err_4017_; lean_object* v___x_4019_; uint8_t v_isShared_4020_; uint8_t v_isSharedCheck_4024_; 
v_pos_4016_ = lean_ctor_get(v___x_4005_, 0);
v_err_4017_ = lean_ctor_get(v___x_4005_, 1);
v_isSharedCheck_4024_ = !lean_is_exclusive(v___x_4005_);
if (v_isSharedCheck_4024_ == 0)
{
v___x_4019_ = v___x_4005_;
v_isShared_4020_ = v_isSharedCheck_4024_;
goto v_resetjp_4018_;
}
else
{
lean_inc(v_err_4017_);
lean_inc(v_pos_4016_);
lean_dec(v___x_4005_);
v___x_4019_ = lean_box(0);
v_isShared_4020_ = v_isSharedCheck_4024_;
goto v_resetjp_4018_;
}
v_resetjp_4018_:
{
lean_object* v___x_4022_; 
if (v_isShared_4020_ == 0)
{
v___x_4022_ = v___x_4019_;
goto v_reusejp_4021_;
}
else
{
lean_object* v_reuseFailAlloc_4023_; 
v_reuseFailAlloc_4023_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4023_, 0, v_pos_4016_);
lean_ctor_set(v_reuseFailAlloc_4023_, 1, v_err_4017_);
v___x_4022_ = v_reuseFailAlloc_4023_;
goto v_reusejp_4021_;
}
v_reusejp_4021_:
{
return v___x_4022_;
}
}
}
}
case 27:
{
lean_object* v_presentation_4025_; lean_object* v___x_4026_; lean_object* v___x_4027_; lean_object* v___x_4028_; lean_object* v___x_4029_; 
lean_dec_ref(v_config_3335_);
v_presentation_4025_ = lean_ctor_get(v_x_3337_, 0);
lean_inc(v_presentation_4025_);
v___x_4026_ = lean_unsigned_to_nat(0u);
v___x_4027_ = lean_unsigned_to_nat(999999999u);
v___x_4028_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseField___boxed), 4, 3);
lean_closure_set(v___x_4028_, 0, v_x_3337_);
lean_closure_set(v___x_4028_, 1, v_presentation_4025_);
lean_closure_set(v___x_4028_, 2, v_reserve_3336_);
v___x_4029_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseNatToBounded(v___x_4026_, v___x_4027_, v___x_4028_, v_a_3338_);
return v___x_4029_;
}
case 28:
{
lean_object* v_presentation_4030_; lean_object* v___x_4031_; 
lean_dec_ref(v_config_3335_);
v_presentation_4030_ = lean_ctor_get(v_x_3337_, 0);
lean_inc(v_presentation_4030_);
v___x_4031_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseField(v_x_3337_, v_presentation_4030_, v_reserve_3336_, v_a_3338_);
lean_dec(v_reserve_3336_);
if (lean_obj_tag(v___x_4031_) == 0)
{
lean_object* v_pos_4032_; lean_object* v_res_4033_; lean_object* v___x_4035_; uint8_t v_isShared_4036_; uint8_t v_isSharedCheck_4041_; 
v_pos_4032_ = lean_ctor_get(v___x_4031_, 0);
v_res_4033_ = lean_ctor_get(v___x_4031_, 1);
v_isSharedCheck_4041_ = !lean_is_exclusive(v___x_4031_);
if (v_isSharedCheck_4041_ == 0)
{
v___x_4035_ = v___x_4031_;
v_isShared_4036_ = v_isSharedCheck_4041_;
goto v_resetjp_4034_;
}
else
{
lean_inc(v_res_4033_);
lean_inc(v_pos_4032_);
lean_dec(v___x_4031_);
v___x_4035_ = lean_box(0);
v_isShared_4036_ = v_isSharedCheck_4041_;
goto v_resetjp_4034_;
}
v_resetjp_4034_:
{
lean_object* v___x_4037_; lean_object* v___x_4039_; 
v___x_4037_ = lean_nat_to_int(v_res_4033_);
if (v_isShared_4036_ == 0)
{
lean_ctor_set(v___x_4035_, 1, v___x_4037_);
v___x_4039_ = v___x_4035_;
goto v_reusejp_4038_;
}
else
{
lean_object* v_reuseFailAlloc_4040_; 
v_reuseFailAlloc_4040_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4040_, 0, v_pos_4032_);
lean_ctor_set(v_reuseFailAlloc_4040_, 1, v___x_4037_);
v___x_4039_ = v_reuseFailAlloc_4040_;
goto v_reusejp_4038_;
}
v_reusejp_4038_:
{
return v___x_4039_;
}
}
}
else
{
lean_object* v_pos_4042_; lean_object* v_err_4043_; lean_object* v___x_4045_; uint8_t v_isShared_4046_; uint8_t v_isSharedCheck_4050_; 
v_pos_4042_ = lean_ctor_get(v___x_4031_, 0);
v_err_4043_ = lean_ctor_get(v___x_4031_, 1);
v_isSharedCheck_4050_ = !lean_is_exclusive(v___x_4031_);
if (v_isSharedCheck_4050_ == 0)
{
v___x_4045_ = v___x_4031_;
v_isShared_4046_ = v_isSharedCheck_4050_;
goto v_resetjp_4044_;
}
else
{
lean_inc(v_err_4043_);
lean_inc(v_pos_4042_);
lean_dec(v___x_4031_);
v___x_4045_ = lean_box(0);
v_isShared_4046_ = v_isSharedCheck_4050_;
goto v_resetjp_4044_;
}
v_resetjp_4044_:
{
lean_object* v___x_4048_; 
if (v_isShared_4046_ == 0)
{
v___x_4048_ = v___x_4045_;
goto v_reusejp_4047_;
}
else
{
lean_object* v_reuseFailAlloc_4049_; 
v_reuseFailAlloc_4049_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4049_, 0, v_pos_4042_);
lean_ctor_set(v_reuseFailAlloc_4049_, 1, v_err_4043_);
v___x_4048_ = v_reuseFailAlloc_4049_;
goto v_reusejp_4047_;
}
v_reusejp_4047_:
{
return v___x_4048_;
}
}
}
}
case 29:
{
uint8_t v_presentation_4051_; 
lean_dec(v_reserve_3336_);
lean_dec_ref(v_config_3335_);
v_presentation_4051_ = lean_ctor_get_uint8(v_x_3337_, 0);
lean_dec_ref_known(v_x_3337_, 0);
if (v_presentation_4051_ == 0)
{
lean_object* v___x_4052_; lean_object* v___x_4053_; 
v___x_4052_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__2));
v___x_4053_ = l_Std_Internal_Parsec_String_pstring(v___x_4052_, v_a_3338_);
if (lean_obj_tag(v___x_4053_) == 0)
{
lean_object* v_pos_4054_; lean_object* v___x_4056_; uint8_t v_isShared_4057_; uint8_t v_isSharedCheck_4061_; 
v_pos_4054_ = lean_ctor_get(v___x_4053_, 0);
v_isSharedCheck_4061_ = !lean_is_exclusive(v___x_4053_);
if (v_isSharedCheck_4061_ == 0)
{
lean_object* v_unused_4062_; 
v_unused_4062_ = lean_ctor_get(v___x_4053_, 1);
lean_dec(v_unused_4062_);
v___x_4056_ = v___x_4053_;
v_isShared_4057_ = v_isSharedCheck_4061_;
goto v_resetjp_4055_;
}
else
{
lean_inc(v_pos_4054_);
lean_dec(v___x_4053_);
v___x_4056_ = lean_box(0);
v_isShared_4057_ = v_isSharedCheck_4061_;
goto v_resetjp_4055_;
}
v_resetjp_4055_:
{
lean_object* v___x_4059_; 
if (v_isShared_4057_ == 0)
{
lean_ctor_set(v___x_4056_, 1, v___x_4052_);
v___x_4059_ = v___x_4056_;
goto v_reusejp_4058_;
}
else
{
lean_object* v_reuseFailAlloc_4060_; 
v_reuseFailAlloc_4060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4060_, 0, v_pos_4054_);
lean_ctor_set(v_reuseFailAlloc_4060_, 1, v___x_4052_);
v___x_4059_ = v_reuseFailAlloc_4060_;
goto v_reusejp_4058_;
}
v_reusejp_4058_:
{
return v___x_4059_;
}
}
}
else
{
return v___x_4053_;
}
}
else
{
lean_object* v___x_4063_; 
v___x_4063_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseZoneId(v_a_3338_);
return v___x_4063_;
}
}
case 32:
{
uint8_t v_presentation_4064_; 
lean_dec(v_reserve_3336_);
lean_dec_ref(v_config_3335_);
v_presentation_4064_ = lean_ctor_get_uint8(v_x_3337_, 0);
lean_dec_ref_known(v_x_3337_, 0);
if (v_presentation_4064_ == 0)
{
uint8_t v___x_4065_; lean_object* v___x_4066_; 
v___x_4065_ = 2;
v___x_4066_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseGmtOffset(v___x_4065_, v_a_3338_);
return v___x_4066_;
}
else
{
v___y_3340_ = v_a_3338_;
goto v___jp_3339_;
}
}
case 33:
{
uint8_t v_presentation_4067_; lean_object* v___x_4068_; 
lean_dec(v_reserve_3336_);
lean_dec_ref(v_config_3335_);
v_presentation_4067_ = lean_ctor_get_uint8(v_x_3337_, 0);
lean_dec_ref_known(v_x_3337_, 0);
lean_inc_ref(v_a_3338_);
v___x_4068_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseOffsetX(v_presentation_4067_, v_a_3338_);
if (lean_obj_tag(v___x_4068_) == 0)
{
lean_dec_ref(v_a_3338_);
return v___x_4068_;
}
else
{
lean_object* v_pos_4069_; lean_object* v_snd_4070_; lean_object* v_snd_4071_; uint8_t v_decide_4072_; 
v_pos_4069_ = lean_ctor_get(v___x_4068_, 0);
v_snd_4070_ = lean_ctor_get(v_a_3338_, 1);
lean_inc(v_snd_4070_);
lean_dec_ref(v_a_3338_);
v_snd_4071_ = lean_ctor_get(v_pos_4069_, 1);
v_decide_4072_ = lean_nat_dec_eq(v_snd_4070_, v_snd_4071_);
lean_dec(v_snd_4070_);
if (v_decide_4072_ == 0)
{
return v___x_4068_;
}
else
{
lean_object* v___x_4073_; lean_object* v___x_4074_; 
lean_inc(v_pos_4069_);
lean_dec_ref_known(v___x_4068_, 2);
v___x_4073_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__5));
v___x_4074_ = l_Std_Internal_Parsec_String_pstring(v___x_4073_, v_pos_4069_);
if (lean_obj_tag(v___x_4074_) == 0)
{
lean_object* v_pos_4075_; lean_object* v___x_4077_; uint8_t v_isShared_4078_; uint8_t v_isSharedCheck_4083_; 
v_pos_4075_ = lean_ctor_get(v___x_4074_, 0);
v_isSharedCheck_4083_ = !lean_is_exclusive(v___x_4074_);
if (v_isSharedCheck_4083_ == 0)
{
lean_object* v_unused_4084_; 
v_unused_4084_ = lean_ctor_get(v___x_4074_, 1);
lean_dec(v_unused_4084_);
v___x_4077_ = v___x_4074_;
v_isShared_4078_ = v_isSharedCheck_4083_;
goto v_resetjp_4076_;
}
else
{
lean_inc(v_pos_4075_);
lean_dec(v___x_4074_);
v___x_4077_ = lean_box(0);
v_isShared_4078_ = v_isSharedCheck_4083_;
goto v_resetjp_4076_;
}
v_resetjp_4076_:
{
lean_object* v___x_4079_; lean_object* v___x_4081_; 
v___x_4079_ = l_Std_Time_TimeZone_Offset_zero;
if (v_isShared_4078_ == 0)
{
lean_ctor_set(v___x_4077_, 1, v___x_4079_);
v___x_4081_ = v___x_4077_;
goto v_reusejp_4080_;
}
else
{
lean_object* v_reuseFailAlloc_4082_; 
v_reuseFailAlloc_4082_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4082_, 0, v_pos_4075_);
lean_ctor_set(v_reuseFailAlloc_4082_, 1, v___x_4079_);
v___x_4081_ = v_reuseFailAlloc_4082_;
goto v_reusejp_4080_;
}
v_reusejp_4080_:
{
return v___x_4081_;
}
}
}
else
{
lean_object* v_pos_4085_; lean_object* v_err_4086_; lean_object* v___x_4088_; uint8_t v_isShared_4089_; uint8_t v_isSharedCheck_4093_; 
v_pos_4085_ = lean_ctor_get(v___x_4074_, 0);
v_err_4086_ = lean_ctor_get(v___x_4074_, 1);
v_isSharedCheck_4093_ = !lean_is_exclusive(v___x_4074_);
if (v_isSharedCheck_4093_ == 0)
{
v___x_4088_ = v___x_4074_;
v_isShared_4089_ = v_isSharedCheck_4093_;
goto v_resetjp_4087_;
}
else
{
lean_inc(v_err_4086_);
lean_inc(v_pos_4085_);
lean_dec(v___x_4074_);
v___x_4088_ = lean_box(0);
v_isShared_4089_ = v_isSharedCheck_4093_;
goto v_resetjp_4087_;
}
v_resetjp_4087_:
{
lean_object* v___x_4091_; 
if (v_isShared_4089_ == 0)
{
v___x_4091_ = v___x_4088_;
goto v_reusejp_4090_;
}
else
{
lean_object* v_reuseFailAlloc_4092_; 
v_reuseFailAlloc_4092_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4092_, 0, v_pos_4085_);
lean_ctor_set(v_reuseFailAlloc_4092_, 1, v_err_4086_);
v___x_4091_ = v_reuseFailAlloc_4092_;
goto v_reusejp_4090_;
}
v_reusejp_4090_:
{
return v___x_4091_;
}
}
}
}
}
}
case 34:
{
uint8_t v_presentation_4094_; lean_object* v___x_4095_; 
lean_dec(v_reserve_3336_);
lean_dec_ref(v_config_3335_);
v_presentation_4094_ = lean_ctor_get_uint8(v_x_3337_, 0);
lean_dec_ref_known(v_x_3337_, 0);
v___x_4095_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseOffsetX(v_presentation_4094_, v_a_3338_);
return v___x_4095_;
}
case 35:
{
uint8_t v_presentation_4096_; 
lean_dec(v_reserve_3336_);
lean_dec_ref(v_config_3335_);
v_presentation_4096_ = lean_ctor_get_uint8(v_x_3337_, 0);
lean_dec_ref_known(v_x_3337_, 0);
switch(v_presentation_4096_)
{
case 0:
{
uint8_t v___x_4097_; uint8_t v___x_4098_; uint8_t v___x_4099_; lean_object* v___x_4100_; 
v___x_4097_ = 0;
v___x_4098_ = 2;
v___x_4099_ = 0;
v___x_4100_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset(v___x_4097_, v___x_4098_, v___x_4099_, v_a_3338_);
return v___x_4100_;
}
case 1:
{
v___y_3340_ = v_a_3338_;
goto v___jp_3339_;
}
default: 
{
lean_object* v___x_4101_; lean_object* v___x_4102_; 
v___x_4101_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__5));
lean_inc_ref(v_a_3338_);
v___x_4102_ = l_Std_Internal_Parsec_String_pstring(v___x_4101_, v_a_3338_);
if (lean_obj_tag(v___x_4102_) == 0)
{
lean_object* v_pos_4103_; lean_object* v___x_4105_; uint8_t v_isShared_4106_; uint8_t v_isSharedCheck_4111_; 
lean_dec_ref(v_a_3338_);
v_pos_4103_ = lean_ctor_get(v___x_4102_, 0);
v_isSharedCheck_4111_ = !lean_is_exclusive(v___x_4102_);
if (v_isSharedCheck_4111_ == 0)
{
lean_object* v_unused_4112_; 
v_unused_4112_ = lean_ctor_get(v___x_4102_, 1);
lean_dec(v_unused_4112_);
v___x_4105_ = v___x_4102_;
v_isShared_4106_ = v_isSharedCheck_4111_;
goto v_resetjp_4104_;
}
else
{
lean_inc(v_pos_4103_);
lean_dec(v___x_4102_);
v___x_4105_ = lean_box(0);
v_isShared_4106_ = v_isSharedCheck_4111_;
goto v_resetjp_4104_;
}
v_resetjp_4104_:
{
lean_object* v___x_4107_; lean_object* v___x_4109_; 
v___x_4107_ = l_Std_Time_TimeZone_Offset_zero;
if (v_isShared_4106_ == 0)
{
lean_ctor_set(v___x_4105_, 1, v___x_4107_);
v___x_4109_ = v___x_4105_;
goto v_reusejp_4108_;
}
else
{
lean_object* v_reuseFailAlloc_4110_; 
v_reuseFailAlloc_4110_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4110_, 0, v_pos_4103_);
lean_ctor_set(v_reuseFailAlloc_4110_, 1, v___x_4107_);
v___x_4109_ = v_reuseFailAlloc_4110_;
goto v_reusejp_4108_;
}
v_reusejp_4108_:
{
return v___x_4109_;
}
}
}
else
{
lean_object* v_pos_4113_; lean_object* v_err_4114_; lean_object* v___x_4116_; uint8_t v_isShared_4117_; uint8_t v_isSharedCheck_4127_; 
v_pos_4113_ = lean_ctor_get(v___x_4102_, 0);
v_err_4114_ = lean_ctor_get(v___x_4102_, 1);
v_isSharedCheck_4127_ = !lean_is_exclusive(v___x_4102_);
if (v_isSharedCheck_4127_ == 0)
{
v___x_4116_ = v___x_4102_;
v_isShared_4117_ = v_isSharedCheck_4127_;
goto v_resetjp_4115_;
}
else
{
lean_inc(v_err_4114_);
lean_inc(v_pos_4113_);
lean_dec(v___x_4102_);
v___x_4116_ = lean_box(0);
v_isShared_4117_ = v_isSharedCheck_4127_;
goto v_resetjp_4115_;
}
v_resetjp_4115_:
{
lean_object* v_snd_4118_; lean_object* v_snd_4119_; uint8_t v_decide_4120_; 
v_snd_4118_ = lean_ctor_get(v_a_3338_, 1);
lean_inc(v_snd_4118_);
lean_dec_ref(v_a_3338_);
v_snd_4119_ = lean_ctor_get(v_pos_4113_, 1);
v_decide_4120_ = lean_nat_dec_eq(v_snd_4118_, v_snd_4119_);
lean_dec(v_snd_4118_);
if (v_decide_4120_ == 0)
{
lean_object* v___x_4122_; 
if (v_isShared_4117_ == 0)
{
v___x_4122_ = v___x_4116_;
goto v_reusejp_4121_;
}
else
{
lean_object* v_reuseFailAlloc_4123_; 
v_reuseFailAlloc_4123_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4123_, 0, v_pos_4113_);
lean_ctor_set(v_reuseFailAlloc_4123_, 1, v_err_4114_);
v___x_4122_ = v_reuseFailAlloc_4123_;
goto v_reusejp_4121_;
}
v_reusejp_4121_:
{
return v___x_4122_;
}
}
else
{
uint8_t v___x_4124_; uint8_t v___x_4125_; lean_object* v___x_4126_; 
lean_del_object(v___x_4116_);
lean_dec(v_err_4114_);
v___x_4124_ = 0;
v___x_4125_ = 2;
v___x_4126_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset(v___x_4124_, v___x_4125_, v_decide_4120_, v_pos_4113_);
return v___x_4126_;
}
}
}
}
}
}
default: 
{
lean_object* v___x_4128_; 
lean_dec_ref(v_x_3337_);
lean_dec(v_reserve_3336_);
lean_dec_ref(v_config_3335_);
v___x_4128_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseZoneId(v_a_3338_);
return v___x_4128_;
}
}
v___jp_3339_:
{
uint8_t v___x_3341_; lean_object* v___x_3342_; 
v___x_3341_ = 0;
v___x_3342_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseGmtOffset(v___x_3341_, v___y_3340_);
return v___x_3342_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_FormatType_match__1_splitter___redArg(lean_object* v_x_4129_, lean_object* v_h__1_4130_, lean_object* v_h__2_4131_, lean_object* v_h__3_4132_){
_start:
{
if (lean_obj_tag(v_x_4129_) == 0)
{
lean_object* v___x_4133_; lean_object* v___x_4134_; 
lean_dec(v_h__2_4131_);
lean_dec(v_h__1_4130_);
v___x_4133_ = lean_box(0);
v___x_4134_ = lean_apply_1(v_h__3_4132_, v___x_4133_);
return v___x_4134_;
}
else
{
lean_object* v_head_4135_; 
lean_dec(v_h__3_4132_);
v_head_4135_ = lean_ctor_get(v_x_4129_, 0);
lean_inc(v_head_4135_);
if (lean_obj_tag(v_head_4135_) == 0)
{
lean_object* v_tail_4136_; lean_object* v_val_4137_; lean_object* v___x_4138_; 
lean_dec(v_h__1_4130_);
v_tail_4136_ = lean_ctor_get(v_x_4129_, 1);
lean_inc(v_tail_4136_);
lean_dec_ref_known(v_x_4129_, 2);
v_val_4137_ = lean_ctor_get(v_head_4135_, 0);
lean_inc_ref(v_val_4137_);
lean_dec_ref_known(v_head_4135_, 1);
v___x_4138_ = lean_apply_2(v_h__2_4131_, v_val_4137_, v_tail_4136_);
return v___x_4138_;
}
else
{
lean_object* v_tail_4139_; lean_object* v_modifier_4140_; lean_object* v___x_4141_; 
lean_dec(v_h__2_4131_);
v_tail_4139_ = lean_ctor_get(v_x_4129_, 1);
lean_inc(v_tail_4139_);
lean_dec_ref_known(v_x_4129_, 2);
v_modifier_4140_ = lean_ctor_get(v_head_4135_, 0);
lean_inc_ref(v_modifier_4140_);
lean_dec_ref_known(v_head_4135_, 1);
v___x_4141_ = lean_apply_2(v_h__1_4130_, v_modifier_4140_, v_tail_4139_);
return v___x_4141_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_FormatType_match__1_splitter(lean_object* v_motive_4142_, lean_object* v_x_4143_, lean_object* v_h__1_4144_, lean_object* v_h__2_4145_, lean_object* v_h__3_4146_){
_start:
{
if (lean_obj_tag(v_x_4143_) == 0)
{
lean_object* v___x_4147_; lean_object* v___x_4148_; 
lean_dec(v_h__2_4145_);
lean_dec(v_h__1_4144_);
v___x_4147_ = lean_box(0);
v___x_4148_ = lean_apply_1(v_h__3_4146_, v___x_4147_);
return v___x_4148_;
}
else
{
lean_object* v_head_4149_; 
lean_dec(v_h__3_4146_);
v_head_4149_ = lean_ctor_get(v_x_4143_, 0);
lean_inc(v_head_4149_);
if (lean_obj_tag(v_head_4149_) == 0)
{
lean_object* v_tail_4150_; lean_object* v_val_4151_; lean_object* v___x_4152_; 
lean_dec(v_h__1_4144_);
v_tail_4150_ = lean_ctor_get(v_x_4143_, 1);
lean_inc(v_tail_4150_);
lean_dec_ref_known(v_x_4143_, 2);
v_val_4151_ = lean_ctor_get(v_head_4149_, 0);
lean_inc_ref(v_val_4151_);
lean_dec_ref_known(v_head_4149_, 1);
v___x_4152_ = lean_apply_2(v_h__2_4145_, v_val_4151_, v_tail_4150_);
return v___x_4152_;
}
else
{
lean_object* v_tail_4153_; lean_object* v_modifier_4154_; lean_object* v___x_4155_; 
lean_dec(v_h__2_4145_);
v_tail_4153_ = lean_ctor_get(v_x_4143_, 1);
lean_inc(v_tail_4153_);
lean_dec_ref_known(v_x_4143_, 2);
v_modifier_4154_ = lean_ctor_get(v_head_4149_, 0);
lean_inc_ref(v_modifier_4154_);
lean_dec_ref_known(v_head_4149_, 1);
v___x_4155_ = lean_apply_2(v_h__1_4144_, v_modifier_4154_, v_tail_4153_);
return v___x_4155_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_insert(lean_object* v_date_4156_, lean_object* v_modifier_4157_, lean_object* v_data_4158_){
_start:
{
switch(lean_obj_tag(v_modifier_4157_))
{
case 0:
{
lean_object* v_y_4159_; lean_object* v_u_4160_; lean_object* v_Y_4161_; lean_object* v_D_4162_; lean_object* v_M_4163_; lean_object* v_L_4164_; lean_object* v_d_4165_; lean_object* v_Q_4166_; lean_object* v_q_4167_; lean_object* v_w_4168_; lean_object* v_W_4169_; lean_object* v_E_4170_; lean_object* v_e_4171_; lean_object* v_c_4172_; lean_object* v_F_4173_; lean_object* v_a_4174_; lean_object* v_b_4175_; lean_object* v_B_4176_; lean_object* v_h_4177_; lean_object* v_K_4178_; lean_object* v_k_4179_; lean_object* v_H_4180_; lean_object* v_m_4181_; lean_object* v_s_4182_; lean_object* v_S_4183_; lean_object* v_A_4184_; lean_object* v_n_4185_; lean_object* v_N_4186_; lean_object* v_V_4187_; lean_object* v_z_4188_; lean_object* v_zabbrev_4189_; lean_object* v_v_4190_; lean_object* v_O_4191_; lean_object* v_X_4192_; lean_object* v_x_4193_; lean_object* v_Z_4194_; lean_object* v___x_4196_; uint8_t v_isShared_4197_; uint8_t v_isSharedCheck_4202_; 
lean_dec_ref_known(v_modifier_4157_, 0);
v_y_4159_ = lean_ctor_get(v_date_4156_, 1);
v_u_4160_ = lean_ctor_get(v_date_4156_, 2);
v_Y_4161_ = lean_ctor_get(v_date_4156_, 3);
v_D_4162_ = lean_ctor_get(v_date_4156_, 4);
v_M_4163_ = lean_ctor_get(v_date_4156_, 5);
v_L_4164_ = lean_ctor_get(v_date_4156_, 6);
v_d_4165_ = lean_ctor_get(v_date_4156_, 7);
v_Q_4166_ = lean_ctor_get(v_date_4156_, 8);
v_q_4167_ = lean_ctor_get(v_date_4156_, 9);
v_w_4168_ = lean_ctor_get(v_date_4156_, 10);
v_W_4169_ = lean_ctor_get(v_date_4156_, 11);
v_E_4170_ = lean_ctor_get(v_date_4156_, 12);
v_e_4171_ = lean_ctor_get(v_date_4156_, 13);
v_c_4172_ = lean_ctor_get(v_date_4156_, 14);
v_F_4173_ = lean_ctor_get(v_date_4156_, 15);
v_a_4174_ = lean_ctor_get(v_date_4156_, 16);
v_b_4175_ = lean_ctor_get(v_date_4156_, 17);
v_B_4176_ = lean_ctor_get(v_date_4156_, 18);
v_h_4177_ = lean_ctor_get(v_date_4156_, 19);
v_K_4178_ = lean_ctor_get(v_date_4156_, 20);
v_k_4179_ = lean_ctor_get(v_date_4156_, 21);
v_H_4180_ = lean_ctor_get(v_date_4156_, 22);
v_m_4181_ = lean_ctor_get(v_date_4156_, 23);
v_s_4182_ = lean_ctor_get(v_date_4156_, 24);
v_S_4183_ = lean_ctor_get(v_date_4156_, 25);
v_A_4184_ = lean_ctor_get(v_date_4156_, 26);
v_n_4185_ = lean_ctor_get(v_date_4156_, 27);
v_N_4186_ = lean_ctor_get(v_date_4156_, 28);
v_V_4187_ = lean_ctor_get(v_date_4156_, 29);
v_z_4188_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_4189_ = lean_ctor_get(v_date_4156_, 31);
v_v_4190_ = lean_ctor_get(v_date_4156_, 32);
v_O_4191_ = lean_ctor_get(v_date_4156_, 33);
v_X_4192_ = lean_ctor_get(v_date_4156_, 34);
v_x_4193_ = lean_ctor_get(v_date_4156_, 35);
v_Z_4194_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_4202_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_4202_ == 0)
{
lean_object* v_unused_4203_; 
v_unused_4203_ = lean_ctor_get(v_date_4156_, 0);
lean_dec(v_unused_4203_);
v___x_4196_ = v_date_4156_;
v_isShared_4197_ = v_isSharedCheck_4202_;
goto v_resetjp_4195_;
}
else
{
lean_inc(v_Z_4194_);
lean_inc(v_x_4193_);
lean_inc(v_X_4192_);
lean_inc(v_O_4191_);
lean_inc(v_v_4190_);
lean_inc(v_zabbrev_4189_);
lean_inc(v_z_4188_);
lean_inc(v_V_4187_);
lean_inc(v_N_4186_);
lean_inc(v_n_4185_);
lean_inc(v_A_4184_);
lean_inc(v_S_4183_);
lean_inc(v_s_4182_);
lean_inc(v_m_4181_);
lean_inc(v_H_4180_);
lean_inc(v_k_4179_);
lean_inc(v_K_4178_);
lean_inc(v_h_4177_);
lean_inc(v_B_4176_);
lean_inc(v_b_4175_);
lean_inc(v_a_4174_);
lean_inc(v_F_4173_);
lean_inc(v_c_4172_);
lean_inc(v_e_4171_);
lean_inc(v_E_4170_);
lean_inc(v_W_4169_);
lean_inc(v_w_4168_);
lean_inc(v_q_4167_);
lean_inc(v_Q_4166_);
lean_inc(v_d_4165_);
lean_inc(v_L_4164_);
lean_inc(v_M_4163_);
lean_inc(v_D_4162_);
lean_inc(v_Y_4161_);
lean_inc(v_u_4160_);
lean_inc(v_y_4159_);
lean_dec(v_date_4156_);
v___x_4196_ = lean_box(0);
v_isShared_4197_ = v_isSharedCheck_4202_;
goto v_resetjp_4195_;
}
v_resetjp_4195_:
{
lean_object* v___x_4198_; lean_object* v___x_4200_; 
v___x_4198_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4198_, 0, v_data_4158_);
if (v_isShared_4197_ == 0)
{
lean_ctor_set(v___x_4196_, 0, v___x_4198_);
v___x_4200_ = v___x_4196_;
goto v_reusejp_4199_;
}
else
{
lean_object* v_reuseFailAlloc_4201_; 
v_reuseFailAlloc_4201_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_4201_, 0, v___x_4198_);
lean_ctor_set(v_reuseFailAlloc_4201_, 1, v_y_4159_);
lean_ctor_set(v_reuseFailAlloc_4201_, 2, v_u_4160_);
lean_ctor_set(v_reuseFailAlloc_4201_, 3, v_Y_4161_);
lean_ctor_set(v_reuseFailAlloc_4201_, 4, v_D_4162_);
lean_ctor_set(v_reuseFailAlloc_4201_, 5, v_M_4163_);
lean_ctor_set(v_reuseFailAlloc_4201_, 6, v_L_4164_);
lean_ctor_set(v_reuseFailAlloc_4201_, 7, v_d_4165_);
lean_ctor_set(v_reuseFailAlloc_4201_, 8, v_Q_4166_);
lean_ctor_set(v_reuseFailAlloc_4201_, 9, v_q_4167_);
lean_ctor_set(v_reuseFailAlloc_4201_, 10, v_w_4168_);
lean_ctor_set(v_reuseFailAlloc_4201_, 11, v_W_4169_);
lean_ctor_set(v_reuseFailAlloc_4201_, 12, v_E_4170_);
lean_ctor_set(v_reuseFailAlloc_4201_, 13, v_e_4171_);
lean_ctor_set(v_reuseFailAlloc_4201_, 14, v_c_4172_);
lean_ctor_set(v_reuseFailAlloc_4201_, 15, v_F_4173_);
lean_ctor_set(v_reuseFailAlloc_4201_, 16, v_a_4174_);
lean_ctor_set(v_reuseFailAlloc_4201_, 17, v_b_4175_);
lean_ctor_set(v_reuseFailAlloc_4201_, 18, v_B_4176_);
lean_ctor_set(v_reuseFailAlloc_4201_, 19, v_h_4177_);
lean_ctor_set(v_reuseFailAlloc_4201_, 20, v_K_4178_);
lean_ctor_set(v_reuseFailAlloc_4201_, 21, v_k_4179_);
lean_ctor_set(v_reuseFailAlloc_4201_, 22, v_H_4180_);
lean_ctor_set(v_reuseFailAlloc_4201_, 23, v_m_4181_);
lean_ctor_set(v_reuseFailAlloc_4201_, 24, v_s_4182_);
lean_ctor_set(v_reuseFailAlloc_4201_, 25, v_S_4183_);
lean_ctor_set(v_reuseFailAlloc_4201_, 26, v_A_4184_);
lean_ctor_set(v_reuseFailAlloc_4201_, 27, v_n_4185_);
lean_ctor_set(v_reuseFailAlloc_4201_, 28, v_N_4186_);
lean_ctor_set(v_reuseFailAlloc_4201_, 29, v_V_4187_);
lean_ctor_set(v_reuseFailAlloc_4201_, 30, v_z_4188_);
lean_ctor_set(v_reuseFailAlloc_4201_, 31, v_zabbrev_4189_);
lean_ctor_set(v_reuseFailAlloc_4201_, 32, v_v_4190_);
lean_ctor_set(v_reuseFailAlloc_4201_, 33, v_O_4191_);
lean_ctor_set(v_reuseFailAlloc_4201_, 34, v_X_4192_);
lean_ctor_set(v_reuseFailAlloc_4201_, 35, v_x_4193_);
lean_ctor_set(v_reuseFailAlloc_4201_, 36, v_Z_4194_);
v___x_4200_ = v_reuseFailAlloc_4201_;
goto v_reusejp_4199_;
}
v_reusejp_4199_:
{
return v___x_4200_;
}
}
}
case 1:
{
lean_object* v___x_4205_; uint8_t v_isShared_4206_; uint8_t v_isSharedCheck_4254_; 
v_isSharedCheck_4254_ = !lean_is_exclusive(v_modifier_4157_);
if (v_isSharedCheck_4254_ == 0)
{
lean_object* v_unused_4255_; 
v_unused_4255_ = lean_ctor_get(v_modifier_4157_, 0);
lean_dec(v_unused_4255_);
v___x_4205_ = v_modifier_4157_;
v_isShared_4206_ = v_isSharedCheck_4254_;
goto v_resetjp_4204_;
}
else
{
lean_dec(v_modifier_4157_);
v___x_4205_ = lean_box(0);
v_isShared_4206_ = v_isSharedCheck_4254_;
goto v_resetjp_4204_;
}
v_resetjp_4204_:
{
lean_object* v_G_4207_; lean_object* v_y_4208_; lean_object* v_Y_4209_; lean_object* v_D_4210_; lean_object* v_M_4211_; lean_object* v_L_4212_; lean_object* v_d_4213_; lean_object* v_Q_4214_; lean_object* v_q_4215_; lean_object* v_w_4216_; lean_object* v_W_4217_; lean_object* v_E_4218_; lean_object* v_e_4219_; lean_object* v_c_4220_; lean_object* v_F_4221_; lean_object* v_a_4222_; lean_object* v_b_4223_; lean_object* v_B_4224_; lean_object* v_h_4225_; lean_object* v_K_4226_; lean_object* v_k_4227_; lean_object* v_H_4228_; lean_object* v_m_4229_; lean_object* v_s_4230_; lean_object* v_S_4231_; lean_object* v_A_4232_; lean_object* v_n_4233_; lean_object* v_N_4234_; lean_object* v_V_4235_; lean_object* v_z_4236_; lean_object* v_zabbrev_4237_; lean_object* v_v_4238_; lean_object* v_O_4239_; lean_object* v_X_4240_; lean_object* v_x_4241_; lean_object* v_Z_4242_; lean_object* v___x_4244_; uint8_t v_isShared_4245_; uint8_t v_isSharedCheck_4252_; 
v_G_4207_ = lean_ctor_get(v_date_4156_, 0);
v_y_4208_ = lean_ctor_get(v_date_4156_, 1);
v_Y_4209_ = lean_ctor_get(v_date_4156_, 3);
v_D_4210_ = lean_ctor_get(v_date_4156_, 4);
v_M_4211_ = lean_ctor_get(v_date_4156_, 5);
v_L_4212_ = lean_ctor_get(v_date_4156_, 6);
v_d_4213_ = lean_ctor_get(v_date_4156_, 7);
v_Q_4214_ = lean_ctor_get(v_date_4156_, 8);
v_q_4215_ = lean_ctor_get(v_date_4156_, 9);
v_w_4216_ = lean_ctor_get(v_date_4156_, 10);
v_W_4217_ = lean_ctor_get(v_date_4156_, 11);
v_E_4218_ = lean_ctor_get(v_date_4156_, 12);
v_e_4219_ = lean_ctor_get(v_date_4156_, 13);
v_c_4220_ = lean_ctor_get(v_date_4156_, 14);
v_F_4221_ = lean_ctor_get(v_date_4156_, 15);
v_a_4222_ = lean_ctor_get(v_date_4156_, 16);
v_b_4223_ = lean_ctor_get(v_date_4156_, 17);
v_B_4224_ = lean_ctor_get(v_date_4156_, 18);
v_h_4225_ = lean_ctor_get(v_date_4156_, 19);
v_K_4226_ = lean_ctor_get(v_date_4156_, 20);
v_k_4227_ = lean_ctor_get(v_date_4156_, 21);
v_H_4228_ = lean_ctor_get(v_date_4156_, 22);
v_m_4229_ = lean_ctor_get(v_date_4156_, 23);
v_s_4230_ = lean_ctor_get(v_date_4156_, 24);
v_S_4231_ = lean_ctor_get(v_date_4156_, 25);
v_A_4232_ = lean_ctor_get(v_date_4156_, 26);
v_n_4233_ = lean_ctor_get(v_date_4156_, 27);
v_N_4234_ = lean_ctor_get(v_date_4156_, 28);
v_V_4235_ = lean_ctor_get(v_date_4156_, 29);
v_z_4236_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_4237_ = lean_ctor_get(v_date_4156_, 31);
v_v_4238_ = lean_ctor_get(v_date_4156_, 32);
v_O_4239_ = lean_ctor_get(v_date_4156_, 33);
v_X_4240_ = lean_ctor_get(v_date_4156_, 34);
v_x_4241_ = lean_ctor_get(v_date_4156_, 35);
v_Z_4242_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_4252_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_4252_ == 0)
{
lean_object* v_unused_4253_; 
v_unused_4253_ = lean_ctor_get(v_date_4156_, 2);
lean_dec(v_unused_4253_);
v___x_4244_ = v_date_4156_;
v_isShared_4245_ = v_isSharedCheck_4252_;
goto v_resetjp_4243_;
}
else
{
lean_inc(v_Z_4242_);
lean_inc(v_x_4241_);
lean_inc(v_X_4240_);
lean_inc(v_O_4239_);
lean_inc(v_v_4238_);
lean_inc(v_zabbrev_4237_);
lean_inc(v_z_4236_);
lean_inc(v_V_4235_);
lean_inc(v_N_4234_);
lean_inc(v_n_4233_);
lean_inc(v_A_4232_);
lean_inc(v_S_4231_);
lean_inc(v_s_4230_);
lean_inc(v_m_4229_);
lean_inc(v_H_4228_);
lean_inc(v_k_4227_);
lean_inc(v_K_4226_);
lean_inc(v_h_4225_);
lean_inc(v_B_4224_);
lean_inc(v_b_4223_);
lean_inc(v_a_4222_);
lean_inc(v_F_4221_);
lean_inc(v_c_4220_);
lean_inc(v_e_4219_);
lean_inc(v_E_4218_);
lean_inc(v_W_4217_);
lean_inc(v_w_4216_);
lean_inc(v_q_4215_);
lean_inc(v_Q_4214_);
lean_inc(v_d_4213_);
lean_inc(v_L_4212_);
lean_inc(v_M_4211_);
lean_inc(v_D_4210_);
lean_inc(v_Y_4209_);
lean_inc(v_y_4208_);
lean_inc(v_G_4207_);
lean_dec(v_date_4156_);
v___x_4244_ = lean_box(0);
v_isShared_4245_ = v_isSharedCheck_4252_;
goto v_resetjp_4243_;
}
v_resetjp_4243_:
{
lean_object* v___x_4247_; 
if (v_isShared_4206_ == 0)
{
lean_ctor_set(v___x_4205_, 0, v_data_4158_);
v___x_4247_ = v___x_4205_;
goto v_reusejp_4246_;
}
else
{
lean_object* v_reuseFailAlloc_4251_; 
v_reuseFailAlloc_4251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4251_, 0, v_data_4158_);
v___x_4247_ = v_reuseFailAlloc_4251_;
goto v_reusejp_4246_;
}
v_reusejp_4246_:
{
lean_object* v___x_4249_; 
if (v_isShared_4245_ == 0)
{
lean_ctor_set(v___x_4244_, 2, v___x_4247_);
v___x_4249_ = v___x_4244_;
goto v_reusejp_4248_;
}
else
{
lean_object* v_reuseFailAlloc_4250_; 
v_reuseFailAlloc_4250_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_4250_, 0, v_G_4207_);
lean_ctor_set(v_reuseFailAlloc_4250_, 1, v_y_4208_);
lean_ctor_set(v_reuseFailAlloc_4250_, 2, v___x_4247_);
lean_ctor_set(v_reuseFailAlloc_4250_, 3, v_Y_4209_);
lean_ctor_set(v_reuseFailAlloc_4250_, 4, v_D_4210_);
lean_ctor_set(v_reuseFailAlloc_4250_, 5, v_M_4211_);
lean_ctor_set(v_reuseFailAlloc_4250_, 6, v_L_4212_);
lean_ctor_set(v_reuseFailAlloc_4250_, 7, v_d_4213_);
lean_ctor_set(v_reuseFailAlloc_4250_, 8, v_Q_4214_);
lean_ctor_set(v_reuseFailAlloc_4250_, 9, v_q_4215_);
lean_ctor_set(v_reuseFailAlloc_4250_, 10, v_w_4216_);
lean_ctor_set(v_reuseFailAlloc_4250_, 11, v_W_4217_);
lean_ctor_set(v_reuseFailAlloc_4250_, 12, v_E_4218_);
lean_ctor_set(v_reuseFailAlloc_4250_, 13, v_e_4219_);
lean_ctor_set(v_reuseFailAlloc_4250_, 14, v_c_4220_);
lean_ctor_set(v_reuseFailAlloc_4250_, 15, v_F_4221_);
lean_ctor_set(v_reuseFailAlloc_4250_, 16, v_a_4222_);
lean_ctor_set(v_reuseFailAlloc_4250_, 17, v_b_4223_);
lean_ctor_set(v_reuseFailAlloc_4250_, 18, v_B_4224_);
lean_ctor_set(v_reuseFailAlloc_4250_, 19, v_h_4225_);
lean_ctor_set(v_reuseFailAlloc_4250_, 20, v_K_4226_);
lean_ctor_set(v_reuseFailAlloc_4250_, 21, v_k_4227_);
lean_ctor_set(v_reuseFailAlloc_4250_, 22, v_H_4228_);
lean_ctor_set(v_reuseFailAlloc_4250_, 23, v_m_4229_);
lean_ctor_set(v_reuseFailAlloc_4250_, 24, v_s_4230_);
lean_ctor_set(v_reuseFailAlloc_4250_, 25, v_S_4231_);
lean_ctor_set(v_reuseFailAlloc_4250_, 26, v_A_4232_);
lean_ctor_set(v_reuseFailAlloc_4250_, 27, v_n_4233_);
lean_ctor_set(v_reuseFailAlloc_4250_, 28, v_N_4234_);
lean_ctor_set(v_reuseFailAlloc_4250_, 29, v_V_4235_);
lean_ctor_set(v_reuseFailAlloc_4250_, 30, v_z_4236_);
lean_ctor_set(v_reuseFailAlloc_4250_, 31, v_zabbrev_4237_);
lean_ctor_set(v_reuseFailAlloc_4250_, 32, v_v_4238_);
lean_ctor_set(v_reuseFailAlloc_4250_, 33, v_O_4239_);
lean_ctor_set(v_reuseFailAlloc_4250_, 34, v_X_4240_);
lean_ctor_set(v_reuseFailAlloc_4250_, 35, v_x_4241_);
lean_ctor_set(v_reuseFailAlloc_4250_, 36, v_Z_4242_);
v___x_4249_ = v_reuseFailAlloc_4250_;
goto v_reusejp_4248_;
}
v_reusejp_4248_:
{
return v___x_4249_;
}
}
}
}
}
case 2:
{
lean_object* v___x_4257_; uint8_t v_isShared_4258_; uint8_t v_isSharedCheck_4306_; 
v_isSharedCheck_4306_ = !lean_is_exclusive(v_modifier_4157_);
if (v_isSharedCheck_4306_ == 0)
{
lean_object* v_unused_4307_; 
v_unused_4307_ = lean_ctor_get(v_modifier_4157_, 0);
lean_dec(v_unused_4307_);
v___x_4257_ = v_modifier_4157_;
v_isShared_4258_ = v_isSharedCheck_4306_;
goto v_resetjp_4256_;
}
else
{
lean_dec(v_modifier_4157_);
v___x_4257_ = lean_box(0);
v_isShared_4258_ = v_isSharedCheck_4306_;
goto v_resetjp_4256_;
}
v_resetjp_4256_:
{
lean_object* v_G_4259_; lean_object* v_u_4260_; lean_object* v_Y_4261_; lean_object* v_D_4262_; lean_object* v_M_4263_; lean_object* v_L_4264_; lean_object* v_d_4265_; lean_object* v_Q_4266_; lean_object* v_q_4267_; lean_object* v_w_4268_; lean_object* v_W_4269_; lean_object* v_E_4270_; lean_object* v_e_4271_; lean_object* v_c_4272_; lean_object* v_F_4273_; lean_object* v_a_4274_; lean_object* v_b_4275_; lean_object* v_B_4276_; lean_object* v_h_4277_; lean_object* v_K_4278_; lean_object* v_k_4279_; lean_object* v_H_4280_; lean_object* v_m_4281_; lean_object* v_s_4282_; lean_object* v_S_4283_; lean_object* v_A_4284_; lean_object* v_n_4285_; lean_object* v_N_4286_; lean_object* v_V_4287_; lean_object* v_z_4288_; lean_object* v_zabbrev_4289_; lean_object* v_v_4290_; lean_object* v_O_4291_; lean_object* v_X_4292_; lean_object* v_x_4293_; lean_object* v_Z_4294_; lean_object* v___x_4296_; uint8_t v_isShared_4297_; uint8_t v_isSharedCheck_4304_; 
v_G_4259_ = lean_ctor_get(v_date_4156_, 0);
v_u_4260_ = lean_ctor_get(v_date_4156_, 2);
v_Y_4261_ = lean_ctor_get(v_date_4156_, 3);
v_D_4262_ = lean_ctor_get(v_date_4156_, 4);
v_M_4263_ = lean_ctor_get(v_date_4156_, 5);
v_L_4264_ = lean_ctor_get(v_date_4156_, 6);
v_d_4265_ = lean_ctor_get(v_date_4156_, 7);
v_Q_4266_ = lean_ctor_get(v_date_4156_, 8);
v_q_4267_ = lean_ctor_get(v_date_4156_, 9);
v_w_4268_ = lean_ctor_get(v_date_4156_, 10);
v_W_4269_ = lean_ctor_get(v_date_4156_, 11);
v_E_4270_ = lean_ctor_get(v_date_4156_, 12);
v_e_4271_ = lean_ctor_get(v_date_4156_, 13);
v_c_4272_ = lean_ctor_get(v_date_4156_, 14);
v_F_4273_ = lean_ctor_get(v_date_4156_, 15);
v_a_4274_ = lean_ctor_get(v_date_4156_, 16);
v_b_4275_ = lean_ctor_get(v_date_4156_, 17);
v_B_4276_ = lean_ctor_get(v_date_4156_, 18);
v_h_4277_ = lean_ctor_get(v_date_4156_, 19);
v_K_4278_ = lean_ctor_get(v_date_4156_, 20);
v_k_4279_ = lean_ctor_get(v_date_4156_, 21);
v_H_4280_ = lean_ctor_get(v_date_4156_, 22);
v_m_4281_ = lean_ctor_get(v_date_4156_, 23);
v_s_4282_ = lean_ctor_get(v_date_4156_, 24);
v_S_4283_ = lean_ctor_get(v_date_4156_, 25);
v_A_4284_ = lean_ctor_get(v_date_4156_, 26);
v_n_4285_ = lean_ctor_get(v_date_4156_, 27);
v_N_4286_ = lean_ctor_get(v_date_4156_, 28);
v_V_4287_ = lean_ctor_get(v_date_4156_, 29);
v_z_4288_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_4289_ = lean_ctor_get(v_date_4156_, 31);
v_v_4290_ = lean_ctor_get(v_date_4156_, 32);
v_O_4291_ = lean_ctor_get(v_date_4156_, 33);
v_X_4292_ = lean_ctor_get(v_date_4156_, 34);
v_x_4293_ = lean_ctor_get(v_date_4156_, 35);
v_Z_4294_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_4304_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_4304_ == 0)
{
lean_object* v_unused_4305_; 
v_unused_4305_ = lean_ctor_get(v_date_4156_, 1);
lean_dec(v_unused_4305_);
v___x_4296_ = v_date_4156_;
v_isShared_4297_ = v_isSharedCheck_4304_;
goto v_resetjp_4295_;
}
else
{
lean_inc(v_Z_4294_);
lean_inc(v_x_4293_);
lean_inc(v_X_4292_);
lean_inc(v_O_4291_);
lean_inc(v_v_4290_);
lean_inc(v_zabbrev_4289_);
lean_inc(v_z_4288_);
lean_inc(v_V_4287_);
lean_inc(v_N_4286_);
lean_inc(v_n_4285_);
lean_inc(v_A_4284_);
lean_inc(v_S_4283_);
lean_inc(v_s_4282_);
lean_inc(v_m_4281_);
lean_inc(v_H_4280_);
lean_inc(v_k_4279_);
lean_inc(v_K_4278_);
lean_inc(v_h_4277_);
lean_inc(v_B_4276_);
lean_inc(v_b_4275_);
lean_inc(v_a_4274_);
lean_inc(v_F_4273_);
lean_inc(v_c_4272_);
lean_inc(v_e_4271_);
lean_inc(v_E_4270_);
lean_inc(v_W_4269_);
lean_inc(v_w_4268_);
lean_inc(v_q_4267_);
lean_inc(v_Q_4266_);
lean_inc(v_d_4265_);
lean_inc(v_L_4264_);
lean_inc(v_M_4263_);
lean_inc(v_D_4262_);
lean_inc(v_Y_4261_);
lean_inc(v_u_4260_);
lean_inc(v_G_4259_);
lean_dec(v_date_4156_);
v___x_4296_ = lean_box(0);
v_isShared_4297_ = v_isSharedCheck_4304_;
goto v_resetjp_4295_;
}
v_resetjp_4295_:
{
lean_object* v___x_4299_; 
if (v_isShared_4258_ == 0)
{
lean_ctor_set_tag(v___x_4257_, 1);
lean_ctor_set(v___x_4257_, 0, v_data_4158_);
v___x_4299_ = v___x_4257_;
goto v_reusejp_4298_;
}
else
{
lean_object* v_reuseFailAlloc_4303_; 
v_reuseFailAlloc_4303_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4303_, 0, v_data_4158_);
v___x_4299_ = v_reuseFailAlloc_4303_;
goto v_reusejp_4298_;
}
v_reusejp_4298_:
{
lean_object* v___x_4301_; 
if (v_isShared_4297_ == 0)
{
lean_ctor_set(v___x_4296_, 1, v___x_4299_);
v___x_4301_ = v___x_4296_;
goto v_reusejp_4300_;
}
else
{
lean_object* v_reuseFailAlloc_4302_; 
v_reuseFailAlloc_4302_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_4302_, 0, v_G_4259_);
lean_ctor_set(v_reuseFailAlloc_4302_, 1, v___x_4299_);
lean_ctor_set(v_reuseFailAlloc_4302_, 2, v_u_4260_);
lean_ctor_set(v_reuseFailAlloc_4302_, 3, v_Y_4261_);
lean_ctor_set(v_reuseFailAlloc_4302_, 4, v_D_4262_);
lean_ctor_set(v_reuseFailAlloc_4302_, 5, v_M_4263_);
lean_ctor_set(v_reuseFailAlloc_4302_, 6, v_L_4264_);
lean_ctor_set(v_reuseFailAlloc_4302_, 7, v_d_4265_);
lean_ctor_set(v_reuseFailAlloc_4302_, 8, v_Q_4266_);
lean_ctor_set(v_reuseFailAlloc_4302_, 9, v_q_4267_);
lean_ctor_set(v_reuseFailAlloc_4302_, 10, v_w_4268_);
lean_ctor_set(v_reuseFailAlloc_4302_, 11, v_W_4269_);
lean_ctor_set(v_reuseFailAlloc_4302_, 12, v_E_4270_);
lean_ctor_set(v_reuseFailAlloc_4302_, 13, v_e_4271_);
lean_ctor_set(v_reuseFailAlloc_4302_, 14, v_c_4272_);
lean_ctor_set(v_reuseFailAlloc_4302_, 15, v_F_4273_);
lean_ctor_set(v_reuseFailAlloc_4302_, 16, v_a_4274_);
lean_ctor_set(v_reuseFailAlloc_4302_, 17, v_b_4275_);
lean_ctor_set(v_reuseFailAlloc_4302_, 18, v_B_4276_);
lean_ctor_set(v_reuseFailAlloc_4302_, 19, v_h_4277_);
lean_ctor_set(v_reuseFailAlloc_4302_, 20, v_K_4278_);
lean_ctor_set(v_reuseFailAlloc_4302_, 21, v_k_4279_);
lean_ctor_set(v_reuseFailAlloc_4302_, 22, v_H_4280_);
lean_ctor_set(v_reuseFailAlloc_4302_, 23, v_m_4281_);
lean_ctor_set(v_reuseFailAlloc_4302_, 24, v_s_4282_);
lean_ctor_set(v_reuseFailAlloc_4302_, 25, v_S_4283_);
lean_ctor_set(v_reuseFailAlloc_4302_, 26, v_A_4284_);
lean_ctor_set(v_reuseFailAlloc_4302_, 27, v_n_4285_);
lean_ctor_set(v_reuseFailAlloc_4302_, 28, v_N_4286_);
lean_ctor_set(v_reuseFailAlloc_4302_, 29, v_V_4287_);
lean_ctor_set(v_reuseFailAlloc_4302_, 30, v_z_4288_);
lean_ctor_set(v_reuseFailAlloc_4302_, 31, v_zabbrev_4289_);
lean_ctor_set(v_reuseFailAlloc_4302_, 32, v_v_4290_);
lean_ctor_set(v_reuseFailAlloc_4302_, 33, v_O_4291_);
lean_ctor_set(v_reuseFailAlloc_4302_, 34, v_X_4292_);
lean_ctor_set(v_reuseFailAlloc_4302_, 35, v_x_4293_);
lean_ctor_set(v_reuseFailAlloc_4302_, 36, v_Z_4294_);
v___x_4301_ = v_reuseFailAlloc_4302_;
goto v_reusejp_4300_;
}
v_reusejp_4300_:
{
return v___x_4301_;
}
}
}
}
}
case 3:
{
lean_object* v___x_4309_; uint8_t v_isShared_4310_; uint8_t v_isSharedCheck_4358_; 
v_isSharedCheck_4358_ = !lean_is_exclusive(v_modifier_4157_);
if (v_isSharedCheck_4358_ == 0)
{
lean_object* v_unused_4359_; 
v_unused_4359_ = lean_ctor_get(v_modifier_4157_, 0);
lean_dec(v_unused_4359_);
v___x_4309_ = v_modifier_4157_;
v_isShared_4310_ = v_isSharedCheck_4358_;
goto v_resetjp_4308_;
}
else
{
lean_dec(v_modifier_4157_);
v___x_4309_ = lean_box(0);
v_isShared_4310_ = v_isSharedCheck_4358_;
goto v_resetjp_4308_;
}
v_resetjp_4308_:
{
lean_object* v_G_4311_; lean_object* v_y_4312_; lean_object* v_u_4313_; lean_object* v_Y_4314_; lean_object* v_M_4315_; lean_object* v_L_4316_; lean_object* v_d_4317_; lean_object* v_Q_4318_; lean_object* v_q_4319_; lean_object* v_w_4320_; lean_object* v_W_4321_; lean_object* v_E_4322_; lean_object* v_e_4323_; lean_object* v_c_4324_; lean_object* v_F_4325_; lean_object* v_a_4326_; lean_object* v_b_4327_; lean_object* v_B_4328_; lean_object* v_h_4329_; lean_object* v_K_4330_; lean_object* v_k_4331_; lean_object* v_H_4332_; lean_object* v_m_4333_; lean_object* v_s_4334_; lean_object* v_S_4335_; lean_object* v_A_4336_; lean_object* v_n_4337_; lean_object* v_N_4338_; lean_object* v_V_4339_; lean_object* v_z_4340_; lean_object* v_zabbrev_4341_; lean_object* v_v_4342_; lean_object* v_O_4343_; lean_object* v_X_4344_; lean_object* v_x_4345_; lean_object* v_Z_4346_; lean_object* v___x_4348_; uint8_t v_isShared_4349_; uint8_t v_isSharedCheck_4356_; 
v_G_4311_ = lean_ctor_get(v_date_4156_, 0);
v_y_4312_ = lean_ctor_get(v_date_4156_, 1);
v_u_4313_ = lean_ctor_get(v_date_4156_, 2);
v_Y_4314_ = lean_ctor_get(v_date_4156_, 3);
v_M_4315_ = lean_ctor_get(v_date_4156_, 5);
v_L_4316_ = lean_ctor_get(v_date_4156_, 6);
v_d_4317_ = lean_ctor_get(v_date_4156_, 7);
v_Q_4318_ = lean_ctor_get(v_date_4156_, 8);
v_q_4319_ = lean_ctor_get(v_date_4156_, 9);
v_w_4320_ = lean_ctor_get(v_date_4156_, 10);
v_W_4321_ = lean_ctor_get(v_date_4156_, 11);
v_E_4322_ = lean_ctor_get(v_date_4156_, 12);
v_e_4323_ = lean_ctor_get(v_date_4156_, 13);
v_c_4324_ = lean_ctor_get(v_date_4156_, 14);
v_F_4325_ = lean_ctor_get(v_date_4156_, 15);
v_a_4326_ = lean_ctor_get(v_date_4156_, 16);
v_b_4327_ = lean_ctor_get(v_date_4156_, 17);
v_B_4328_ = lean_ctor_get(v_date_4156_, 18);
v_h_4329_ = lean_ctor_get(v_date_4156_, 19);
v_K_4330_ = lean_ctor_get(v_date_4156_, 20);
v_k_4331_ = lean_ctor_get(v_date_4156_, 21);
v_H_4332_ = lean_ctor_get(v_date_4156_, 22);
v_m_4333_ = lean_ctor_get(v_date_4156_, 23);
v_s_4334_ = lean_ctor_get(v_date_4156_, 24);
v_S_4335_ = lean_ctor_get(v_date_4156_, 25);
v_A_4336_ = lean_ctor_get(v_date_4156_, 26);
v_n_4337_ = lean_ctor_get(v_date_4156_, 27);
v_N_4338_ = lean_ctor_get(v_date_4156_, 28);
v_V_4339_ = lean_ctor_get(v_date_4156_, 29);
v_z_4340_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_4341_ = lean_ctor_get(v_date_4156_, 31);
v_v_4342_ = lean_ctor_get(v_date_4156_, 32);
v_O_4343_ = lean_ctor_get(v_date_4156_, 33);
v_X_4344_ = lean_ctor_get(v_date_4156_, 34);
v_x_4345_ = lean_ctor_get(v_date_4156_, 35);
v_Z_4346_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_4356_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_4356_ == 0)
{
lean_object* v_unused_4357_; 
v_unused_4357_ = lean_ctor_get(v_date_4156_, 4);
lean_dec(v_unused_4357_);
v___x_4348_ = v_date_4156_;
v_isShared_4349_ = v_isSharedCheck_4356_;
goto v_resetjp_4347_;
}
else
{
lean_inc(v_Z_4346_);
lean_inc(v_x_4345_);
lean_inc(v_X_4344_);
lean_inc(v_O_4343_);
lean_inc(v_v_4342_);
lean_inc(v_zabbrev_4341_);
lean_inc(v_z_4340_);
lean_inc(v_V_4339_);
lean_inc(v_N_4338_);
lean_inc(v_n_4337_);
lean_inc(v_A_4336_);
lean_inc(v_S_4335_);
lean_inc(v_s_4334_);
lean_inc(v_m_4333_);
lean_inc(v_H_4332_);
lean_inc(v_k_4331_);
lean_inc(v_K_4330_);
lean_inc(v_h_4329_);
lean_inc(v_B_4328_);
lean_inc(v_b_4327_);
lean_inc(v_a_4326_);
lean_inc(v_F_4325_);
lean_inc(v_c_4324_);
lean_inc(v_e_4323_);
lean_inc(v_E_4322_);
lean_inc(v_W_4321_);
lean_inc(v_w_4320_);
lean_inc(v_q_4319_);
lean_inc(v_Q_4318_);
lean_inc(v_d_4317_);
lean_inc(v_L_4316_);
lean_inc(v_M_4315_);
lean_inc(v_Y_4314_);
lean_inc(v_u_4313_);
lean_inc(v_y_4312_);
lean_inc(v_G_4311_);
lean_dec(v_date_4156_);
v___x_4348_ = lean_box(0);
v_isShared_4349_ = v_isSharedCheck_4356_;
goto v_resetjp_4347_;
}
v_resetjp_4347_:
{
lean_object* v___x_4351_; 
if (v_isShared_4310_ == 0)
{
lean_ctor_set_tag(v___x_4309_, 1);
lean_ctor_set(v___x_4309_, 0, v_data_4158_);
v___x_4351_ = v___x_4309_;
goto v_reusejp_4350_;
}
else
{
lean_object* v_reuseFailAlloc_4355_; 
v_reuseFailAlloc_4355_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4355_, 0, v_data_4158_);
v___x_4351_ = v_reuseFailAlloc_4355_;
goto v_reusejp_4350_;
}
v_reusejp_4350_:
{
lean_object* v___x_4353_; 
if (v_isShared_4349_ == 0)
{
lean_ctor_set(v___x_4348_, 4, v___x_4351_);
v___x_4353_ = v___x_4348_;
goto v_reusejp_4352_;
}
else
{
lean_object* v_reuseFailAlloc_4354_; 
v_reuseFailAlloc_4354_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_4354_, 0, v_G_4311_);
lean_ctor_set(v_reuseFailAlloc_4354_, 1, v_y_4312_);
lean_ctor_set(v_reuseFailAlloc_4354_, 2, v_u_4313_);
lean_ctor_set(v_reuseFailAlloc_4354_, 3, v_Y_4314_);
lean_ctor_set(v_reuseFailAlloc_4354_, 4, v___x_4351_);
lean_ctor_set(v_reuseFailAlloc_4354_, 5, v_M_4315_);
lean_ctor_set(v_reuseFailAlloc_4354_, 6, v_L_4316_);
lean_ctor_set(v_reuseFailAlloc_4354_, 7, v_d_4317_);
lean_ctor_set(v_reuseFailAlloc_4354_, 8, v_Q_4318_);
lean_ctor_set(v_reuseFailAlloc_4354_, 9, v_q_4319_);
lean_ctor_set(v_reuseFailAlloc_4354_, 10, v_w_4320_);
lean_ctor_set(v_reuseFailAlloc_4354_, 11, v_W_4321_);
lean_ctor_set(v_reuseFailAlloc_4354_, 12, v_E_4322_);
lean_ctor_set(v_reuseFailAlloc_4354_, 13, v_e_4323_);
lean_ctor_set(v_reuseFailAlloc_4354_, 14, v_c_4324_);
lean_ctor_set(v_reuseFailAlloc_4354_, 15, v_F_4325_);
lean_ctor_set(v_reuseFailAlloc_4354_, 16, v_a_4326_);
lean_ctor_set(v_reuseFailAlloc_4354_, 17, v_b_4327_);
lean_ctor_set(v_reuseFailAlloc_4354_, 18, v_B_4328_);
lean_ctor_set(v_reuseFailAlloc_4354_, 19, v_h_4329_);
lean_ctor_set(v_reuseFailAlloc_4354_, 20, v_K_4330_);
lean_ctor_set(v_reuseFailAlloc_4354_, 21, v_k_4331_);
lean_ctor_set(v_reuseFailAlloc_4354_, 22, v_H_4332_);
lean_ctor_set(v_reuseFailAlloc_4354_, 23, v_m_4333_);
lean_ctor_set(v_reuseFailAlloc_4354_, 24, v_s_4334_);
lean_ctor_set(v_reuseFailAlloc_4354_, 25, v_S_4335_);
lean_ctor_set(v_reuseFailAlloc_4354_, 26, v_A_4336_);
lean_ctor_set(v_reuseFailAlloc_4354_, 27, v_n_4337_);
lean_ctor_set(v_reuseFailAlloc_4354_, 28, v_N_4338_);
lean_ctor_set(v_reuseFailAlloc_4354_, 29, v_V_4339_);
lean_ctor_set(v_reuseFailAlloc_4354_, 30, v_z_4340_);
lean_ctor_set(v_reuseFailAlloc_4354_, 31, v_zabbrev_4341_);
lean_ctor_set(v_reuseFailAlloc_4354_, 32, v_v_4342_);
lean_ctor_set(v_reuseFailAlloc_4354_, 33, v_O_4343_);
lean_ctor_set(v_reuseFailAlloc_4354_, 34, v_X_4344_);
lean_ctor_set(v_reuseFailAlloc_4354_, 35, v_x_4345_);
lean_ctor_set(v_reuseFailAlloc_4354_, 36, v_Z_4346_);
v___x_4353_ = v_reuseFailAlloc_4354_;
goto v_reusejp_4352_;
}
v_reusejp_4352_:
{
return v___x_4353_;
}
}
}
}
}
case 4:
{
lean_object* v___x_4361_; uint8_t v_isShared_4362_; uint8_t v_isSharedCheck_4410_; 
v_isSharedCheck_4410_ = !lean_is_exclusive(v_modifier_4157_);
if (v_isSharedCheck_4410_ == 0)
{
lean_object* v_unused_4411_; 
v_unused_4411_ = lean_ctor_get(v_modifier_4157_, 0);
lean_dec(v_unused_4411_);
v___x_4361_ = v_modifier_4157_;
v_isShared_4362_ = v_isSharedCheck_4410_;
goto v_resetjp_4360_;
}
else
{
lean_dec(v_modifier_4157_);
v___x_4361_ = lean_box(0);
v_isShared_4362_ = v_isSharedCheck_4410_;
goto v_resetjp_4360_;
}
v_resetjp_4360_:
{
lean_object* v_G_4363_; lean_object* v_y_4364_; lean_object* v_u_4365_; lean_object* v_Y_4366_; lean_object* v_D_4367_; lean_object* v_L_4368_; lean_object* v_d_4369_; lean_object* v_Q_4370_; lean_object* v_q_4371_; lean_object* v_w_4372_; lean_object* v_W_4373_; lean_object* v_E_4374_; lean_object* v_e_4375_; lean_object* v_c_4376_; lean_object* v_F_4377_; lean_object* v_a_4378_; lean_object* v_b_4379_; lean_object* v_B_4380_; lean_object* v_h_4381_; lean_object* v_K_4382_; lean_object* v_k_4383_; lean_object* v_H_4384_; lean_object* v_m_4385_; lean_object* v_s_4386_; lean_object* v_S_4387_; lean_object* v_A_4388_; lean_object* v_n_4389_; lean_object* v_N_4390_; lean_object* v_V_4391_; lean_object* v_z_4392_; lean_object* v_zabbrev_4393_; lean_object* v_v_4394_; lean_object* v_O_4395_; lean_object* v_X_4396_; lean_object* v_x_4397_; lean_object* v_Z_4398_; lean_object* v___x_4400_; uint8_t v_isShared_4401_; uint8_t v_isSharedCheck_4408_; 
v_G_4363_ = lean_ctor_get(v_date_4156_, 0);
v_y_4364_ = lean_ctor_get(v_date_4156_, 1);
v_u_4365_ = lean_ctor_get(v_date_4156_, 2);
v_Y_4366_ = lean_ctor_get(v_date_4156_, 3);
v_D_4367_ = lean_ctor_get(v_date_4156_, 4);
v_L_4368_ = lean_ctor_get(v_date_4156_, 6);
v_d_4369_ = lean_ctor_get(v_date_4156_, 7);
v_Q_4370_ = lean_ctor_get(v_date_4156_, 8);
v_q_4371_ = lean_ctor_get(v_date_4156_, 9);
v_w_4372_ = lean_ctor_get(v_date_4156_, 10);
v_W_4373_ = lean_ctor_get(v_date_4156_, 11);
v_E_4374_ = lean_ctor_get(v_date_4156_, 12);
v_e_4375_ = lean_ctor_get(v_date_4156_, 13);
v_c_4376_ = lean_ctor_get(v_date_4156_, 14);
v_F_4377_ = lean_ctor_get(v_date_4156_, 15);
v_a_4378_ = lean_ctor_get(v_date_4156_, 16);
v_b_4379_ = lean_ctor_get(v_date_4156_, 17);
v_B_4380_ = lean_ctor_get(v_date_4156_, 18);
v_h_4381_ = lean_ctor_get(v_date_4156_, 19);
v_K_4382_ = lean_ctor_get(v_date_4156_, 20);
v_k_4383_ = lean_ctor_get(v_date_4156_, 21);
v_H_4384_ = lean_ctor_get(v_date_4156_, 22);
v_m_4385_ = lean_ctor_get(v_date_4156_, 23);
v_s_4386_ = lean_ctor_get(v_date_4156_, 24);
v_S_4387_ = lean_ctor_get(v_date_4156_, 25);
v_A_4388_ = lean_ctor_get(v_date_4156_, 26);
v_n_4389_ = lean_ctor_get(v_date_4156_, 27);
v_N_4390_ = lean_ctor_get(v_date_4156_, 28);
v_V_4391_ = lean_ctor_get(v_date_4156_, 29);
v_z_4392_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_4393_ = lean_ctor_get(v_date_4156_, 31);
v_v_4394_ = lean_ctor_get(v_date_4156_, 32);
v_O_4395_ = lean_ctor_get(v_date_4156_, 33);
v_X_4396_ = lean_ctor_get(v_date_4156_, 34);
v_x_4397_ = lean_ctor_get(v_date_4156_, 35);
v_Z_4398_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_4408_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_4408_ == 0)
{
lean_object* v_unused_4409_; 
v_unused_4409_ = lean_ctor_get(v_date_4156_, 5);
lean_dec(v_unused_4409_);
v___x_4400_ = v_date_4156_;
v_isShared_4401_ = v_isSharedCheck_4408_;
goto v_resetjp_4399_;
}
else
{
lean_inc(v_Z_4398_);
lean_inc(v_x_4397_);
lean_inc(v_X_4396_);
lean_inc(v_O_4395_);
lean_inc(v_v_4394_);
lean_inc(v_zabbrev_4393_);
lean_inc(v_z_4392_);
lean_inc(v_V_4391_);
lean_inc(v_N_4390_);
lean_inc(v_n_4389_);
lean_inc(v_A_4388_);
lean_inc(v_S_4387_);
lean_inc(v_s_4386_);
lean_inc(v_m_4385_);
lean_inc(v_H_4384_);
lean_inc(v_k_4383_);
lean_inc(v_K_4382_);
lean_inc(v_h_4381_);
lean_inc(v_B_4380_);
lean_inc(v_b_4379_);
lean_inc(v_a_4378_);
lean_inc(v_F_4377_);
lean_inc(v_c_4376_);
lean_inc(v_e_4375_);
lean_inc(v_E_4374_);
lean_inc(v_W_4373_);
lean_inc(v_w_4372_);
lean_inc(v_q_4371_);
lean_inc(v_Q_4370_);
lean_inc(v_d_4369_);
lean_inc(v_L_4368_);
lean_inc(v_D_4367_);
lean_inc(v_Y_4366_);
lean_inc(v_u_4365_);
lean_inc(v_y_4364_);
lean_inc(v_G_4363_);
lean_dec(v_date_4156_);
v___x_4400_ = lean_box(0);
v_isShared_4401_ = v_isSharedCheck_4408_;
goto v_resetjp_4399_;
}
v_resetjp_4399_:
{
lean_object* v___x_4403_; 
if (v_isShared_4362_ == 0)
{
lean_ctor_set_tag(v___x_4361_, 1);
lean_ctor_set(v___x_4361_, 0, v_data_4158_);
v___x_4403_ = v___x_4361_;
goto v_reusejp_4402_;
}
else
{
lean_object* v_reuseFailAlloc_4407_; 
v_reuseFailAlloc_4407_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4407_, 0, v_data_4158_);
v___x_4403_ = v_reuseFailAlloc_4407_;
goto v_reusejp_4402_;
}
v_reusejp_4402_:
{
lean_object* v___x_4405_; 
if (v_isShared_4401_ == 0)
{
lean_ctor_set(v___x_4400_, 5, v___x_4403_);
v___x_4405_ = v___x_4400_;
goto v_reusejp_4404_;
}
else
{
lean_object* v_reuseFailAlloc_4406_; 
v_reuseFailAlloc_4406_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_4406_, 0, v_G_4363_);
lean_ctor_set(v_reuseFailAlloc_4406_, 1, v_y_4364_);
lean_ctor_set(v_reuseFailAlloc_4406_, 2, v_u_4365_);
lean_ctor_set(v_reuseFailAlloc_4406_, 3, v_Y_4366_);
lean_ctor_set(v_reuseFailAlloc_4406_, 4, v_D_4367_);
lean_ctor_set(v_reuseFailAlloc_4406_, 5, v___x_4403_);
lean_ctor_set(v_reuseFailAlloc_4406_, 6, v_L_4368_);
lean_ctor_set(v_reuseFailAlloc_4406_, 7, v_d_4369_);
lean_ctor_set(v_reuseFailAlloc_4406_, 8, v_Q_4370_);
lean_ctor_set(v_reuseFailAlloc_4406_, 9, v_q_4371_);
lean_ctor_set(v_reuseFailAlloc_4406_, 10, v_w_4372_);
lean_ctor_set(v_reuseFailAlloc_4406_, 11, v_W_4373_);
lean_ctor_set(v_reuseFailAlloc_4406_, 12, v_E_4374_);
lean_ctor_set(v_reuseFailAlloc_4406_, 13, v_e_4375_);
lean_ctor_set(v_reuseFailAlloc_4406_, 14, v_c_4376_);
lean_ctor_set(v_reuseFailAlloc_4406_, 15, v_F_4377_);
lean_ctor_set(v_reuseFailAlloc_4406_, 16, v_a_4378_);
lean_ctor_set(v_reuseFailAlloc_4406_, 17, v_b_4379_);
lean_ctor_set(v_reuseFailAlloc_4406_, 18, v_B_4380_);
lean_ctor_set(v_reuseFailAlloc_4406_, 19, v_h_4381_);
lean_ctor_set(v_reuseFailAlloc_4406_, 20, v_K_4382_);
lean_ctor_set(v_reuseFailAlloc_4406_, 21, v_k_4383_);
lean_ctor_set(v_reuseFailAlloc_4406_, 22, v_H_4384_);
lean_ctor_set(v_reuseFailAlloc_4406_, 23, v_m_4385_);
lean_ctor_set(v_reuseFailAlloc_4406_, 24, v_s_4386_);
lean_ctor_set(v_reuseFailAlloc_4406_, 25, v_S_4387_);
lean_ctor_set(v_reuseFailAlloc_4406_, 26, v_A_4388_);
lean_ctor_set(v_reuseFailAlloc_4406_, 27, v_n_4389_);
lean_ctor_set(v_reuseFailAlloc_4406_, 28, v_N_4390_);
lean_ctor_set(v_reuseFailAlloc_4406_, 29, v_V_4391_);
lean_ctor_set(v_reuseFailAlloc_4406_, 30, v_z_4392_);
lean_ctor_set(v_reuseFailAlloc_4406_, 31, v_zabbrev_4393_);
lean_ctor_set(v_reuseFailAlloc_4406_, 32, v_v_4394_);
lean_ctor_set(v_reuseFailAlloc_4406_, 33, v_O_4395_);
lean_ctor_set(v_reuseFailAlloc_4406_, 34, v_X_4396_);
lean_ctor_set(v_reuseFailAlloc_4406_, 35, v_x_4397_);
lean_ctor_set(v_reuseFailAlloc_4406_, 36, v_Z_4398_);
v___x_4405_ = v_reuseFailAlloc_4406_;
goto v_reusejp_4404_;
}
v_reusejp_4404_:
{
return v___x_4405_;
}
}
}
}
}
case 5:
{
lean_object* v___x_4413_; uint8_t v_isShared_4414_; uint8_t v_isSharedCheck_4462_; 
v_isSharedCheck_4462_ = !lean_is_exclusive(v_modifier_4157_);
if (v_isSharedCheck_4462_ == 0)
{
lean_object* v_unused_4463_; 
v_unused_4463_ = lean_ctor_get(v_modifier_4157_, 0);
lean_dec(v_unused_4463_);
v___x_4413_ = v_modifier_4157_;
v_isShared_4414_ = v_isSharedCheck_4462_;
goto v_resetjp_4412_;
}
else
{
lean_dec(v_modifier_4157_);
v___x_4413_ = lean_box(0);
v_isShared_4414_ = v_isSharedCheck_4462_;
goto v_resetjp_4412_;
}
v_resetjp_4412_:
{
lean_object* v_G_4415_; lean_object* v_y_4416_; lean_object* v_u_4417_; lean_object* v_Y_4418_; lean_object* v_D_4419_; lean_object* v_M_4420_; lean_object* v_d_4421_; lean_object* v_Q_4422_; lean_object* v_q_4423_; lean_object* v_w_4424_; lean_object* v_W_4425_; lean_object* v_E_4426_; lean_object* v_e_4427_; lean_object* v_c_4428_; lean_object* v_F_4429_; lean_object* v_a_4430_; lean_object* v_b_4431_; lean_object* v_B_4432_; lean_object* v_h_4433_; lean_object* v_K_4434_; lean_object* v_k_4435_; lean_object* v_H_4436_; lean_object* v_m_4437_; lean_object* v_s_4438_; lean_object* v_S_4439_; lean_object* v_A_4440_; lean_object* v_n_4441_; lean_object* v_N_4442_; lean_object* v_V_4443_; lean_object* v_z_4444_; lean_object* v_zabbrev_4445_; lean_object* v_v_4446_; lean_object* v_O_4447_; lean_object* v_X_4448_; lean_object* v_x_4449_; lean_object* v_Z_4450_; lean_object* v___x_4452_; uint8_t v_isShared_4453_; uint8_t v_isSharedCheck_4460_; 
v_G_4415_ = lean_ctor_get(v_date_4156_, 0);
v_y_4416_ = lean_ctor_get(v_date_4156_, 1);
v_u_4417_ = lean_ctor_get(v_date_4156_, 2);
v_Y_4418_ = lean_ctor_get(v_date_4156_, 3);
v_D_4419_ = lean_ctor_get(v_date_4156_, 4);
v_M_4420_ = lean_ctor_get(v_date_4156_, 5);
v_d_4421_ = lean_ctor_get(v_date_4156_, 7);
v_Q_4422_ = lean_ctor_get(v_date_4156_, 8);
v_q_4423_ = lean_ctor_get(v_date_4156_, 9);
v_w_4424_ = lean_ctor_get(v_date_4156_, 10);
v_W_4425_ = lean_ctor_get(v_date_4156_, 11);
v_E_4426_ = lean_ctor_get(v_date_4156_, 12);
v_e_4427_ = lean_ctor_get(v_date_4156_, 13);
v_c_4428_ = lean_ctor_get(v_date_4156_, 14);
v_F_4429_ = lean_ctor_get(v_date_4156_, 15);
v_a_4430_ = lean_ctor_get(v_date_4156_, 16);
v_b_4431_ = lean_ctor_get(v_date_4156_, 17);
v_B_4432_ = lean_ctor_get(v_date_4156_, 18);
v_h_4433_ = lean_ctor_get(v_date_4156_, 19);
v_K_4434_ = lean_ctor_get(v_date_4156_, 20);
v_k_4435_ = lean_ctor_get(v_date_4156_, 21);
v_H_4436_ = lean_ctor_get(v_date_4156_, 22);
v_m_4437_ = lean_ctor_get(v_date_4156_, 23);
v_s_4438_ = lean_ctor_get(v_date_4156_, 24);
v_S_4439_ = lean_ctor_get(v_date_4156_, 25);
v_A_4440_ = lean_ctor_get(v_date_4156_, 26);
v_n_4441_ = lean_ctor_get(v_date_4156_, 27);
v_N_4442_ = lean_ctor_get(v_date_4156_, 28);
v_V_4443_ = lean_ctor_get(v_date_4156_, 29);
v_z_4444_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_4445_ = lean_ctor_get(v_date_4156_, 31);
v_v_4446_ = lean_ctor_get(v_date_4156_, 32);
v_O_4447_ = lean_ctor_get(v_date_4156_, 33);
v_X_4448_ = lean_ctor_get(v_date_4156_, 34);
v_x_4449_ = lean_ctor_get(v_date_4156_, 35);
v_Z_4450_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_4460_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_4460_ == 0)
{
lean_object* v_unused_4461_; 
v_unused_4461_ = lean_ctor_get(v_date_4156_, 6);
lean_dec(v_unused_4461_);
v___x_4452_ = v_date_4156_;
v_isShared_4453_ = v_isSharedCheck_4460_;
goto v_resetjp_4451_;
}
else
{
lean_inc(v_Z_4450_);
lean_inc(v_x_4449_);
lean_inc(v_X_4448_);
lean_inc(v_O_4447_);
lean_inc(v_v_4446_);
lean_inc(v_zabbrev_4445_);
lean_inc(v_z_4444_);
lean_inc(v_V_4443_);
lean_inc(v_N_4442_);
lean_inc(v_n_4441_);
lean_inc(v_A_4440_);
lean_inc(v_S_4439_);
lean_inc(v_s_4438_);
lean_inc(v_m_4437_);
lean_inc(v_H_4436_);
lean_inc(v_k_4435_);
lean_inc(v_K_4434_);
lean_inc(v_h_4433_);
lean_inc(v_B_4432_);
lean_inc(v_b_4431_);
lean_inc(v_a_4430_);
lean_inc(v_F_4429_);
lean_inc(v_c_4428_);
lean_inc(v_e_4427_);
lean_inc(v_E_4426_);
lean_inc(v_W_4425_);
lean_inc(v_w_4424_);
lean_inc(v_q_4423_);
lean_inc(v_Q_4422_);
lean_inc(v_d_4421_);
lean_inc(v_M_4420_);
lean_inc(v_D_4419_);
lean_inc(v_Y_4418_);
lean_inc(v_u_4417_);
lean_inc(v_y_4416_);
lean_inc(v_G_4415_);
lean_dec(v_date_4156_);
v___x_4452_ = lean_box(0);
v_isShared_4453_ = v_isSharedCheck_4460_;
goto v_resetjp_4451_;
}
v_resetjp_4451_:
{
lean_object* v___x_4455_; 
if (v_isShared_4414_ == 0)
{
lean_ctor_set_tag(v___x_4413_, 1);
lean_ctor_set(v___x_4413_, 0, v_data_4158_);
v___x_4455_ = v___x_4413_;
goto v_reusejp_4454_;
}
else
{
lean_object* v_reuseFailAlloc_4459_; 
v_reuseFailAlloc_4459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4459_, 0, v_data_4158_);
v___x_4455_ = v_reuseFailAlloc_4459_;
goto v_reusejp_4454_;
}
v_reusejp_4454_:
{
lean_object* v___x_4457_; 
if (v_isShared_4453_ == 0)
{
lean_ctor_set(v___x_4452_, 6, v___x_4455_);
v___x_4457_ = v___x_4452_;
goto v_reusejp_4456_;
}
else
{
lean_object* v_reuseFailAlloc_4458_; 
v_reuseFailAlloc_4458_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_4458_, 0, v_G_4415_);
lean_ctor_set(v_reuseFailAlloc_4458_, 1, v_y_4416_);
lean_ctor_set(v_reuseFailAlloc_4458_, 2, v_u_4417_);
lean_ctor_set(v_reuseFailAlloc_4458_, 3, v_Y_4418_);
lean_ctor_set(v_reuseFailAlloc_4458_, 4, v_D_4419_);
lean_ctor_set(v_reuseFailAlloc_4458_, 5, v_M_4420_);
lean_ctor_set(v_reuseFailAlloc_4458_, 6, v___x_4455_);
lean_ctor_set(v_reuseFailAlloc_4458_, 7, v_d_4421_);
lean_ctor_set(v_reuseFailAlloc_4458_, 8, v_Q_4422_);
lean_ctor_set(v_reuseFailAlloc_4458_, 9, v_q_4423_);
lean_ctor_set(v_reuseFailAlloc_4458_, 10, v_w_4424_);
lean_ctor_set(v_reuseFailAlloc_4458_, 11, v_W_4425_);
lean_ctor_set(v_reuseFailAlloc_4458_, 12, v_E_4426_);
lean_ctor_set(v_reuseFailAlloc_4458_, 13, v_e_4427_);
lean_ctor_set(v_reuseFailAlloc_4458_, 14, v_c_4428_);
lean_ctor_set(v_reuseFailAlloc_4458_, 15, v_F_4429_);
lean_ctor_set(v_reuseFailAlloc_4458_, 16, v_a_4430_);
lean_ctor_set(v_reuseFailAlloc_4458_, 17, v_b_4431_);
lean_ctor_set(v_reuseFailAlloc_4458_, 18, v_B_4432_);
lean_ctor_set(v_reuseFailAlloc_4458_, 19, v_h_4433_);
lean_ctor_set(v_reuseFailAlloc_4458_, 20, v_K_4434_);
lean_ctor_set(v_reuseFailAlloc_4458_, 21, v_k_4435_);
lean_ctor_set(v_reuseFailAlloc_4458_, 22, v_H_4436_);
lean_ctor_set(v_reuseFailAlloc_4458_, 23, v_m_4437_);
lean_ctor_set(v_reuseFailAlloc_4458_, 24, v_s_4438_);
lean_ctor_set(v_reuseFailAlloc_4458_, 25, v_S_4439_);
lean_ctor_set(v_reuseFailAlloc_4458_, 26, v_A_4440_);
lean_ctor_set(v_reuseFailAlloc_4458_, 27, v_n_4441_);
lean_ctor_set(v_reuseFailAlloc_4458_, 28, v_N_4442_);
lean_ctor_set(v_reuseFailAlloc_4458_, 29, v_V_4443_);
lean_ctor_set(v_reuseFailAlloc_4458_, 30, v_z_4444_);
lean_ctor_set(v_reuseFailAlloc_4458_, 31, v_zabbrev_4445_);
lean_ctor_set(v_reuseFailAlloc_4458_, 32, v_v_4446_);
lean_ctor_set(v_reuseFailAlloc_4458_, 33, v_O_4447_);
lean_ctor_set(v_reuseFailAlloc_4458_, 34, v_X_4448_);
lean_ctor_set(v_reuseFailAlloc_4458_, 35, v_x_4449_);
lean_ctor_set(v_reuseFailAlloc_4458_, 36, v_Z_4450_);
v___x_4457_ = v_reuseFailAlloc_4458_;
goto v_reusejp_4456_;
}
v_reusejp_4456_:
{
return v___x_4457_;
}
}
}
}
}
case 6:
{
lean_object* v___x_4465_; uint8_t v_isShared_4466_; uint8_t v_isSharedCheck_4514_; 
v_isSharedCheck_4514_ = !lean_is_exclusive(v_modifier_4157_);
if (v_isSharedCheck_4514_ == 0)
{
lean_object* v_unused_4515_; 
v_unused_4515_ = lean_ctor_get(v_modifier_4157_, 0);
lean_dec(v_unused_4515_);
v___x_4465_ = v_modifier_4157_;
v_isShared_4466_ = v_isSharedCheck_4514_;
goto v_resetjp_4464_;
}
else
{
lean_dec(v_modifier_4157_);
v___x_4465_ = lean_box(0);
v_isShared_4466_ = v_isSharedCheck_4514_;
goto v_resetjp_4464_;
}
v_resetjp_4464_:
{
lean_object* v_G_4467_; lean_object* v_y_4468_; lean_object* v_u_4469_; lean_object* v_Y_4470_; lean_object* v_D_4471_; lean_object* v_M_4472_; lean_object* v_L_4473_; lean_object* v_Q_4474_; lean_object* v_q_4475_; lean_object* v_w_4476_; lean_object* v_W_4477_; lean_object* v_E_4478_; lean_object* v_e_4479_; lean_object* v_c_4480_; lean_object* v_F_4481_; lean_object* v_a_4482_; lean_object* v_b_4483_; lean_object* v_B_4484_; lean_object* v_h_4485_; lean_object* v_K_4486_; lean_object* v_k_4487_; lean_object* v_H_4488_; lean_object* v_m_4489_; lean_object* v_s_4490_; lean_object* v_S_4491_; lean_object* v_A_4492_; lean_object* v_n_4493_; lean_object* v_N_4494_; lean_object* v_V_4495_; lean_object* v_z_4496_; lean_object* v_zabbrev_4497_; lean_object* v_v_4498_; lean_object* v_O_4499_; lean_object* v_X_4500_; lean_object* v_x_4501_; lean_object* v_Z_4502_; lean_object* v___x_4504_; uint8_t v_isShared_4505_; uint8_t v_isSharedCheck_4512_; 
v_G_4467_ = lean_ctor_get(v_date_4156_, 0);
v_y_4468_ = lean_ctor_get(v_date_4156_, 1);
v_u_4469_ = lean_ctor_get(v_date_4156_, 2);
v_Y_4470_ = lean_ctor_get(v_date_4156_, 3);
v_D_4471_ = lean_ctor_get(v_date_4156_, 4);
v_M_4472_ = lean_ctor_get(v_date_4156_, 5);
v_L_4473_ = lean_ctor_get(v_date_4156_, 6);
v_Q_4474_ = lean_ctor_get(v_date_4156_, 8);
v_q_4475_ = lean_ctor_get(v_date_4156_, 9);
v_w_4476_ = lean_ctor_get(v_date_4156_, 10);
v_W_4477_ = lean_ctor_get(v_date_4156_, 11);
v_E_4478_ = lean_ctor_get(v_date_4156_, 12);
v_e_4479_ = lean_ctor_get(v_date_4156_, 13);
v_c_4480_ = lean_ctor_get(v_date_4156_, 14);
v_F_4481_ = lean_ctor_get(v_date_4156_, 15);
v_a_4482_ = lean_ctor_get(v_date_4156_, 16);
v_b_4483_ = lean_ctor_get(v_date_4156_, 17);
v_B_4484_ = lean_ctor_get(v_date_4156_, 18);
v_h_4485_ = lean_ctor_get(v_date_4156_, 19);
v_K_4486_ = lean_ctor_get(v_date_4156_, 20);
v_k_4487_ = lean_ctor_get(v_date_4156_, 21);
v_H_4488_ = lean_ctor_get(v_date_4156_, 22);
v_m_4489_ = lean_ctor_get(v_date_4156_, 23);
v_s_4490_ = lean_ctor_get(v_date_4156_, 24);
v_S_4491_ = lean_ctor_get(v_date_4156_, 25);
v_A_4492_ = lean_ctor_get(v_date_4156_, 26);
v_n_4493_ = lean_ctor_get(v_date_4156_, 27);
v_N_4494_ = lean_ctor_get(v_date_4156_, 28);
v_V_4495_ = lean_ctor_get(v_date_4156_, 29);
v_z_4496_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_4497_ = lean_ctor_get(v_date_4156_, 31);
v_v_4498_ = lean_ctor_get(v_date_4156_, 32);
v_O_4499_ = lean_ctor_get(v_date_4156_, 33);
v_X_4500_ = lean_ctor_get(v_date_4156_, 34);
v_x_4501_ = lean_ctor_get(v_date_4156_, 35);
v_Z_4502_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_4512_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_4512_ == 0)
{
lean_object* v_unused_4513_; 
v_unused_4513_ = lean_ctor_get(v_date_4156_, 7);
lean_dec(v_unused_4513_);
v___x_4504_ = v_date_4156_;
v_isShared_4505_ = v_isSharedCheck_4512_;
goto v_resetjp_4503_;
}
else
{
lean_inc(v_Z_4502_);
lean_inc(v_x_4501_);
lean_inc(v_X_4500_);
lean_inc(v_O_4499_);
lean_inc(v_v_4498_);
lean_inc(v_zabbrev_4497_);
lean_inc(v_z_4496_);
lean_inc(v_V_4495_);
lean_inc(v_N_4494_);
lean_inc(v_n_4493_);
lean_inc(v_A_4492_);
lean_inc(v_S_4491_);
lean_inc(v_s_4490_);
lean_inc(v_m_4489_);
lean_inc(v_H_4488_);
lean_inc(v_k_4487_);
lean_inc(v_K_4486_);
lean_inc(v_h_4485_);
lean_inc(v_B_4484_);
lean_inc(v_b_4483_);
lean_inc(v_a_4482_);
lean_inc(v_F_4481_);
lean_inc(v_c_4480_);
lean_inc(v_e_4479_);
lean_inc(v_E_4478_);
lean_inc(v_W_4477_);
lean_inc(v_w_4476_);
lean_inc(v_q_4475_);
lean_inc(v_Q_4474_);
lean_inc(v_L_4473_);
lean_inc(v_M_4472_);
lean_inc(v_D_4471_);
lean_inc(v_Y_4470_);
lean_inc(v_u_4469_);
lean_inc(v_y_4468_);
lean_inc(v_G_4467_);
lean_dec(v_date_4156_);
v___x_4504_ = lean_box(0);
v_isShared_4505_ = v_isSharedCheck_4512_;
goto v_resetjp_4503_;
}
v_resetjp_4503_:
{
lean_object* v___x_4507_; 
if (v_isShared_4466_ == 0)
{
lean_ctor_set_tag(v___x_4465_, 1);
lean_ctor_set(v___x_4465_, 0, v_data_4158_);
v___x_4507_ = v___x_4465_;
goto v_reusejp_4506_;
}
else
{
lean_object* v_reuseFailAlloc_4511_; 
v_reuseFailAlloc_4511_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4511_, 0, v_data_4158_);
v___x_4507_ = v_reuseFailAlloc_4511_;
goto v_reusejp_4506_;
}
v_reusejp_4506_:
{
lean_object* v___x_4509_; 
if (v_isShared_4505_ == 0)
{
lean_ctor_set(v___x_4504_, 7, v___x_4507_);
v___x_4509_ = v___x_4504_;
goto v_reusejp_4508_;
}
else
{
lean_object* v_reuseFailAlloc_4510_; 
v_reuseFailAlloc_4510_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_4510_, 0, v_G_4467_);
lean_ctor_set(v_reuseFailAlloc_4510_, 1, v_y_4468_);
lean_ctor_set(v_reuseFailAlloc_4510_, 2, v_u_4469_);
lean_ctor_set(v_reuseFailAlloc_4510_, 3, v_Y_4470_);
lean_ctor_set(v_reuseFailAlloc_4510_, 4, v_D_4471_);
lean_ctor_set(v_reuseFailAlloc_4510_, 5, v_M_4472_);
lean_ctor_set(v_reuseFailAlloc_4510_, 6, v_L_4473_);
lean_ctor_set(v_reuseFailAlloc_4510_, 7, v___x_4507_);
lean_ctor_set(v_reuseFailAlloc_4510_, 8, v_Q_4474_);
lean_ctor_set(v_reuseFailAlloc_4510_, 9, v_q_4475_);
lean_ctor_set(v_reuseFailAlloc_4510_, 10, v_w_4476_);
lean_ctor_set(v_reuseFailAlloc_4510_, 11, v_W_4477_);
lean_ctor_set(v_reuseFailAlloc_4510_, 12, v_E_4478_);
lean_ctor_set(v_reuseFailAlloc_4510_, 13, v_e_4479_);
lean_ctor_set(v_reuseFailAlloc_4510_, 14, v_c_4480_);
lean_ctor_set(v_reuseFailAlloc_4510_, 15, v_F_4481_);
lean_ctor_set(v_reuseFailAlloc_4510_, 16, v_a_4482_);
lean_ctor_set(v_reuseFailAlloc_4510_, 17, v_b_4483_);
lean_ctor_set(v_reuseFailAlloc_4510_, 18, v_B_4484_);
lean_ctor_set(v_reuseFailAlloc_4510_, 19, v_h_4485_);
lean_ctor_set(v_reuseFailAlloc_4510_, 20, v_K_4486_);
lean_ctor_set(v_reuseFailAlloc_4510_, 21, v_k_4487_);
lean_ctor_set(v_reuseFailAlloc_4510_, 22, v_H_4488_);
lean_ctor_set(v_reuseFailAlloc_4510_, 23, v_m_4489_);
lean_ctor_set(v_reuseFailAlloc_4510_, 24, v_s_4490_);
lean_ctor_set(v_reuseFailAlloc_4510_, 25, v_S_4491_);
lean_ctor_set(v_reuseFailAlloc_4510_, 26, v_A_4492_);
lean_ctor_set(v_reuseFailAlloc_4510_, 27, v_n_4493_);
lean_ctor_set(v_reuseFailAlloc_4510_, 28, v_N_4494_);
lean_ctor_set(v_reuseFailAlloc_4510_, 29, v_V_4495_);
lean_ctor_set(v_reuseFailAlloc_4510_, 30, v_z_4496_);
lean_ctor_set(v_reuseFailAlloc_4510_, 31, v_zabbrev_4497_);
lean_ctor_set(v_reuseFailAlloc_4510_, 32, v_v_4498_);
lean_ctor_set(v_reuseFailAlloc_4510_, 33, v_O_4499_);
lean_ctor_set(v_reuseFailAlloc_4510_, 34, v_X_4500_);
lean_ctor_set(v_reuseFailAlloc_4510_, 35, v_x_4501_);
lean_ctor_set(v_reuseFailAlloc_4510_, 36, v_Z_4502_);
v___x_4509_ = v_reuseFailAlloc_4510_;
goto v_reusejp_4508_;
}
v_reusejp_4508_:
{
return v___x_4509_;
}
}
}
}
}
case 7:
{
lean_object* v___x_4517_; uint8_t v_isShared_4518_; uint8_t v_isSharedCheck_4566_; 
v_isSharedCheck_4566_ = !lean_is_exclusive(v_modifier_4157_);
if (v_isSharedCheck_4566_ == 0)
{
lean_object* v_unused_4567_; 
v_unused_4567_ = lean_ctor_get(v_modifier_4157_, 0);
lean_dec(v_unused_4567_);
v___x_4517_ = v_modifier_4157_;
v_isShared_4518_ = v_isSharedCheck_4566_;
goto v_resetjp_4516_;
}
else
{
lean_dec(v_modifier_4157_);
v___x_4517_ = lean_box(0);
v_isShared_4518_ = v_isSharedCheck_4566_;
goto v_resetjp_4516_;
}
v_resetjp_4516_:
{
lean_object* v_G_4519_; lean_object* v_y_4520_; lean_object* v_u_4521_; lean_object* v_Y_4522_; lean_object* v_D_4523_; lean_object* v_M_4524_; lean_object* v_L_4525_; lean_object* v_d_4526_; lean_object* v_q_4527_; lean_object* v_w_4528_; lean_object* v_W_4529_; lean_object* v_E_4530_; lean_object* v_e_4531_; lean_object* v_c_4532_; lean_object* v_F_4533_; lean_object* v_a_4534_; lean_object* v_b_4535_; lean_object* v_B_4536_; lean_object* v_h_4537_; lean_object* v_K_4538_; lean_object* v_k_4539_; lean_object* v_H_4540_; lean_object* v_m_4541_; lean_object* v_s_4542_; lean_object* v_S_4543_; lean_object* v_A_4544_; lean_object* v_n_4545_; lean_object* v_N_4546_; lean_object* v_V_4547_; lean_object* v_z_4548_; lean_object* v_zabbrev_4549_; lean_object* v_v_4550_; lean_object* v_O_4551_; lean_object* v_X_4552_; lean_object* v_x_4553_; lean_object* v_Z_4554_; lean_object* v___x_4556_; uint8_t v_isShared_4557_; uint8_t v_isSharedCheck_4564_; 
v_G_4519_ = lean_ctor_get(v_date_4156_, 0);
v_y_4520_ = lean_ctor_get(v_date_4156_, 1);
v_u_4521_ = lean_ctor_get(v_date_4156_, 2);
v_Y_4522_ = lean_ctor_get(v_date_4156_, 3);
v_D_4523_ = lean_ctor_get(v_date_4156_, 4);
v_M_4524_ = lean_ctor_get(v_date_4156_, 5);
v_L_4525_ = lean_ctor_get(v_date_4156_, 6);
v_d_4526_ = lean_ctor_get(v_date_4156_, 7);
v_q_4527_ = lean_ctor_get(v_date_4156_, 9);
v_w_4528_ = lean_ctor_get(v_date_4156_, 10);
v_W_4529_ = lean_ctor_get(v_date_4156_, 11);
v_E_4530_ = lean_ctor_get(v_date_4156_, 12);
v_e_4531_ = lean_ctor_get(v_date_4156_, 13);
v_c_4532_ = lean_ctor_get(v_date_4156_, 14);
v_F_4533_ = lean_ctor_get(v_date_4156_, 15);
v_a_4534_ = lean_ctor_get(v_date_4156_, 16);
v_b_4535_ = lean_ctor_get(v_date_4156_, 17);
v_B_4536_ = lean_ctor_get(v_date_4156_, 18);
v_h_4537_ = lean_ctor_get(v_date_4156_, 19);
v_K_4538_ = lean_ctor_get(v_date_4156_, 20);
v_k_4539_ = lean_ctor_get(v_date_4156_, 21);
v_H_4540_ = lean_ctor_get(v_date_4156_, 22);
v_m_4541_ = lean_ctor_get(v_date_4156_, 23);
v_s_4542_ = lean_ctor_get(v_date_4156_, 24);
v_S_4543_ = lean_ctor_get(v_date_4156_, 25);
v_A_4544_ = lean_ctor_get(v_date_4156_, 26);
v_n_4545_ = lean_ctor_get(v_date_4156_, 27);
v_N_4546_ = lean_ctor_get(v_date_4156_, 28);
v_V_4547_ = lean_ctor_get(v_date_4156_, 29);
v_z_4548_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_4549_ = lean_ctor_get(v_date_4156_, 31);
v_v_4550_ = lean_ctor_get(v_date_4156_, 32);
v_O_4551_ = lean_ctor_get(v_date_4156_, 33);
v_X_4552_ = lean_ctor_get(v_date_4156_, 34);
v_x_4553_ = lean_ctor_get(v_date_4156_, 35);
v_Z_4554_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_4564_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_4564_ == 0)
{
lean_object* v_unused_4565_; 
v_unused_4565_ = lean_ctor_get(v_date_4156_, 8);
lean_dec(v_unused_4565_);
v___x_4556_ = v_date_4156_;
v_isShared_4557_ = v_isSharedCheck_4564_;
goto v_resetjp_4555_;
}
else
{
lean_inc(v_Z_4554_);
lean_inc(v_x_4553_);
lean_inc(v_X_4552_);
lean_inc(v_O_4551_);
lean_inc(v_v_4550_);
lean_inc(v_zabbrev_4549_);
lean_inc(v_z_4548_);
lean_inc(v_V_4547_);
lean_inc(v_N_4546_);
lean_inc(v_n_4545_);
lean_inc(v_A_4544_);
lean_inc(v_S_4543_);
lean_inc(v_s_4542_);
lean_inc(v_m_4541_);
lean_inc(v_H_4540_);
lean_inc(v_k_4539_);
lean_inc(v_K_4538_);
lean_inc(v_h_4537_);
lean_inc(v_B_4536_);
lean_inc(v_b_4535_);
lean_inc(v_a_4534_);
lean_inc(v_F_4533_);
lean_inc(v_c_4532_);
lean_inc(v_e_4531_);
lean_inc(v_E_4530_);
lean_inc(v_W_4529_);
lean_inc(v_w_4528_);
lean_inc(v_q_4527_);
lean_inc(v_d_4526_);
lean_inc(v_L_4525_);
lean_inc(v_M_4524_);
lean_inc(v_D_4523_);
lean_inc(v_Y_4522_);
lean_inc(v_u_4521_);
lean_inc(v_y_4520_);
lean_inc(v_G_4519_);
lean_dec(v_date_4156_);
v___x_4556_ = lean_box(0);
v_isShared_4557_ = v_isSharedCheck_4564_;
goto v_resetjp_4555_;
}
v_resetjp_4555_:
{
lean_object* v___x_4559_; 
if (v_isShared_4518_ == 0)
{
lean_ctor_set_tag(v___x_4517_, 1);
lean_ctor_set(v___x_4517_, 0, v_data_4158_);
v___x_4559_ = v___x_4517_;
goto v_reusejp_4558_;
}
else
{
lean_object* v_reuseFailAlloc_4563_; 
v_reuseFailAlloc_4563_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4563_, 0, v_data_4158_);
v___x_4559_ = v_reuseFailAlloc_4563_;
goto v_reusejp_4558_;
}
v_reusejp_4558_:
{
lean_object* v___x_4561_; 
if (v_isShared_4557_ == 0)
{
lean_ctor_set(v___x_4556_, 8, v___x_4559_);
v___x_4561_ = v___x_4556_;
goto v_reusejp_4560_;
}
else
{
lean_object* v_reuseFailAlloc_4562_; 
v_reuseFailAlloc_4562_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_4562_, 0, v_G_4519_);
lean_ctor_set(v_reuseFailAlloc_4562_, 1, v_y_4520_);
lean_ctor_set(v_reuseFailAlloc_4562_, 2, v_u_4521_);
lean_ctor_set(v_reuseFailAlloc_4562_, 3, v_Y_4522_);
lean_ctor_set(v_reuseFailAlloc_4562_, 4, v_D_4523_);
lean_ctor_set(v_reuseFailAlloc_4562_, 5, v_M_4524_);
lean_ctor_set(v_reuseFailAlloc_4562_, 6, v_L_4525_);
lean_ctor_set(v_reuseFailAlloc_4562_, 7, v_d_4526_);
lean_ctor_set(v_reuseFailAlloc_4562_, 8, v___x_4559_);
lean_ctor_set(v_reuseFailAlloc_4562_, 9, v_q_4527_);
lean_ctor_set(v_reuseFailAlloc_4562_, 10, v_w_4528_);
lean_ctor_set(v_reuseFailAlloc_4562_, 11, v_W_4529_);
lean_ctor_set(v_reuseFailAlloc_4562_, 12, v_E_4530_);
lean_ctor_set(v_reuseFailAlloc_4562_, 13, v_e_4531_);
lean_ctor_set(v_reuseFailAlloc_4562_, 14, v_c_4532_);
lean_ctor_set(v_reuseFailAlloc_4562_, 15, v_F_4533_);
lean_ctor_set(v_reuseFailAlloc_4562_, 16, v_a_4534_);
lean_ctor_set(v_reuseFailAlloc_4562_, 17, v_b_4535_);
lean_ctor_set(v_reuseFailAlloc_4562_, 18, v_B_4536_);
lean_ctor_set(v_reuseFailAlloc_4562_, 19, v_h_4537_);
lean_ctor_set(v_reuseFailAlloc_4562_, 20, v_K_4538_);
lean_ctor_set(v_reuseFailAlloc_4562_, 21, v_k_4539_);
lean_ctor_set(v_reuseFailAlloc_4562_, 22, v_H_4540_);
lean_ctor_set(v_reuseFailAlloc_4562_, 23, v_m_4541_);
lean_ctor_set(v_reuseFailAlloc_4562_, 24, v_s_4542_);
lean_ctor_set(v_reuseFailAlloc_4562_, 25, v_S_4543_);
lean_ctor_set(v_reuseFailAlloc_4562_, 26, v_A_4544_);
lean_ctor_set(v_reuseFailAlloc_4562_, 27, v_n_4545_);
lean_ctor_set(v_reuseFailAlloc_4562_, 28, v_N_4546_);
lean_ctor_set(v_reuseFailAlloc_4562_, 29, v_V_4547_);
lean_ctor_set(v_reuseFailAlloc_4562_, 30, v_z_4548_);
lean_ctor_set(v_reuseFailAlloc_4562_, 31, v_zabbrev_4549_);
lean_ctor_set(v_reuseFailAlloc_4562_, 32, v_v_4550_);
lean_ctor_set(v_reuseFailAlloc_4562_, 33, v_O_4551_);
lean_ctor_set(v_reuseFailAlloc_4562_, 34, v_X_4552_);
lean_ctor_set(v_reuseFailAlloc_4562_, 35, v_x_4553_);
lean_ctor_set(v_reuseFailAlloc_4562_, 36, v_Z_4554_);
v___x_4561_ = v_reuseFailAlloc_4562_;
goto v_reusejp_4560_;
}
v_reusejp_4560_:
{
return v___x_4561_;
}
}
}
}
}
case 8:
{
lean_object* v___x_4569_; uint8_t v_isShared_4570_; uint8_t v_isSharedCheck_4618_; 
v_isSharedCheck_4618_ = !lean_is_exclusive(v_modifier_4157_);
if (v_isSharedCheck_4618_ == 0)
{
lean_object* v_unused_4619_; 
v_unused_4619_ = lean_ctor_get(v_modifier_4157_, 0);
lean_dec(v_unused_4619_);
v___x_4569_ = v_modifier_4157_;
v_isShared_4570_ = v_isSharedCheck_4618_;
goto v_resetjp_4568_;
}
else
{
lean_dec(v_modifier_4157_);
v___x_4569_ = lean_box(0);
v_isShared_4570_ = v_isSharedCheck_4618_;
goto v_resetjp_4568_;
}
v_resetjp_4568_:
{
lean_object* v_G_4571_; lean_object* v_y_4572_; lean_object* v_u_4573_; lean_object* v_Y_4574_; lean_object* v_D_4575_; lean_object* v_M_4576_; lean_object* v_L_4577_; lean_object* v_d_4578_; lean_object* v_Q_4579_; lean_object* v_w_4580_; lean_object* v_W_4581_; lean_object* v_E_4582_; lean_object* v_e_4583_; lean_object* v_c_4584_; lean_object* v_F_4585_; lean_object* v_a_4586_; lean_object* v_b_4587_; lean_object* v_B_4588_; lean_object* v_h_4589_; lean_object* v_K_4590_; lean_object* v_k_4591_; lean_object* v_H_4592_; lean_object* v_m_4593_; lean_object* v_s_4594_; lean_object* v_S_4595_; lean_object* v_A_4596_; lean_object* v_n_4597_; lean_object* v_N_4598_; lean_object* v_V_4599_; lean_object* v_z_4600_; lean_object* v_zabbrev_4601_; lean_object* v_v_4602_; lean_object* v_O_4603_; lean_object* v_X_4604_; lean_object* v_x_4605_; lean_object* v_Z_4606_; lean_object* v___x_4608_; uint8_t v_isShared_4609_; uint8_t v_isSharedCheck_4616_; 
v_G_4571_ = lean_ctor_get(v_date_4156_, 0);
v_y_4572_ = lean_ctor_get(v_date_4156_, 1);
v_u_4573_ = lean_ctor_get(v_date_4156_, 2);
v_Y_4574_ = lean_ctor_get(v_date_4156_, 3);
v_D_4575_ = lean_ctor_get(v_date_4156_, 4);
v_M_4576_ = lean_ctor_get(v_date_4156_, 5);
v_L_4577_ = lean_ctor_get(v_date_4156_, 6);
v_d_4578_ = lean_ctor_get(v_date_4156_, 7);
v_Q_4579_ = lean_ctor_get(v_date_4156_, 8);
v_w_4580_ = lean_ctor_get(v_date_4156_, 10);
v_W_4581_ = lean_ctor_get(v_date_4156_, 11);
v_E_4582_ = lean_ctor_get(v_date_4156_, 12);
v_e_4583_ = lean_ctor_get(v_date_4156_, 13);
v_c_4584_ = lean_ctor_get(v_date_4156_, 14);
v_F_4585_ = lean_ctor_get(v_date_4156_, 15);
v_a_4586_ = lean_ctor_get(v_date_4156_, 16);
v_b_4587_ = lean_ctor_get(v_date_4156_, 17);
v_B_4588_ = lean_ctor_get(v_date_4156_, 18);
v_h_4589_ = lean_ctor_get(v_date_4156_, 19);
v_K_4590_ = lean_ctor_get(v_date_4156_, 20);
v_k_4591_ = lean_ctor_get(v_date_4156_, 21);
v_H_4592_ = lean_ctor_get(v_date_4156_, 22);
v_m_4593_ = lean_ctor_get(v_date_4156_, 23);
v_s_4594_ = lean_ctor_get(v_date_4156_, 24);
v_S_4595_ = lean_ctor_get(v_date_4156_, 25);
v_A_4596_ = lean_ctor_get(v_date_4156_, 26);
v_n_4597_ = lean_ctor_get(v_date_4156_, 27);
v_N_4598_ = lean_ctor_get(v_date_4156_, 28);
v_V_4599_ = lean_ctor_get(v_date_4156_, 29);
v_z_4600_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_4601_ = lean_ctor_get(v_date_4156_, 31);
v_v_4602_ = lean_ctor_get(v_date_4156_, 32);
v_O_4603_ = lean_ctor_get(v_date_4156_, 33);
v_X_4604_ = lean_ctor_get(v_date_4156_, 34);
v_x_4605_ = lean_ctor_get(v_date_4156_, 35);
v_Z_4606_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_4616_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_4616_ == 0)
{
lean_object* v_unused_4617_; 
v_unused_4617_ = lean_ctor_get(v_date_4156_, 9);
lean_dec(v_unused_4617_);
v___x_4608_ = v_date_4156_;
v_isShared_4609_ = v_isSharedCheck_4616_;
goto v_resetjp_4607_;
}
else
{
lean_inc(v_Z_4606_);
lean_inc(v_x_4605_);
lean_inc(v_X_4604_);
lean_inc(v_O_4603_);
lean_inc(v_v_4602_);
lean_inc(v_zabbrev_4601_);
lean_inc(v_z_4600_);
lean_inc(v_V_4599_);
lean_inc(v_N_4598_);
lean_inc(v_n_4597_);
lean_inc(v_A_4596_);
lean_inc(v_S_4595_);
lean_inc(v_s_4594_);
lean_inc(v_m_4593_);
lean_inc(v_H_4592_);
lean_inc(v_k_4591_);
lean_inc(v_K_4590_);
lean_inc(v_h_4589_);
lean_inc(v_B_4588_);
lean_inc(v_b_4587_);
lean_inc(v_a_4586_);
lean_inc(v_F_4585_);
lean_inc(v_c_4584_);
lean_inc(v_e_4583_);
lean_inc(v_E_4582_);
lean_inc(v_W_4581_);
lean_inc(v_w_4580_);
lean_inc(v_Q_4579_);
lean_inc(v_d_4578_);
lean_inc(v_L_4577_);
lean_inc(v_M_4576_);
lean_inc(v_D_4575_);
lean_inc(v_Y_4574_);
lean_inc(v_u_4573_);
lean_inc(v_y_4572_);
lean_inc(v_G_4571_);
lean_dec(v_date_4156_);
v___x_4608_ = lean_box(0);
v_isShared_4609_ = v_isSharedCheck_4616_;
goto v_resetjp_4607_;
}
v_resetjp_4607_:
{
lean_object* v___x_4611_; 
if (v_isShared_4570_ == 0)
{
lean_ctor_set_tag(v___x_4569_, 1);
lean_ctor_set(v___x_4569_, 0, v_data_4158_);
v___x_4611_ = v___x_4569_;
goto v_reusejp_4610_;
}
else
{
lean_object* v_reuseFailAlloc_4615_; 
v_reuseFailAlloc_4615_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4615_, 0, v_data_4158_);
v___x_4611_ = v_reuseFailAlloc_4615_;
goto v_reusejp_4610_;
}
v_reusejp_4610_:
{
lean_object* v___x_4613_; 
if (v_isShared_4609_ == 0)
{
lean_ctor_set(v___x_4608_, 9, v___x_4611_);
v___x_4613_ = v___x_4608_;
goto v_reusejp_4612_;
}
else
{
lean_object* v_reuseFailAlloc_4614_; 
v_reuseFailAlloc_4614_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_4614_, 0, v_G_4571_);
lean_ctor_set(v_reuseFailAlloc_4614_, 1, v_y_4572_);
lean_ctor_set(v_reuseFailAlloc_4614_, 2, v_u_4573_);
lean_ctor_set(v_reuseFailAlloc_4614_, 3, v_Y_4574_);
lean_ctor_set(v_reuseFailAlloc_4614_, 4, v_D_4575_);
lean_ctor_set(v_reuseFailAlloc_4614_, 5, v_M_4576_);
lean_ctor_set(v_reuseFailAlloc_4614_, 6, v_L_4577_);
lean_ctor_set(v_reuseFailAlloc_4614_, 7, v_d_4578_);
lean_ctor_set(v_reuseFailAlloc_4614_, 8, v_Q_4579_);
lean_ctor_set(v_reuseFailAlloc_4614_, 9, v___x_4611_);
lean_ctor_set(v_reuseFailAlloc_4614_, 10, v_w_4580_);
lean_ctor_set(v_reuseFailAlloc_4614_, 11, v_W_4581_);
lean_ctor_set(v_reuseFailAlloc_4614_, 12, v_E_4582_);
lean_ctor_set(v_reuseFailAlloc_4614_, 13, v_e_4583_);
lean_ctor_set(v_reuseFailAlloc_4614_, 14, v_c_4584_);
lean_ctor_set(v_reuseFailAlloc_4614_, 15, v_F_4585_);
lean_ctor_set(v_reuseFailAlloc_4614_, 16, v_a_4586_);
lean_ctor_set(v_reuseFailAlloc_4614_, 17, v_b_4587_);
lean_ctor_set(v_reuseFailAlloc_4614_, 18, v_B_4588_);
lean_ctor_set(v_reuseFailAlloc_4614_, 19, v_h_4589_);
lean_ctor_set(v_reuseFailAlloc_4614_, 20, v_K_4590_);
lean_ctor_set(v_reuseFailAlloc_4614_, 21, v_k_4591_);
lean_ctor_set(v_reuseFailAlloc_4614_, 22, v_H_4592_);
lean_ctor_set(v_reuseFailAlloc_4614_, 23, v_m_4593_);
lean_ctor_set(v_reuseFailAlloc_4614_, 24, v_s_4594_);
lean_ctor_set(v_reuseFailAlloc_4614_, 25, v_S_4595_);
lean_ctor_set(v_reuseFailAlloc_4614_, 26, v_A_4596_);
lean_ctor_set(v_reuseFailAlloc_4614_, 27, v_n_4597_);
lean_ctor_set(v_reuseFailAlloc_4614_, 28, v_N_4598_);
lean_ctor_set(v_reuseFailAlloc_4614_, 29, v_V_4599_);
lean_ctor_set(v_reuseFailAlloc_4614_, 30, v_z_4600_);
lean_ctor_set(v_reuseFailAlloc_4614_, 31, v_zabbrev_4601_);
lean_ctor_set(v_reuseFailAlloc_4614_, 32, v_v_4602_);
lean_ctor_set(v_reuseFailAlloc_4614_, 33, v_O_4603_);
lean_ctor_set(v_reuseFailAlloc_4614_, 34, v_X_4604_);
lean_ctor_set(v_reuseFailAlloc_4614_, 35, v_x_4605_);
lean_ctor_set(v_reuseFailAlloc_4614_, 36, v_Z_4606_);
v___x_4613_ = v_reuseFailAlloc_4614_;
goto v_reusejp_4612_;
}
v_reusejp_4612_:
{
return v___x_4613_;
}
}
}
}
}
case 9:
{
lean_object* v___x_4621_; uint8_t v_isShared_4622_; uint8_t v_isSharedCheck_4670_; 
v_isSharedCheck_4670_ = !lean_is_exclusive(v_modifier_4157_);
if (v_isSharedCheck_4670_ == 0)
{
lean_object* v_unused_4671_; 
v_unused_4671_ = lean_ctor_get(v_modifier_4157_, 0);
lean_dec(v_unused_4671_);
v___x_4621_ = v_modifier_4157_;
v_isShared_4622_ = v_isSharedCheck_4670_;
goto v_resetjp_4620_;
}
else
{
lean_dec(v_modifier_4157_);
v___x_4621_ = lean_box(0);
v_isShared_4622_ = v_isSharedCheck_4670_;
goto v_resetjp_4620_;
}
v_resetjp_4620_:
{
lean_object* v_G_4623_; lean_object* v_y_4624_; lean_object* v_u_4625_; lean_object* v_D_4626_; lean_object* v_M_4627_; lean_object* v_L_4628_; lean_object* v_d_4629_; lean_object* v_Q_4630_; lean_object* v_q_4631_; lean_object* v_w_4632_; lean_object* v_W_4633_; lean_object* v_E_4634_; lean_object* v_e_4635_; lean_object* v_c_4636_; lean_object* v_F_4637_; lean_object* v_a_4638_; lean_object* v_b_4639_; lean_object* v_B_4640_; lean_object* v_h_4641_; lean_object* v_K_4642_; lean_object* v_k_4643_; lean_object* v_H_4644_; lean_object* v_m_4645_; lean_object* v_s_4646_; lean_object* v_S_4647_; lean_object* v_A_4648_; lean_object* v_n_4649_; lean_object* v_N_4650_; lean_object* v_V_4651_; lean_object* v_z_4652_; lean_object* v_zabbrev_4653_; lean_object* v_v_4654_; lean_object* v_O_4655_; lean_object* v_X_4656_; lean_object* v_x_4657_; lean_object* v_Z_4658_; lean_object* v___x_4660_; uint8_t v_isShared_4661_; uint8_t v_isSharedCheck_4668_; 
v_G_4623_ = lean_ctor_get(v_date_4156_, 0);
v_y_4624_ = lean_ctor_get(v_date_4156_, 1);
v_u_4625_ = lean_ctor_get(v_date_4156_, 2);
v_D_4626_ = lean_ctor_get(v_date_4156_, 4);
v_M_4627_ = lean_ctor_get(v_date_4156_, 5);
v_L_4628_ = lean_ctor_get(v_date_4156_, 6);
v_d_4629_ = lean_ctor_get(v_date_4156_, 7);
v_Q_4630_ = lean_ctor_get(v_date_4156_, 8);
v_q_4631_ = lean_ctor_get(v_date_4156_, 9);
v_w_4632_ = lean_ctor_get(v_date_4156_, 10);
v_W_4633_ = lean_ctor_get(v_date_4156_, 11);
v_E_4634_ = lean_ctor_get(v_date_4156_, 12);
v_e_4635_ = lean_ctor_get(v_date_4156_, 13);
v_c_4636_ = lean_ctor_get(v_date_4156_, 14);
v_F_4637_ = lean_ctor_get(v_date_4156_, 15);
v_a_4638_ = lean_ctor_get(v_date_4156_, 16);
v_b_4639_ = lean_ctor_get(v_date_4156_, 17);
v_B_4640_ = lean_ctor_get(v_date_4156_, 18);
v_h_4641_ = lean_ctor_get(v_date_4156_, 19);
v_K_4642_ = lean_ctor_get(v_date_4156_, 20);
v_k_4643_ = lean_ctor_get(v_date_4156_, 21);
v_H_4644_ = lean_ctor_get(v_date_4156_, 22);
v_m_4645_ = lean_ctor_get(v_date_4156_, 23);
v_s_4646_ = lean_ctor_get(v_date_4156_, 24);
v_S_4647_ = lean_ctor_get(v_date_4156_, 25);
v_A_4648_ = lean_ctor_get(v_date_4156_, 26);
v_n_4649_ = lean_ctor_get(v_date_4156_, 27);
v_N_4650_ = lean_ctor_get(v_date_4156_, 28);
v_V_4651_ = lean_ctor_get(v_date_4156_, 29);
v_z_4652_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_4653_ = lean_ctor_get(v_date_4156_, 31);
v_v_4654_ = lean_ctor_get(v_date_4156_, 32);
v_O_4655_ = lean_ctor_get(v_date_4156_, 33);
v_X_4656_ = lean_ctor_get(v_date_4156_, 34);
v_x_4657_ = lean_ctor_get(v_date_4156_, 35);
v_Z_4658_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_4668_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_4668_ == 0)
{
lean_object* v_unused_4669_; 
v_unused_4669_ = lean_ctor_get(v_date_4156_, 3);
lean_dec(v_unused_4669_);
v___x_4660_ = v_date_4156_;
v_isShared_4661_ = v_isSharedCheck_4668_;
goto v_resetjp_4659_;
}
else
{
lean_inc(v_Z_4658_);
lean_inc(v_x_4657_);
lean_inc(v_X_4656_);
lean_inc(v_O_4655_);
lean_inc(v_v_4654_);
lean_inc(v_zabbrev_4653_);
lean_inc(v_z_4652_);
lean_inc(v_V_4651_);
lean_inc(v_N_4650_);
lean_inc(v_n_4649_);
lean_inc(v_A_4648_);
lean_inc(v_S_4647_);
lean_inc(v_s_4646_);
lean_inc(v_m_4645_);
lean_inc(v_H_4644_);
lean_inc(v_k_4643_);
lean_inc(v_K_4642_);
lean_inc(v_h_4641_);
lean_inc(v_B_4640_);
lean_inc(v_b_4639_);
lean_inc(v_a_4638_);
lean_inc(v_F_4637_);
lean_inc(v_c_4636_);
lean_inc(v_e_4635_);
lean_inc(v_E_4634_);
lean_inc(v_W_4633_);
lean_inc(v_w_4632_);
lean_inc(v_q_4631_);
lean_inc(v_Q_4630_);
lean_inc(v_d_4629_);
lean_inc(v_L_4628_);
lean_inc(v_M_4627_);
lean_inc(v_D_4626_);
lean_inc(v_u_4625_);
lean_inc(v_y_4624_);
lean_inc(v_G_4623_);
lean_dec(v_date_4156_);
v___x_4660_ = lean_box(0);
v_isShared_4661_ = v_isSharedCheck_4668_;
goto v_resetjp_4659_;
}
v_resetjp_4659_:
{
lean_object* v___x_4663_; 
if (v_isShared_4622_ == 0)
{
lean_ctor_set_tag(v___x_4621_, 1);
lean_ctor_set(v___x_4621_, 0, v_data_4158_);
v___x_4663_ = v___x_4621_;
goto v_reusejp_4662_;
}
else
{
lean_object* v_reuseFailAlloc_4667_; 
v_reuseFailAlloc_4667_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4667_, 0, v_data_4158_);
v___x_4663_ = v_reuseFailAlloc_4667_;
goto v_reusejp_4662_;
}
v_reusejp_4662_:
{
lean_object* v___x_4665_; 
if (v_isShared_4661_ == 0)
{
lean_ctor_set(v___x_4660_, 3, v___x_4663_);
v___x_4665_ = v___x_4660_;
goto v_reusejp_4664_;
}
else
{
lean_object* v_reuseFailAlloc_4666_; 
v_reuseFailAlloc_4666_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_4666_, 0, v_G_4623_);
lean_ctor_set(v_reuseFailAlloc_4666_, 1, v_y_4624_);
lean_ctor_set(v_reuseFailAlloc_4666_, 2, v_u_4625_);
lean_ctor_set(v_reuseFailAlloc_4666_, 3, v___x_4663_);
lean_ctor_set(v_reuseFailAlloc_4666_, 4, v_D_4626_);
lean_ctor_set(v_reuseFailAlloc_4666_, 5, v_M_4627_);
lean_ctor_set(v_reuseFailAlloc_4666_, 6, v_L_4628_);
lean_ctor_set(v_reuseFailAlloc_4666_, 7, v_d_4629_);
lean_ctor_set(v_reuseFailAlloc_4666_, 8, v_Q_4630_);
lean_ctor_set(v_reuseFailAlloc_4666_, 9, v_q_4631_);
lean_ctor_set(v_reuseFailAlloc_4666_, 10, v_w_4632_);
lean_ctor_set(v_reuseFailAlloc_4666_, 11, v_W_4633_);
lean_ctor_set(v_reuseFailAlloc_4666_, 12, v_E_4634_);
lean_ctor_set(v_reuseFailAlloc_4666_, 13, v_e_4635_);
lean_ctor_set(v_reuseFailAlloc_4666_, 14, v_c_4636_);
lean_ctor_set(v_reuseFailAlloc_4666_, 15, v_F_4637_);
lean_ctor_set(v_reuseFailAlloc_4666_, 16, v_a_4638_);
lean_ctor_set(v_reuseFailAlloc_4666_, 17, v_b_4639_);
lean_ctor_set(v_reuseFailAlloc_4666_, 18, v_B_4640_);
lean_ctor_set(v_reuseFailAlloc_4666_, 19, v_h_4641_);
lean_ctor_set(v_reuseFailAlloc_4666_, 20, v_K_4642_);
lean_ctor_set(v_reuseFailAlloc_4666_, 21, v_k_4643_);
lean_ctor_set(v_reuseFailAlloc_4666_, 22, v_H_4644_);
lean_ctor_set(v_reuseFailAlloc_4666_, 23, v_m_4645_);
lean_ctor_set(v_reuseFailAlloc_4666_, 24, v_s_4646_);
lean_ctor_set(v_reuseFailAlloc_4666_, 25, v_S_4647_);
lean_ctor_set(v_reuseFailAlloc_4666_, 26, v_A_4648_);
lean_ctor_set(v_reuseFailAlloc_4666_, 27, v_n_4649_);
lean_ctor_set(v_reuseFailAlloc_4666_, 28, v_N_4650_);
lean_ctor_set(v_reuseFailAlloc_4666_, 29, v_V_4651_);
lean_ctor_set(v_reuseFailAlloc_4666_, 30, v_z_4652_);
lean_ctor_set(v_reuseFailAlloc_4666_, 31, v_zabbrev_4653_);
lean_ctor_set(v_reuseFailAlloc_4666_, 32, v_v_4654_);
lean_ctor_set(v_reuseFailAlloc_4666_, 33, v_O_4655_);
lean_ctor_set(v_reuseFailAlloc_4666_, 34, v_X_4656_);
lean_ctor_set(v_reuseFailAlloc_4666_, 35, v_x_4657_);
lean_ctor_set(v_reuseFailAlloc_4666_, 36, v_Z_4658_);
v___x_4665_ = v_reuseFailAlloc_4666_;
goto v_reusejp_4664_;
}
v_reusejp_4664_:
{
return v___x_4665_;
}
}
}
}
}
case 10:
{
lean_object* v___x_4673_; uint8_t v_isShared_4674_; uint8_t v_isSharedCheck_4722_; 
v_isSharedCheck_4722_ = !lean_is_exclusive(v_modifier_4157_);
if (v_isSharedCheck_4722_ == 0)
{
lean_object* v_unused_4723_; 
v_unused_4723_ = lean_ctor_get(v_modifier_4157_, 0);
lean_dec(v_unused_4723_);
v___x_4673_ = v_modifier_4157_;
v_isShared_4674_ = v_isSharedCheck_4722_;
goto v_resetjp_4672_;
}
else
{
lean_dec(v_modifier_4157_);
v___x_4673_ = lean_box(0);
v_isShared_4674_ = v_isSharedCheck_4722_;
goto v_resetjp_4672_;
}
v_resetjp_4672_:
{
lean_object* v_G_4675_; lean_object* v_y_4676_; lean_object* v_u_4677_; lean_object* v_Y_4678_; lean_object* v_D_4679_; lean_object* v_M_4680_; lean_object* v_L_4681_; lean_object* v_d_4682_; lean_object* v_Q_4683_; lean_object* v_q_4684_; lean_object* v_W_4685_; lean_object* v_E_4686_; lean_object* v_e_4687_; lean_object* v_c_4688_; lean_object* v_F_4689_; lean_object* v_a_4690_; lean_object* v_b_4691_; lean_object* v_B_4692_; lean_object* v_h_4693_; lean_object* v_K_4694_; lean_object* v_k_4695_; lean_object* v_H_4696_; lean_object* v_m_4697_; lean_object* v_s_4698_; lean_object* v_S_4699_; lean_object* v_A_4700_; lean_object* v_n_4701_; lean_object* v_N_4702_; lean_object* v_V_4703_; lean_object* v_z_4704_; lean_object* v_zabbrev_4705_; lean_object* v_v_4706_; lean_object* v_O_4707_; lean_object* v_X_4708_; lean_object* v_x_4709_; lean_object* v_Z_4710_; lean_object* v___x_4712_; uint8_t v_isShared_4713_; uint8_t v_isSharedCheck_4720_; 
v_G_4675_ = lean_ctor_get(v_date_4156_, 0);
v_y_4676_ = lean_ctor_get(v_date_4156_, 1);
v_u_4677_ = lean_ctor_get(v_date_4156_, 2);
v_Y_4678_ = lean_ctor_get(v_date_4156_, 3);
v_D_4679_ = lean_ctor_get(v_date_4156_, 4);
v_M_4680_ = lean_ctor_get(v_date_4156_, 5);
v_L_4681_ = lean_ctor_get(v_date_4156_, 6);
v_d_4682_ = lean_ctor_get(v_date_4156_, 7);
v_Q_4683_ = lean_ctor_get(v_date_4156_, 8);
v_q_4684_ = lean_ctor_get(v_date_4156_, 9);
v_W_4685_ = lean_ctor_get(v_date_4156_, 11);
v_E_4686_ = lean_ctor_get(v_date_4156_, 12);
v_e_4687_ = lean_ctor_get(v_date_4156_, 13);
v_c_4688_ = lean_ctor_get(v_date_4156_, 14);
v_F_4689_ = lean_ctor_get(v_date_4156_, 15);
v_a_4690_ = lean_ctor_get(v_date_4156_, 16);
v_b_4691_ = lean_ctor_get(v_date_4156_, 17);
v_B_4692_ = lean_ctor_get(v_date_4156_, 18);
v_h_4693_ = lean_ctor_get(v_date_4156_, 19);
v_K_4694_ = lean_ctor_get(v_date_4156_, 20);
v_k_4695_ = lean_ctor_get(v_date_4156_, 21);
v_H_4696_ = lean_ctor_get(v_date_4156_, 22);
v_m_4697_ = lean_ctor_get(v_date_4156_, 23);
v_s_4698_ = lean_ctor_get(v_date_4156_, 24);
v_S_4699_ = lean_ctor_get(v_date_4156_, 25);
v_A_4700_ = lean_ctor_get(v_date_4156_, 26);
v_n_4701_ = lean_ctor_get(v_date_4156_, 27);
v_N_4702_ = lean_ctor_get(v_date_4156_, 28);
v_V_4703_ = lean_ctor_get(v_date_4156_, 29);
v_z_4704_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_4705_ = lean_ctor_get(v_date_4156_, 31);
v_v_4706_ = lean_ctor_get(v_date_4156_, 32);
v_O_4707_ = lean_ctor_get(v_date_4156_, 33);
v_X_4708_ = lean_ctor_get(v_date_4156_, 34);
v_x_4709_ = lean_ctor_get(v_date_4156_, 35);
v_Z_4710_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_4720_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_4720_ == 0)
{
lean_object* v_unused_4721_; 
v_unused_4721_ = lean_ctor_get(v_date_4156_, 10);
lean_dec(v_unused_4721_);
v___x_4712_ = v_date_4156_;
v_isShared_4713_ = v_isSharedCheck_4720_;
goto v_resetjp_4711_;
}
else
{
lean_inc(v_Z_4710_);
lean_inc(v_x_4709_);
lean_inc(v_X_4708_);
lean_inc(v_O_4707_);
lean_inc(v_v_4706_);
lean_inc(v_zabbrev_4705_);
lean_inc(v_z_4704_);
lean_inc(v_V_4703_);
lean_inc(v_N_4702_);
lean_inc(v_n_4701_);
lean_inc(v_A_4700_);
lean_inc(v_S_4699_);
lean_inc(v_s_4698_);
lean_inc(v_m_4697_);
lean_inc(v_H_4696_);
lean_inc(v_k_4695_);
lean_inc(v_K_4694_);
lean_inc(v_h_4693_);
lean_inc(v_B_4692_);
lean_inc(v_b_4691_);
lean_inc(v_a_4690_);
lean_inc(v_F_4689_);
lean_inc(v_c_4688_);
lean_inc(v_e_4687_);
lean_inc(v_E_4686_);
lean_inc(v_W_4685_);
lean_inc(v_q_4684_);
lean_inc(v_Q_4683_);
lean_inc(v_d_4682_);
lean_inc(v_L_4681_);
lean_inc(v_M_4680_);
lean_inc(v_D_4679_);
lean_inc(v_Y_4678_);
lean_inc(v_u_4677_);
lean_inc(v_y_4676_);
lean_inc(v_G_4675_);
lean_dec(v_date_4156_);
v___x_4712_ = lean_box(0);
v_isShared_4713_ = v_isSharedCheck_4720_;
goto v_resetjp_4711_;
}
v_resetjp_4711_:
{
lean_object* v___x_4715_; 
if (v_isShared_4674_ == 0)
{
lean_ctor_set_tag(v___x_4673_, 1);
lean_ctor_set(v___x_4673_, 0, v_data_4158_);
v___x_4715_ = v___x_4673_;
goto v_reusejp_4714_;
}
else
{
lean_object* v_reuseFailAlloc_4719_; 
v_reuseFailAlloc_4719_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4719_, 0, v_data_4158_);
v___x_4715_ = v_reuseFailAlloc_4719_;
goto v_reusejp_4714_;
}
v_reusejp_4714_:
{
lean_object* v___x_4717_; 
if (v_isShared_4713_ == 0)
{
lean_ctor_set(v___x_4712_, 10, v___x_4715_);
v___x_4717_ = v___x_4712_;
goto v_reusejp_4716_;
}
else
{
lean_object* v_reuseFailAlloc_4718_; 
v_reuseFailAlloc_4718_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_4718_, 0, v_G_4675_);
lean_ctor_set(v_reuseFailAlloc_4718_, 1, v_y_4676_);
lean_ctor_set(v_reuseFailAlloc_4718_, 2, v_u_4677_);
lean_ctor_set(v_reuseFailAlloc_4718_, 3, v_Y_4678_);
lean_ctor_set(v_reuseFailAlloc_4718_, 4, v_D_4679_);
lean_ctor_set(v_reuseFailAlloc_4718_, 5, v_M_4680_);
lean_ctor_set(v_reuseFailAlloc_4718_, 6, v_L_4681_);
lean_ctor_set(v_reuseFailAlloc_4718_, 7, v_d_4682_);
lean_ctor_set(v_reuseFailAlloc_4718_, 8, v_Q_4683_);
lean_ctor_set(v_reuseFailAlloc_4718_, 9, v_q_4684_);
lean_ctor_set(v_reuseFailAlloc_4718_, 10, v___x_4715_);
lean_ctor_set(v_reuseFailAlloc_4718_, 11, v_W_4685_);
lean_ctor_set(v_reuseFailAlloc_4718_, 12, v_E_4686_);
lean_ctor_set(v_reuseFailAlloc_4718_, 13, v_e_4687_);
lean_ctor_set(v_reuseFailAlloc_4718_, 14, v_c_4688_);
lean_ctor_set(v_reuseFailAlloc_4718_, 15, v_F_4689_);
lean_ctor_set(v_reuseFailAlloc_4718_, 16, v_a_4690_);
lean_ctor_set(v_reuseFailAlloc_4718_, 17, v_b_4691_);
lean_ctor_set(v_reuseFailAlloc_4718_, 18, v_B_4692_);
lean_ctor_set(v_reuseFailAlloc_4718_, 19, v_h_4693_);
lean_ctor_set(v_reuseFailAlloc_4718_, 20, v_K_4694_);
lean_ctor_set(v_reuseFailAlloc_4718_, 21, v_k_4695_);
lean_ctor_set(v_reuseFailAlloc_4718_, 22, v_H_4696_);
lean_ctor_set(v_reuseFailAlloc_4718_, 23, v_m_4697_);
lean_ctor_set(v_reuseFailAlloc_4718_, 24, v_s_4698_);
lean_ctor_set(v_reuseFailAlloc_4718_, 25, v_S_4699_);
lean_ctor_set(v_reuseFailAlloc_4718_, 26, v_A_4700_);
lean_ctor_set(v_reuseFailAlloc_4718_, 27, v_n_4701_);
lean_ctor_set(v_reuseFailAlloc_4718_, 28, v_N_4702_);
lean_ctor_set(v_reuseFailAlloc_4718_, 29, v_V_4703_);
lean_ctor_set(v_reuseFailAlloc_4718_, 30, v_z_4704_);
lean_ctor_set(v_reuseFailAlloc_4718_, 31, v_zabbrev_4705_);
lean_ctor_set(v_reuseFailAlloc_4718_, 32, v_v_4706_);
lean_ctor_set(v_reuseFailAlloc_4718_, 33, v_O_4707_);
lean_ctor_set(v_reuseFailAlloc_4718_, 34, v_X_4708_);
lean_ctor_set(v_reuseFailAlloc_4718_, 35, v_x_4709_);
lean_ctor_set(v_reuseFailAlloc_4718_, 36, v_Z_4710_);
v___x_4717_ = v_reuseFailAlloc_4718_;
goto v_reusejp_4716_;
}
v_reusejp_4716_:
{
return v___x_4717_;
}
}
}
}
}
case 11:
{
lean_object* v___x_4725_; uint8_t v_isShared_4726_; uint8_t v_isSharedCheck_4774_; 
v_isSharedCheck_4774_ = !lean_is_exclusive(v_modifier_4157_);
if (v_isSharedCheck_4774_ == 0)
{
lean_object* v_unused_4775_; 
v_unused_4775_ = lean_ctor_get(v_modifier_4157_, 0);
lean_dec(v_unused_4775_);
v___x_4725_ = v_modifier_4157_;
v_isShared_4726_ = v_isSharedCheck_4774_;
goto v_resetjp_4724_;
}
else
{
lean_dec(v_modifier_4157_);
v___x_4725_ = lean_box(0);
v_isShared_4726_ = v_isSharedCheck_4774_;
goto v_resetjp_4724_;
}
v_resetjp_4724_:
{
lean_object* v_G_4727_; lean_object* v_y_4728_; lean_object* v_u_4729_; lean_object* v_Y_4730_; lean_object* v_D_4731_; lean_object* v_M_4732_; lean_object* v_L_4733_; lean_object* v_d_4734_; lean_object* v_Q_4735_; lean_object* v_q_4736_; lean_object* v_w_4737_; lean_object* v_E_4738_; lean_object* v_e_4739_; lean_object* v_c_4740_; lean_object* v_F_4741_; lean_object* v_a_4742_; lean_object* v_b_4743_; lean_object* v_B_4744_; lean_object* v_h_4745_; lean_object* v_K_4746_; lean_object* v_k_4747_; lean_object* v_H_4748_; lean_object* v_m_4749_; lean_object* v_s_4750_; lean_object* v_S_4751_; lean_object* v_A_4752_; lean_object* v_n_4753_; lean_object* v_N_4754_; lean_object* v_V_4755_; lean_object* v_z_4756_; lean_object* v_zabbrev_4757_; lean_object* v_v_4758_; lean_object* v_O_4759_; lean_object* v_X_4760_; lean_object* v_x_4761_; lean_object* v_Z_4762_; lean_object* v___x_4764_; uint8_t v_isShared_4765_; uint8_t v_isSharedCheck_4772_; 
v_G_4727_ = lean_ctor_get(v_date_4156_, 0);
v_y_4728_ = lean_ctor_get(v_date_4156_, 1);
v_u_4729_ = lean_ctor_get(v_date_4156_, 2);
v_Y_4730_ = lean_ctor_get(v_date_4156_, 3);
v_D_4731_ = lean_ctor_get(v_date_4156_, 4);
v_M_4732_ = lean_ctor_get(v_date_4156_, 5);
v_L_4733_ = lean_ctor_get(v_date_4156_, 6);
v_d_4734_ = lean_ctor_get(v_date_4156_, 7);
v_Q_4735_ = lean_ctor_get(v_date_4156_, 8);
v_q_4736_ = lean_ctor_get(v_date_4156_, 9);
v_w_4737_ = lean_ctor_get(v_date_4156_, 10);
v_E_4738_ = lean_ctor_get(v_date_4156_, 12);
v_e_4739_ = lean_ctor_get(v_date_4156_, 13);
v_c_4740_ = lean_ctor_get(v_date_4156_, 14);
v_F_4741_ = lean_ctor_get(v_date_4156_, 15);
v_a_4742_ = lean_ctor_get(v_date_4156_, 16);
v_b_4743_ = lean_ctor_get(v_date_4156_, 17);
v_B_4744_ = lean_ctor_get(v_date_4156_, 18);
v_h_4745_ = lean_ctor_get(v_date_4156_, 19);
v_K_4746_ = lean_ctor_get(v_date_4156_, 20);
v_k_4747_ = lean_ctor_get(v_date_4156_, 21);
v_H_4748_ = lean_ctor_get(v_date_4156_, 22);
v_m_4749_ = lean_ctor_get(v_date_4156_, 23);
v_s_4750_ = lean_ctor_get(v_date_4156_, 24);
v_S_4751_ = lean_ctor_get(v_date_4156_, 25);
v_A_4752_ = lean_ctor_get(v_date_4156_, 26);
v_n_4753_ = lean_ctor_get(v_date_4156_, 27);
v_N_4754_ = lean_ctor_get(v_date_4156_, 28);
v_V_4755_ = lean_ctor_get(v_date_4156_, 29);
v_z_4756_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_4757_ = lean_ctor_get(v_date_4156_, 31);
v_v_4758_ = lean_ctor_get(v_date_4156_, 32);
v_O_4759_ = lean_ctor_get(v_date_4156_, 33);
v_X_4760_ = lean_ctor_get(v_date_4156_, 34);
v_x_4761_ = lean_ctor_get(v_date_4156_, 35);
v_Z_4762_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_4772_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_4772_ == 0)
{
lean_object* v_unused_4773_; 
v_unused_4773_ = lean_ctor_get(v_date_4156_, 11);
lean_dec(v_unused_4773_);
v___x_4764_ = v_date_4156_;
v_isShared_4765_ = v_isSharedCheck_4772_;
goto v_resetjp_4763_;
}
else
{
lean_inc(v_Z_4762_);
lean_inc(v_x_4761_);
lean_inc(v_X_4760_);
lean_inc(v_O_4759_);
lean_inc(v_v_4758_);
lean_inc(v_zabbrev_4757_);
lean_inc(v_z_4756_);
lean_inc(v_V_4755_);
lean_inc(v_N_4754_);
lean_inc(v_n_4753_);
lean_inc(v_A_4752_);
lean_inc(v_S_4751_);
lean_inc(v_s_4750_);
lean_inc(v_m_4749_);
lean_inc(v_H_4748_);
lean_inc(v_k_4747_);
lean_inc(v_K_4746_);
lean_inc(v_h_4745_);
lean_inc(v_B_4744_);
lean_inc(v_b_4743_);
lean_inc(v_a_4742_);
lean_inc(v_F_4741_);
lean_inc(v_c_4740_);
lean_inc(v_e_4739_);
lean_inc(v_E_4738_);
lean_inc(v_w_4737_);
lean_inc(v_q_4736_);
lean_inc(v_Q_4735_);
lean_inc(v_d_4734_);
lean_inc(v_L_4733_);
lean_inc(v_M_4732_);
lean_inc(v_D_4731_);
lean_inc(v_Y_4730_);
lean_inc(v_u_4729_);
lean_inc(v_y_4728_);
lean_inc(v_G_4727_);
lean_dec(v_date_4156_);
v___x_4764_ = lean_box(0);
v_isShared_4765_ = v_isSharedCheck_4772_;
goto v_resetjp_4763_;
}
v_resetjp_4763_:
{
lean_object* v___x_4767_; 
if (v_isShared_4726_ == 0)
{
lean_ctor_set_tag(v___x_4725_, 1);
lean_ctor_set(v___x_4725_, 0, v_data_4158_);
v___x_4767_ = v___x_4725_;
goto v_reusejp_4766_;
}
else
{
lean_object* v_reuseFailAlloc_4771_; 
v_reuseFailAlloc_4771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4771_, 0, v_data_4158_);
v___x_4767_ = v_reuseFailAlloc_4771_;
goto v_reusejp_4766_;
}
v_reusejp_4766_:
{
lean_object* v___x_4769_; 
if (v_isShared_4765_ == 0)
{
lean_ctor_set(v___x_4764_, 11, v___x_4767_);
v___x_4769_ = v___x_4764_;
goto v_reusejp_4768_;
}
else
{
lean_object* v_reuseFailAlloc_4770_; 
v_reuseFailAlloc_4770_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_4770_, 0, v_G_4727_);
lean_ctor_set(v_reuseFailAlloc_4770_, 1, v_y_4728_);
lean_ctor_set(v_reuseFailAlloc_4770_, 2, v_u_4729_);
lean_ctor_set(v_reuseFailAlloc_4770_, 3, v_Y_4730_);
lean_ctor_set(v_reuseFailAlloc_4770_, 4, v_D_4731_);
lean_ctor_set(v_reuseFailAlloc_4770_, 5, v_M_4732_);
lean_ctor_set(v_reuseFailAlloc_4770_, 6, v_L_4733_);
lean_ctor_set(v_reuseFailAlloc_4770_, 7, v_d_4734_);
lean_ctor_set(v_reuseFailAlloc_4770_, 8, v_Q_4735_);
lean_ctor_set(v_reuseFailAlloc_4770_, 9, v_q_4736_);
lean_ctor_set(v_reuseFailAlloc_4770_, 10, v_w_4737_);
lean_ctor_set(v_reuseFailAlloc_4770_, 11, v___x_4767_);
lean_ctor_set(v_reuseFailAlloc_4770_, 12, v_E_4738_);
lean_ctor_set(v_reuseFailAlloc_4770_, 13, v_e_4739_);
lean_ctor_set(v_reuseFailAlloc_4770_, 14, v_c_4740_);
lean_ctor_set(v_reuseFailAlloc_4770_, 15, v_F_4741_);
lean_ctor_set(v_reuseFailAlloc_4770_, 16, v_a_4742_);
lean_ctor_set(v_reuseFailAlloc_4770_, 17, v_b_4743_);
lean_ctor_set(v_reuseFailAlloc_4770_, 18, v_B_4744_);
lean_ctor_set(v_reuseFailAlloc_4770_, 19, v_h_4745_);
lean_ctor_set(v_reuseFailAlloc_4770_, 20, v_K_4746_);
lean_ctor_set(v_reuseFailAlloc_4770_, 21, v_k_4747_);
lean_ctor_set(v_reuseFailAlloc_4770_, 22, v_H_4748_);
lean_ctor_set(v_reuseFailAlloc_4770_, 23, v_m_4749_);
lean_ctor_set(v_reuseFailAlloc_4770_, 24, v_s_4750_);
lean_ctor_set(v_reuseFailAlloc_4770_, 25, v_S_4751_);
lean_ctor_set(v_reuseFailAlloc_4770_, 26, v_A_4752_);
lean_ctor_set(v_reuseFailAlloc_4770_, 27, v_n_4753_);
lean_ctor_set(v_reuseFailAlloc_4770_, 28, v_N_4754_);
lean_ctor_set(v_reuseFailAlloc_4770_, 29, v_V_4755_);
lean_ctor_set(v_reuseFailAlloc_4770_, 30, v_z_4756_);
lean_ctor_set(v_reuseFailAlloc_4770_, 31, v_zabbrev_4757_);
lean_ctor_set(v_reuseFailAlloc_4770_, 32, v_v_4758_);
lean_ctor_set(v_reuseFailAlloc_4770_, 33, v_O_4759_);
lean_ctor_set(v_reuseFailAlloc_4770_, 34, v_X_4760_);
lean_ctor_set(v_reuseFailAlloc_4770_, 35, v_x_4761_);
lean_ctor_set(v_reuseFailAlloc_4770_, 36, v_Z_4762_);
v___x_4769_ = v_reuseFailAlloc_4770_;
goto v_reusejp_4768_;
}
v_reusejp_4768_:
{
return v___x_4769_;
}
}
}
}
}
case 12:
{
lean_object* v_G_4776_; lean_object* v_y_4777_; lean_object* v_u_4778_; lean_object* v_Y_4779_; lean_object* v_D_4780_; lean_object* v_M_4781_; lean_object* v_L_4782_; lean_object* v_d_4783_; lean_object* v_Q_4784_; lean_object* v_q_4785_; lean_object* v_w_4786_; lean_object* v_W_4787_; lean_object* v_e_4788_; lean_object* v_c_4789_; lean_object* v_F_4790_; lean_object* v_a_4791_; lean_object* v_b_4792_; lean_object* v_B_4793_; lean_object* v_h_4794_; lean_object* v_K_4795_; lean_object* v_k_4796_; lean_object* v_H_4797_; lean_object* v_m_4798_; lean_object* v_s_4799_; lean_object* v_S_4800_; lean_object* v_A_4801_; lean_object* v_n_4802_; lean_object* v_N_4803_; lean_object* v_V_4804_; lean_object* v_z_4805_; lean_object* v_zabbrev_4806_; lean_object* v_v_4807_; lean_object* v_O_4808_; lean_object* v_X_4809_; lean_object* v_x_4810_; lean_object* v_Z_4811_; lean_object* v___x_4813_; uint8_t v_isShared_4814_; uint8_t v_isSharedCheck_4819_; 
lean_dec_ref_known(v_modifier_4157_, 0);
v_G_4776_ = lean_ctor_get(v_date_4156_, 0);
v_y_4777_ = lean_ctor_get(v_date_4156_, 1);
v_u_4778_ = lean_ctor_get(v_date_4156_, 2);
v_Y_4779_ = lean_ctor_get(v_date_4156_, 3);
v_D_4780_ = lean_ctor_get(v_date_4156_, 4);
v_M_4781_ = lean_ctor_get(v_date_4156_, 5);
v_L_4782_ = lean_ctor_get(v_date_4156_, 6);
v_d_4783_ = lean_ctor_get(v_date_4156_, 7);
v_Q_4784_ = lean_ctor_get(v_date_4156_, 8);
v_q_4785_ = lean_ctor_get(v_date_4156_, 9);
v_w_4786_ = lean_ctor_get(v_date_4156_, 10);
v_W_4787_ = lean_ctor_get(v_date_4156_, 11);
v_e_4788_ = lean_ctor_get(v_date_4156_, 13);
v_c_4789_ = lean_ctor_get(v_date_4156_, 14);
v_F_4790_ = lean_ctor_get(v_date_4156_, 15);
v_a_4791_ = lean_ctor_get(v_date_4156_, 16);
v_b_4792_ = lean_ctor_get(v_date_4156_, 17);
v_B_4793_ = lean_ctor_get(v_date_4156_, 18);
v_h_4794_ = lean_ctor_get(v_date_4156_, 19);
v_K_4795_ = lean_ctor_get(v_date_4156_, 20);
v_k_4796_ = lean_ctor_get(v_date_4156_, 21);
v_H_4797_ = lean_ctor_get(v_date_4156_, 22);
v_m_4798_ = lean_ctor_get(v_date_4156_, 23);
v_s_4799_ = lean_ctor_get(v_date_4156_, 24);
v_S_4800_ = lean_ctor_get(v_date_4156_, 25);
v_A_4801_ = lean_ctor_get(v_date_4156_, 26);
v_n_4802_ = lean_ctor_get(v_date_4156_, 27);
v_N_4803_ = lean_ctor_get(v_date_4156_, 28);
v_V_4804_ = lean_ctor_get(v_date_4156_, 29);
v_z_4805_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_4806_ = lean_ctor_get(v_date_4156_, 31);
v_v_4807_ = lean_ctor_get(v_date_4156_, 32);
v_O_4808_ = lean_ctor_get(v_date_4156_, 33);
v_X_4809_ = lean_ctor_get(v_date_4156_, 34);
v_x_4810_ = lean_ctor_get(v_date_4156_, 35);
v_Z_4811_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_4819_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_4819_ == 0)
{
lean_object* v_unused_4820_; 
v_unused_4820_ = lean_ctor_get(v_date_4156_, 12);
lean_dec(v_unused_4820_);
v___x_4813_ = v_date_4156_;
v_isShared_4814_ = v_isSharedCheck_4819_;
goto v_resetjp_4812_;
}
else
{
lean_inc(v_Z_4811_);
lean_inc(v_x_4810_);
lean_inc(v_X_4809_);
lean_inc(v_O_4808_);
lean_inc(v_v_4807_);
lean_inc(v_zabbrev_4806_);
lean_inc(v_z_4805_);
lean_inc(v_V_4804_);
lean_inc(v_N_4803_);
lean_inc(v_n_4802_);
lean_inc(v_A_4801_);
lean_inc(v_S_4800_);
lean_inc(v_s_4799_);
lean_inc(v_m_4798_);
lean_inc(v_H_4797_);
lean_inc(v_k_4796_);
lean_inc(v_K_4795_);
lean_inc(v_h_4794_);
lean_inc(v_B_4793_);
lean_inc(v_b_4792_);
lean_inc(v_a_4791_);
lean_inc(v_F_4790_);
lean_inc(v_c_4789_);
lean_inc(v_e_4788_);
lean_inc(v_W_4787_);
lean_inc(v_w_4786_);
lean_inc(v_q_4785_);
lean_inc(v_Q_4784_);
lean_inc(v_d_4783_);
lean_inc(v_L_4782_);
lean_inc(v_M_4781_);
lean_inc(v_D_4780_);
lean_inc(v_Y_4779_);
lean_inc(v_u_4778_);
lean_inc(v_y_4777_);
lean_inc(v_G_4776_);
lean_dec(v_date_4156_);
v___x_4813_ = lean_box(0);
v_isShared_4814_ = v_isSharedCheck_4819_;
goto v_resetjp_4812_;
}
v_resetjp_4812_:
{
lean_object* v___x_4815_; lean_object* v___x_4817_; 
v___x_4815_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4815_, 0, v_data_4158_);
if (v_isShared_4814_ == 0)
{
lean_ctor_set(v___x_4813_, 12, v___x_4815_);
v___x_4817_ = v___x_4813_;
goto v_reusejp_4816_;
}
else
{
lean_object* v_reuseFailAlloc_4818_; 
v_reuseFailAlloc_4818_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_4818_, 0, v_G_4776_);
lean_ctor_set(v_reuseFailAlloc_4818_, 1, v_y_4777_);
lean_ctor_set(v_reuseFailAlloc_4818_, 2, v_u_4778_);
lean_ctor_set(v_reuseFailAlloc_4818_, 3, v_Y_4779_);
lean_ctor_set(v_reuseFailAlloc_4818_, 4, v_D_4780_);
lean_ctor_set(v_reuseFailAlloc_4818_, 5, v_M_4781_);
lean_ctor_set(v_reuseFailAlloc_4818_, 6, v_L_4782_);
lean_ctor_set(v_reuseFailAlloc_4818_, 7, v_d_4783_);
lean_ctor_set(v_reuseFailAlloc_4818_, 8, v_Q_4784_);
lean_ctor_set(v_reuseFailAlloc_4818_, 9, v_q_4785_);
lean_ctor_set(v_reuseFailAlloc_4818_, 10, v_w_4786_);
lean_ctor_set(v_reuseFailAlloc_4818_, 11, v_W_4787_);
lean_ctor_set(v_reuseFailAlloc_4818_, 12, v___x_4815_);
lean_ctor_set(v_reuseFailAlloc_4818_, 13, v_e_4788_);
lean_ctor_set(v_reuseFailAlloc_4818_, 14, v_c_4789_);
lean_ctor_set(v_reuseFailAlloc_4818_, 15, v_F_4790_);
lean_ctor_set(v_reuseFailAlloc_4818_, 16, v_a_4791_);
lean_ctor_set(v_reuseFailAlloc_4818_, 17, v_b_4792_);
lean_ctor_set(v_reuseFailAlloc_4818_, 18, v_B_4793_);
lean_ctor_set(v_reuseFailAlloc_4818_, 19, v_h_4794_);
lean_ctor_set(v_reuseFailAlloc_4818_, 20, v_K_4795_);
lean_ctor_set(v_reuseFailAlloc_4818_, 21, v_k_4796_);
lean_ctor_set(v_reuseFailAlloc_4818_, 22, v_H_4797_);
lean_ctor_set(v_reuseFailAlloc_4818_, 23, v_m_4798_);
lean_ctor_set(v_reuseFailAlloc_4818_, 24, v_s_4799_);
lean_ctor_set(v_reuseFailAlloc_4818_, 25, v_S_4800_);
lean_ctor_set(v_reuseFailAlloc_4818_, 26, v_A_4801_);
lean_ctor_set(v_reuseFailAlloc_4818_, 27, v_n_4802_);
lean_ctor_set(v_reuseFailAlloc_4818_, 28, v_N_4803_);
lean_ctor_set(v_reuseFailAlloc_4818_, 29, v_V_4804_);
lean_ctor_set(v_reuseFailAlloc_4818_, 30, v_z_4805_);
lean_ctor_set(v_reuseFailAlloc_4818_, 31, v_zabbrev_4806_);
lean_ctor_set(v_reuseFailAlloc_4818_, 32, v_v_4807_);
lean_ctor_set(v_reuseFailAlloc_4818_, 33, v_O_4808_);
lean_ctor_set(v_reuseFailAlloc_4818_, 34, v_X_4809_);
lean_ctor_set(v_reuseFailAlloc_4818_, 35, v_x_4810_);
lean_ctor_set(v_reuseFailAlloc_4818_, 36, v_Z_4811_);
v___x_4817_ = v_reuseFailAlloc_4818_;
goto v_reusejp_4816_;
}
v_reusejp_4816_:
{
return v___x_4817_;
}
}
}
case 13:
{
lean_object* v___x_4822_; uint8_t v_isShared_4823_; uint8_t v_isSharedCheck_4871_; 
v_isSharedCheck_4871_ = !lean_is_exclusive(v_modifier_4157_);
if (v_isSharedCheck_4871_ == 0)
{
lean_object* v_unused_4872_; 
v_unused_4872_ = lean_ctor_get(v_modifier_4157_, 0);
lean_dec(v_unused_4872_);
v___x_4822_ = v_modifier_4157_;
v_isShared_4823_ = v_isSharedCheck_4871_;
goto v_resetjp_4821_;
}
else
{
lean_dec(v_modifier_4157_);
v___x_4822_ = lean_box(0);
v_isShared_4823_ = v_isSharedCheck_4871_;
goto v_resetjp_4821_;
}
v_resetjp_4821_:
{
lean_object* v_G_4824_; lean_object* v_y_4825_; lean_object* v_u_4826_; lean_object* v_Y_4827_; lean_object* v_D_4828_; lean_object* v_M_4829_; lean_object* v_L_4830_; lean_object* v_d_4831_; lean_object* v_Q_4832_; lean_object* v_q_4833_; lean_object* v_w_4834_; lean_object* v_W_4835_; lean_object* v_E_4836_; lean_object* v_c_4837_; lean_object* v_F_4838_; lean_object* v_a_4839_; lean_object* v_b_4840_; lean_object* v_B_4841_; lean_object* v_h_4842_; lean_object* v_K_4843_; lean_object* v_k_4844_; lean_object* v_H_4845_; lean_object* v_m_4846_; lean_object* v_s_4847_; lean_object* v_S_4848_; lean_object* v_A_4849_; lean_object* v_n_4850_; lean_object* v_N_4851_; lean_object* v_V_4852_; lean_object* v_z_4853_; lean_object* v_zabbrev_4854_; lean_object* v_v_4855_; lean_object* v_O_4856_; lean_object* v_X_4857_; lean_object* v_x_4858_; lean_object* v_Z_4859_; lean_object* v___x_4861_; uint8_t v_isShared_4862_; uint8_t v_isSharedCheck_4869_; 
v_G_4824_ = lean_ctor_get(v_date_4156_, 0);
v_y_4825_ = lean_ctor_get(v_date_4156_, 1);
v_u_4826_ = lean_ctor_get(v_date_4156_, 2);
v_Y_4827_ = lean_ctor_get(v_date_4156_, 3);
v_D_4828_ = lean_ctor_get(v_date_4156_, 4);
v_M_4829_ = lean_ctor_get(v_date_4156_, 5);
v_L_4830_ = lean_ctor_get(v_date_4156_, 6);
v_d_4831_ = lean_ctor_get(v_date_4156_, 7);
v_Q_4832_ = lean_ctor_get(v_date_4156_, 8);
v_q_4833_ = lean_ctor_get(v_date_4156_, 9);
v_w_4834_ = lean_ctor_get(v_date_4156_, 10);
v_W_4835_ = lean_ctor_get(v_date_4156_, 11);
v_E_4836_ = lean_ctor_get(v_date_4156_, 12);
v_c_4837_ = lean_ctor_get(v_date_4156_, 14);
v_F_4838_ = lean_ctor_get(v_date_4156_, 15);
v_a_4839_ = lean_ctor_get(v_date_4156_, 16);
v_b_4840_ = lean_ctor_get(v_date_4156_, 17);
v_B_4841_ = lean_ctor_get(v_date_4156_, 18);
v_h_4842_ = lean_ctor_get(v_date_4156_, 19);
v_K_4843_ = lean_ctor_get(v_date_4156_, 20);
v_k_4844_ = lean_ctor_get(v_date_4156_, 21);
v_H_4845_ = lean_ctor_get(v_date_4156_, 22);
v_m_4846_ = lean_ctor_get(v_date_4156_, 23);
v_s_4847_ = lean_ctor_get(v_date_4156_, 24);
v_S_4848_ = lean_ctor_get(v_date_4156_, 25);
v_A_4849_ = lean_ctor_get(v_date_4156_, 26);
v_n_4850_ = lean_ctor_get(v_date_4156_, 27);
v_N_4851_ = lean_ctor_get(v_date_4156_, 28);
v_V_4852_ = lean_ctor_get(v_date_4156_, 29);
v_z_4853_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_4854_ = lean_ctor_get(v_date_4156_, 31);
v_v_4855_ = lean_ctor_get(v_date_4156_, 32);
v_O_4856_ = lean_ctor_get(v_date_4156_, 33);
v_X_4857_ = lean_ctor_get(v_date_4156_, 34);
v_x_4858_ = lean_ctor_get(v_date_4156_, 35);
v_Z_4859_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_4869_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_4869_ == 0)
{
lean_object* v_unused_4870_; 
v_unused_4870_ = lean_ctor_get(v_date_4156_, 13);
lean_dec(v_unused_4870_);
v___x_4861_ = v_date_4156_;
v_isShared_4862_ = v_isSharedCheck_4869_;
goto v_resetjp_4860_;
}
else
{
lean_inc(v_Z_4859_);
lean_inc(v_x_4858_);
lean_inc(v_X_4857_);
lean_inc(v_O_4856_);
lean_inc(v_v_4855_);
lean_inc(v_zabbrev_4854_);
lean_inc(v_z_4853_);
lean_inc(v_V_4852_);
lean_inc(v_N_4851_);
lean_inc(v_n_4850_);
lean_inc(v_A_4849_);
lean_inc(v_S_4848_);
lean_inc(v_s_4847_);
lean_inc(v_m_4846_);
lean_inc(v_H_4845_);
lean_inc(v_k_4844_);
lean_inc(v_K_4843_);
lean_inc(v_h_4842_);
lean_inc(v_B_4841_);
lean_inc(v_b_4840_);
lean_inc(v_a_4839_);
lean_inc(v_F_4838_);
lean_inc(v_c_4837_);
lean_inc(v_E_4836_);
lean_inc(v_W_4835_);
lean_inc(v_w_4834_);
lean_inc(v_q_4833_);
lean_inc(v_Q_4832_);
lean_inc(v_d_4831_);
lean_inc(v_L_4830_);
lean_inc(v_M_4829_);
lean_inc(v_D_4828_);
lean_inc(v_Y_4827_);
lean_inc(v_u_4826_);
lean_inc(v_y_4825_);
lean_inc(v_G_4824_);
lean_dec(v_date_4156_);
v___x_4861_ = lean_box(0);
v_isShared_4862_ = v_isSharedCheck_4869_;
goto v_resetjp_4860_;
}
v_resetjp_4860_:
{
lean_object* v___x_4864_; 
if (v_isShared_4823_ == 0)
{
lean_ctor_set_tag(v___x_4822_, 1);
lean_ctor_set(v___x_4822_, 0, v_data_4158_);
v___x_4864_ = v___x_4822_;
goto v_reusejp_4863_;
}
else
{
lean_object* v_reuseFailAlloc_4868_; 
v_reuseFailAlloc_4868_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4868_, 0, v_data_4158_);
v___x_4864_ = v_reuseFailAlloc_4868_;
goto v_reusejp_4863_;
}
v_reusejp_4863_:
{
lean_object* v___x_4866_; 
if (v_isShared_4862_ == 0)
{
lean_ctor_set(v___x_4861_, 13, v___x_4864_);
v___x_4866_ = v___x_4861_;
goto v_reusejp_4865_;
}
else
{
lean_object* v_reuseFailAlloc_4867_; 
v_reuseFailAlloc_4867_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_4867_, 0, v_G_4824_);
lean_ctor_set(v_reuseFailAlloc_4867_, 1, v_y_4825_);
lean_ctor_set(v_reuseFailAlloc_4867_, 2, v_u_4826_);
lean_ctor_set(v_reuseFailAlloc_4867_, 3, v_Y_4827_);
lean_ctor_set(v_reuseFailAlloc_4867_, 4, v_D_4828_);
lean_ctor_set(v_reuseFailAlloc_4867_, 5, v_M_4829_);
lean_ctor_set(v_reuseFailAlloc_4867_, 6, v_L_4830_);
lean_ctor_set(v_reuseFailAlloc_4867_, 7, v_d_4831_);
lean_ctor_set(v_reuseFailAlloc_4867_, 8, v_Q_4832_);
lean_ctor_set(v_reuseFailAlloc_4867_, 9, v_q_4833_);
lean_ctor_set(v_reuseFailAlloc_4867_, 10, v_w_4834_);
lean_ctor_set(v_reuseFailAlloc_4867_, 11, v_W_4835_);
lean_ctor_set(v_reuseFailAlloc_4867_, 12, v_E_4836_);
lean_ctor_set(v_reuseFailAlloc_4867_, 13, v___x_4864_);
lean_ctor_set(v_reuseFailAlloc_4867_, 14, v_c_4837_);
lean_ctor_set(v_reuseFailAlloc_4867_, 15, v_F_4838_);
lean_ctor_set(v_reuseFailAlloc_4867_, 16, v_a_4839_);
lean_ctor_set(v_reuseFailAlloc_4867_, 17, v_b_4840_);
lean_ctor_set(v_reuseFailAlloc_4867_, 18, v_B_4841_);
lean_ctor_set(v_reuseFailAlloc_4867_, 19, v_h_4842_);
lean_ctor_set(v_reuseFailAlloc_4867_, 20, v_K_4843_);
lean_ctor_set(v_reuseFailAlloc_4867_, 21, v_k_4844_);
lean_ctor_set(v_reuseFailAlloc_4867_, 22, v_H_4845_);
lean_ctor_set(v_reuseFailAlloc_4867_, 23, v_m_4846_);
lean_ctor_set(v_reuseFailAlloc_4867_, 24, v_s_4847_);
lean_ctor_set(v_reuseFailAlloc_4867_, 25, v_S_4848_);
lean_ctor_set(v_reuseFailAlloc_4867_, 26, v_A_4849_);
lean_ctor_set(v_reuseFailAlloc_4867_, 27, v_n_4850_);
lean_ctor_set(v_reuseFailAlloc_4867_, 28, v_N_4851_);
lean_ctor_set(v_reuseFailAlloc_4867_, 29, v_V_4852_);
lean_ctor_set(v_reuseFailAlloc_4867_, 30, v_z_4853_);
lean_ctor_set(v_reuseFailAlloc_4867_, 31, v_zabbrev_4854_);
lean_ctor_set(v_reuseFailAlloc_4867_, 32, v_v_4855_);
lean_ctor_set(v_reuseFailAlloc_4867_, 33, v_O_4856_);
lean_ctor_set(v_reuseFailAlloc_4867_, 34, v_X_4857_);
lean_ctor_set(v_reuseFailAlloc_4867_, 35, v_x_4858_);
lean_ctor_set(v_reuseFailAlloc_4867_, 36, v_Z_4859_);
v___x_4866_ = v_reuseFailAlloc_4867_;
goto v_reusejp_4865_;
}
v_reusejp_4865_:
{
return v___x_4866_;
}
}
}
}
}
case 14:
{
lean_object* v___x_4874_; uint8_t v_isShared_4875_; uint8_t v_isSharedCheck_4923_; 
v_isSharedCheck_4923_ = !lean_is_exclusive(v_modifier_4157_);
if (v_isSharedCheck_4923_ == 0)
{
lean_object* v_unused_4924_; 
v_unused_4924_ = lean_ctor_get(v_modifier_4157_, 0);
lean_dec(v_unused_4924_);
v___x_4874_ = v_modifier_4157_;
v_isShared_4875_ = v_isSharedCheck_4923_;
goto v_resetjp_4873_;
}
else
{
lean_dec(v_modifier_4157_);
v___x_4874_ = lean_box(0);
v_isShared_4875_ = v_isSharedCheck_4923_;
goto v_resetjp_4873_;
}
v_resetjp_4873_:
{
lean_object* v_G_4876_; lean_object* v_y_4877_; lean_object* v_u_4878_; lean_object* v_Y_4879_; lean_object* v_D_4880_; lean_object* v_M_4881_; lean_object* v_L_4882_; lean_object* v_d_4883_; lean_object* v_Q_4884_; lean_object* v_q_4885_; lean_object* v_w_4886_; lean_object* v_W_4887_; lean_object* v_E_4888_; lean_object* v_e_4889_; lean_object* v_F_4890_; lean_object* v_a_4891_; lean_object* v_b_4892_; lean_object* v_B_4893_; lean_object* v_h_4894_; lean_object* v_K_4895_; lean_object* v_k_4896_; lean_object* v_H_4897_; lean_object* v_m_4898_; lean_object* v_s_4899_; lean_object* v_S_4900_; lean_object* v_A_4901_; lean_object* v_n_4902_; lean_object* v_N_4903_; lean_object* v_V_4904_; lean_object* v_z_4905_; lean_object* v_zabbrev_4906_; lean_object* v_v_4907_; lean_object* v_O_4908_; lean_object* v_X_4909_; lean_object* v_x_4910_; lean_object* v_Z_4911_; lean_object* v___x_4913_; uint8_t v_isShared_4914_; uint8_t v_isSharedCheck_4921_; 
v_G_4876_ = lean_ctor_get(v_date_4156_, 0);
v_y_4877_ = lean_ctor_get(v_date_4156_, 1);
v_u_4878_ = lean_ctor_get(v_date_4156_, 2);
v_Y_4879_ = lean_ctor_get(v_date_4156_, 3);
v_D_4880_ = lean_ctor_get(v_date_4156_, 4);
v_M_4881_ = lean_ctor_get(v_date_4156_, 5);
v_L_4882_ = lean_ctor_get(v_date_4156_, 6);
v_d_4883_ = lean_ctor_get(v_date_4156_, 7);
v_Q_4884_ = lean_ctor_get(v_date_4156_, 8);
v_q_4885_ = lean_ctor_get(v_date_4156_, 9);
v_w_4886_ = lean_ctor_get(v_date_4156_, 10);
v_W_4887_ = lean_ctor_get(v_date_4156_, 11);
v_E_4888_ = lean_ctor_get(v_date_4156_, 12);
v_e_4889_ = lean_ctor_get(v_date_4156_, 13);
v_F_4890_ = lean_ctor_get(v_date_4156_, 15);
v_a_4891_ = lean_ctor_get(v_date_4156_, 16);
v_b_4892_ = lean_ctor_get(v_date_4156_, 17);
v_B_4893_ = lean_ctor_get(v_date_4156_, 18);
v_h_4894_ = lean_ctor_get(v_date_4156_, 19);
v_K_4895_ = lean_ctor_get(v_date_4156_, 20);
v_k_4896_ = lean_ctor_get(v_date_4156_, 21);
v_H_4897_ = lean_ctor_get(v_date_4156_, 22);
v_m_4898_ = lean_ctor_get(v_date_4156_, 23);
v_s_4899_ = lean_ctor_get(v_date_4156_, 24);
v_S_4900_ = lean_ctor_get(v_date_4156_, 25);
v_A_4901_ = lean_ctor_get(v_date_4156_, 26);
v_n_4902_ = lean_ctor_get(v_date_4156_, 27);
v_N_4903_ = lean_ctor_get(v_date_4156_, 28);
v_V_4904_ = lean_ctor_get(v_date_4156_, 29);
v_z_4905_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_4906_ = lean_ctor_get(v_date_4156_, 31);
v_v_4907_ = lean_ctor_get(v_date_4156_, 32);
v_O_4908_ = lean_ctor_get(v_date_4156_, 33);
v_X_4909_ = lean_ctor_get(v_date_4156_, 34);
v_x_4910_ = lean_ctor_get(v_date_4156_, 35);
v_Z_4911_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_4921_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_4921_ == 0)
{
lean_object* v_unused_4922_; 
v_unused_4922_ = lean_ctor_get(v_date_4156_, 14);
lean_dec(v_unused_4922_);
v___x_4913_ = v_date_4156_;
v_isShared_4914_ = v_isSharedCheck_4921_;
goto v_resetjp_4912_;
}
else
{
lean_inc(v_Z_4911_);
lean_inc(v_x_4910_);
lean_inc(v_X_4909_);
lean_inc(v_O_4908_);
lean_inc(v_v_4907_);
lean_inc(v_zabbrev_4906_);
lean_inc(v_z_4905_);
lean_inc(v_V_4904_);
lean_inc(v_N_4903_);
lean_inc(v_n_4902_);
lean_inc(v_A_4901_);
lean_inc(v_S_4900_);
lean_inc(v_s_4899_);
lean_inc(v_m_4898_);
lean_inc(v_H_4897_);
lean_inc(v_k_4896_);
lean_inc(v_K_4895_);
lean_inc(v_h_4894_);
lean_inc(v_B_4893_);
lean_inc(v_b_4892_);
lean_inc(v_a_4891_);
lean_inc(v_F_4890_);
lean_inc(v_e_4889_);
lean_inc(v_E_4888_);
lean_inc(v_W_4887_);
lean_inc(v_w_4886_);
lean_inc(v_q_4885_);
lean_inc(v_Q_4884_);
lean_inc(v_d_4883_);
lean_inc(v_L_4882_);
lean_inc(v_M_4881_);
lean_inc(v_D_4880_);
lean_inc(v_Y_4879_);
lean_inc(v_u_4878_);
lean_inc(v_y_4877_);
lean_inc(v_G_4876_);
lean_dec(v_date_4156_);
v___x_4913_ = lean_box(0);
v_isShared_4914_ = v_isSharedCheck_4921_;
goto v_resetjp_4912_;
}
v_resetjp_4912_:
{
lean_object* v___x_4916_; 
if (v_isShared_4875_ == 0)
{
lean_ctor_set_tag(v___x_4874_, 1);
lean_ctor_set(v___x_4874_, 0, v_data_4158_);
v___x_4916_ = v___x_4874_;
goto v_reusejp_4915_;
}
else
{
lean_object* v_reuseFailAlloc_4920_; 
v_reuseFailAlloc_4920_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4920_, 0, v_data_4158_);
v___x_4916_ = v_reuseFailAlloc_4920_;
goto v_reusejp_4915_;
}
v_reusejp_4915_:
{
lean_object* v___x_4918_; 
if (v_isShared_4914_ == 0)
{
lean_ctor_set(v___x_4913_, 14, v___x_4916_);
v___x_4918_ = v___x_4913_;
goto v_reusejp_4917_;
}
else
{
lean_object* v_reuseFailAlloc_4919_; 
v_reuseFailAlloc_4919_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_4919_, 0, v_G_4876_);
lean_ctor_set(v_reuseFailAlloc_4919_, 1, v_y_4877_);
lean_ctor_set(v_reuseFailAlloc_4919_, 2, v_u_4878_);
lean_ctor_set(v_reuseFailAlloc_4919_, 3, v_Y_4879_);
lean_ctor_set(v_reuseFailAlloc_4919_, 4, v_D_4880_);
lean_ctor_set(v_reuseFailAlloc_4919_, 5, v_M_4881_);
lean_ctor_set(v_reuseFailAlloc_4919_, 6, v_L_4882_);
lean_ctor_set(v_reuseFailAlloc_4919_, 7, v_d_4883_);
lean_ctor_set(v_reuseFailAlloc_4919_, 8, v_Q_4884_);
lean_ctor_set(v_reuseFailAlloc_4919_, 9, v_q_4885_);
lean_ctor_set(v_reuseFailAlloc_4919_, 10, v_w_4886_);
lean_ctor_set(v_reuseFailAlloc_4919_, 11, v_W_4887_);
lean_ctor_set(v_reuseFailAlloc_4919_, 12, v_E_4888_);
lean_ctor_set(v_reuseFailAlloc_4919_, 13, v_e_4889_);
lean_ctor_set(v_reuseFailAlloc_4919_, 14, v___x_4916_);
lean_ctor_set(v_reuseFailAlloc_4919_, 15, v_F_4890_);
lean_ctor_set(v_reuseFailAlloc_4919_, 16, v_a_4891_);
lean_ctor_set(v_reuseFailAlloc_4919_, 17, v_b_4892_);
lean_ctor_set(v_reuseFailAlloc_4919_, 18, v_B_4893_);
lean_ctor_set(v_reuseFailAlloc_4919_, 19, v_h_4894_);
lean_ctor_set(v_reuseFailAlloc_4919_, 20, v_K_4895_);
lean_ctor_set(v_reuseFailAlloc_4919_, 21, v_k_4896_);
lean_ctor_set(v_reuseFailAlloc_4919_, 22, v_H_4897_);
lean_ctor_set(v_reuseFailAlloc_4919_, 23, v_m_4898_);
lean_ctor_set(v_reuseFailAlloc_4919_, 24, v_s_4899_);
lean_ctor_set(v_reuseFailAlloc_4919_, 25, v_S_4900_);
lean_ctor_set(v_reuseFailAlloc_4919_, 26, v_A_4901_);
lean_ctor_set(v_reuseFailAlloc_4919_, 27, v_n_4902_);
lean_ctor_set(v_reuseFailAlloc_4919_, 28, v_N_4903_);
lean_ctor_set(v_reuseFailAlloc_4919_, 29, v_V_4904_);
lean_ctor_set(v_reuseFailAlloc_4919_, 30, v_z_4905_);
lean_ctor_set(v_reuseFailAlloc_4919_, 31, v_zabbrev_4906_);
lean_ctor_set(v_reuseFailAlloc_4919_, 32, v_v_4907_);
lean_ctor_set(v_reuseFailAlloc_4919_, 33, v_O_4908_);
lean_ctor_set(v_reuseFailAlloc_4919_, 34, v_X_4909_);
lean_ctor_set(v_reuseFailAlloc_4919_, 35, v_x_4910_);
lean_ctor_set(v_reuseFailAlloc_4919_, 36, v_Z_4911_);
v___x_4918_ = v_reuseFailAlloc_4919_;
goto v_reusejp_4917_;
}
v_reusejp_4917_:
{
return v___x_4918_;
}
}
}
}
}
case 15:
{
lean_object* v___x_4926_; uint8_t v_isShared_4927_; uint8_t v_isSharedCheck_4975_; 
v_isSharedCheck_4975_ = !lean_is_exclusive(v_modifier_4157_);
if (v_isSharedCheck_4975_ == 0)
{
lean_object* v_unused_4976_; 
v_unused_4976_ = lean_ctor_get(v_modifier_4157_, 0);
lean_dec(v_unused_4976_);
v___x_4926_ = v_modifier_4157_;
v_isShared_4927_ = v_isSharedCheck_4975_;
goto v_resetjp_4925_;
}
else
{
lean_dec(v_modifier_4157_);
v___x_4926_ = lean_box(0);
v_isShared_4927_ = v_isSharedCheck_4975_;
goto v_resetjp_4925_;
}
v_resetjp_4925_:
{
lean_object* v_G_4928_; lean_object* v_y_4929_; lean_object* v_u_4930_; lean_object* v_Y_4931_; lean_object* v_D_4932_; lean_object* v_M_4933_; lean_object* v_L_4934_; lean_object* v_d_4935_; lean_object* v_Q_4936_; lean_object* v_q_4937_; lean_object* v_w_4938_; lean_object* v_W_4939_; lean_object* v_E_4940_; lean_object* v_e_4941_; lean_object* v_c_4942_; lean_object* v_a_4943_; lean_object* v_b_4944_; lean_object* v_B_4945_; lean_object* v_h_4946_; lean_object* v_K_4947_; lean_object* v_k_4948_; lean_object* v_H_4949_; lean_object* v_m_4950_; lean_object* v_s_4951_; lean_object* v_S_4952_; lean_object* v_A_4953_; lean_object* v_n_4954_; lean_object* v_N_4955_; lean_object* v_V_4956_; lean_object* v_z_4957_; lean_object* v_zabbrev_4958_; lean_object* v_v_4959_; lean_object* v_O_4960_; lean_object* v_X_4961_; lean_object* v_x_4962_; lean_object* v_Z_4963_; lean_object* v___x_4965_; uint8_t v_isShared_4966_; uint8_t v_isSharedCheck_4973_; 
v_G_4928_ = lean_ctor_get(v_date_4156_, 0);
v_y_4929_ = lean_ctor_get(v_date_4156_, 1);
v_u_4930_ = lean_ctor_get(v_date_4156_, 2);
v_Y_4931_ = lean_ctor_get(v_date_4156_, 3);
v_D_4932_ = lean_ctor_get(v_date_4156_, 4);
v_M_4933_ = lean_ctor_get(v_date_4156_, 5);
v_L_4934_ = lean_ctor_get(v_date_4156_, 6);
v_d_4935_ = lean_ctor_get(v_date_4156_, 7);
v_Q_4936_ = lean_ctor_get(v_date_4156_, 8);
v_q_4937_ = lean_ctor_get(v_date_4156_, 9);
v_w_4938_ = lean_ctor_get(v_date_4156_, 10);
v_W_4939_ = lean_ctor_get(v_date_4156_, 11);
v_E_4940_ = lean_ctor_get(v_date_4156_, 12);
v_e_4941_ = lean_ctor_get(v_date_4156_, 13);
v_c_4942_ = lean_ctor_get(v_date_4156_, 14);
v_a_4943_ = lean_ctor_get(v_date_4156_, 16);
v_b_4944_ = lean_ctor_get(v_date_4156_, 17);
v_B_4945_ = lean_ctor_get(v_date_4156_, 18);
v_h_4946_ = lean_ctor_get(v_date_4156_, 19);
v_K_4947_ = lean_ctor_get(v_date_4156_, 20);
v_k_4948_ = lean_ctor_get(v_date_4156_, 21);
v_H_4949_ = lean_ctor_get(v_date_4156_, 22);
v_m_4950_ = lean_ctor_get(v_date_4156_, 23);
v_s_4951_ = lean_ctor_get(v_date_4156_, 24);
v_S_4952_ = lean_ctor_get(v_date_4156_, 25);
v_A_4953_ = lean_ctor_get(v_date_4156_, 26);
v_n_4954_ = lean_ctor_get(v_date_4156_, 27);
v_N_4955_ = lean_ctor_get(v_date_4156_, 28);
v_V_4956_ = lean_ctor_get(v_date_4156_, 29);
v_z_4957_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_4958_ = lean_ctor_get(v_date_4156_, 31);
v_v_4959_ = lean_ctor_get(v_date_4156_, 32);
v_O_4960_ = lean_ctor_get(v_date_4156_, 33);
v_X_4961_ = lean_ctor_get(v_date_4156_, 34);
v_x_4962_ = lean_ctor_get(v_date_4156_, 35);
v_Z_4963_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_4973_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_4973_ == 0)
{
lean_object* v_unused_4974_; 
v_unused_4974_ = lean_ctor_get(v_date_4156_, 15);
lean_dec(v_unused_4974_);
v___x_4965_ = v_date_4156_;
v_isShared_4966_ = v_isSharedCheck_4973_;
goto v_resetjp_4964_;
}
else
{
lean_inc(v_Z_4963_);
lean_inc(v_x_4962_);
lean_inc(v_X_4961_);
lean_inc(v_O_4960_);
lean_inc(v_v_4959_);
lean_inc(v_zabbrev_4958_);
lean_inc(v_z_4957_);
lean_inc(v_V_4956_);
lean_inc(v_N_4955_);
lean_inc(v_n_4954_);
lean_inc(v_A_4953_);
lean_inc(v_S_4952_);
lean_inc(v_s_4951_);
lean_inc(v_m_4950_);
lean_inc(v_H_4949_);
lean_inc(v_k_4948_);
lean_inc(v_K_4947_);
lean_inc(v_h_4946_);
lean_inc(v_B_4945_);
lean_inc(v_b_4944_);
lean_inc(v_a_4943_);
lean_inc(v_c_4942_);
lean_inc(v_e_4941_);
lean_inc(v_E_4940_);
lean_inc(v_W_4939_);
lean_inc(v_w_4938_);
lean_inc(v_q_4937_);
lean_inc(v_Q_4936_);
lean_inc(v_d_4935_);
lean_inc(v_L_4934_);
lean_inc(v_M_4933_);
lean_inc(v_D_4932_);
lean_inc(v_Y_4931_);
lean_inc(v_u_4930_);
lean_inc(v_y_4929_);
lean_inc(v_G_4928_);
lean_dec(v_date_4156_);
v___x_4965_ = lean_box(0);
v_isShared_4966_ = v_isSharedCheck_4973_;
goto v_resetjp_4964_;
}
v_resetjp_4964_:
{
lean_object* v___x_4968_; 
if (v_isShared_4927_ == 0)
{
lean_ctor_set_tag(v___x_4926_, 1);
lean_ctor_set(v___x_4926_, 0, v_data_4158_);
v___x_4968_ = v___x_4926_;
goto v_reusejp_4967_;
}
else
{
lean_object* v_reuseFailAlloc_4972_; 
v_reuseFailAlloc_4972_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4972_, 0, v_data_4158_);
v___x_4968_ = v_reuseFailAlloc_4972_;
goto v_reusejp_4967_;
}
v_reusejp_4967_:
{
lean_object* v___x_4970_; 
if (v_isShared_4966_ == 0)
{
lean_ctor_set(v___x_4965_, 15, v___x_4968_);
v___x_4970_ = v___x_4965_;
goto v_reusejp_4969_;
}
else
{
lean_object* v_reuseFailAlloc_4971_; 
v_reuseFailAlloc_4971_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_4971_, 0, v_G_4928_);
lean_ctor_set(v_reuseFailAlloc_4971_, 1, v_y_4929_);
lean_ctor_set(v_reuseFailAlloc_4971_, 2, v_u_4930_);
lean_ctor_set(v_reuseFailAlloc_4971_, 3, v_Y_4931_);
lean_ctor_set(v_reuseFailAlloc_4971_, 4, v_D_4932_);
lean_ctor_set(v_reuseFailAlloc_4971_, 5, v_M_4933_);
lean_ctor_set(v_reuseFailAlloc_4971_, 6, v_L_4934_);
lean_ctor_set(v_reuseFailAlloc_4971_, 7, v_d_4935_);
lean_ctor_set(v_reuseFailAlloc_4971_, 8, v_Q_4936_);
lean_ctor_set(v_reuseFailAlloc_4971_, 9, v_q_4937_);
lean_ctor_set(v_reuseFailAlloc_4971_, 10, v_w_4938_);
lean_ctor_set(v_reuseFailAlloc_4971_, 11, v_W_4939_);
lean_ctor_set(v_reuseFailAlloc_4971_, 12, v_E_4940_);
lean_ctor_set(v_reuseFailAlloc_4971_, 13, v_e_4941_);
lean_ctor_set(v_reuseFailAlloc_4971_, 14, v_c_4942_);
lean_ctor_set(v_reuseFailAlloc_4971_, 15, v___x_4968_);
lean_ctor_set(v_reuseFailAlloc_4971_, 16, v_a_4943_);
lean_ctor_set(v_reuseFailAlloc_4971_, 17, v_b_4944_);
lean_ctor_set(v_reuseFailAlloc_4971_, 18, v_B_4945_);
lean_ctor_set(v_reuseFailAlloc_4971_, 19, v_h_4946_);
lean_ctor_set(v_reuseFailAlloc_4971_, 20, v_K_4947_);
lean_ctor_set(v_reuseFailAlloc_4971_, 21, v_k_4948_);
lean_ctor_set(v_reuseFailAlloc_4971_, 22, v_H_4949_);
lean_ctor_set(v_reuseFailAlloc_4971_, 23, v_m_4950_);
lean_ctor_set(v_reuseFailAlloc_4971_, 24, v_s_4951_);
lean_ctor_set(v_reuseFailAlloc_4971_, 25, v_S_4952_);
lean_ctor_set(v_reuseFailAlloc_4971_, 26, v_A_4953_);
lean_ctor_set(v_reuseFailAlloc_4971_, 27, v_n_4954_);
lean_ctor_set(v_reuseFailAlloc_4971_, 28, v_N_4955_);
lean_ctor_set(v_reuseFailAlloc_4971_, 29, v_V_4956_);
lean_ctor_set(v_reuseFailAlloc_4971_, 30, v_z_4957_);
lean_ctor_set(v_reuseFailAlloc_4971_, 31, v_zabbrev_4958_);
lean_ctor_set(v_reuseFailAlloc_4971_, 32, v_v_4959_);
lean_ctor_set(v_reuseFailAlloc_4971_, 33, v_O_4960_);
lean_ctor_set(v_reuseFailAlloc_4971_, 34, v_X_4961_);
lean_ctor_set(v_reuseFailAlloc_4971_, 35, v_x_4962_);
lean_ctor_set(v_reuseFailAlloc_4971_, 36, v_Z_4963_);
v___x_4970_ = v_reuseFailAlloc_4971_;
goto v_reusejp_4969_;
}
v_reusejp_4969_:
{
return v___x_4970_;
}
}
}
}
}
case 16:
{
lean_object* v_G_4977_; lean_object* v_y_4978_; lean_object* v_u_4979_; lean_object* v_Y_4980_; lean_object* v_D_4981_; lean_object* v_M_4982_; lean_object* v_L_4983_; lean_object* v_d_4984_; lean_object* v_Q_4985_; lean_object* v_q_4986_; lean_object* v_w_4987_; lean_object* v_W_4988_; lean_object* v_E_4989_; lean_object* v_e_4990_; lean_object* v_c_4991_; lean_object* v_F_4992_; lean_object* v_b_4993_; lean_object* v_B_4994_; lean_object* v_h_4995_; lean_object* v_K_4996_; lean_object* v_k_4997_; lean_object* v_H_4998_; lean_object* v_m_4999_; lean_object* v_s_5000_; lean_object* v_S_5001_; lean_object* v_A_5002_; lean_object* v_n_5003_; lean_object* v_N_5004_; lean_object* v_V_5005_; lean_object* v_z_5006_; lean_object* v_zabbrev_5007_; lean_object* v_v_5008_; lean_object* v_O_5009_; lean_object* v_X_5010_; lean_object* v_x_5011_; lean_object* v_Z_5012_; lean_object* v___x_5014_; uint8_t v_isShared_5015_; uint8_t v_isSharedCheck_5020_; 
lean_dec_ref_known(v_modifier_4157_, 0);
v_G_4977_ = lean_ctor_get(v_date_4156_, 0);
v_y_4978_ = lean_ctor_get(v_date_4156_, 1);
v_u_4979_ = lean_ctor_get(v_date_4156_, 2);
v_Y_4980_ = lean_ctor_get(v_date_4156_, 3);
v_D_4981_ = lean_ctor_get(v_date_4156_, 4);
v_M_4982_ = lean_ctor_get(v_date_4156_, 5);
v_L_4983_ = lean_ctor_get(v_date_4156_, 6);
v_d_4984_ = lean_ctor_get(v_date_4156_, 7);
v_Q_4985_ = lean_ctor_get(v_date_4156_, 8);
v_q_4986_ = lean_ctor_get(v_date_4156_, 9);
v_w_4987_ = lean_ctor_get(v_date_4156_, 10);
v_W_4988_ = lean_ctor_get(v_date_4156_, 11);
v_E_4989_ = lean_ctor_get(v_date_4156_, 12);
v_e_4990_ = lean_ctor_get(v_date_4156_, 13);
v_c_4991_ = lean_ctor_get(v_date_4156_, 14);
v_F_4992_ = lean_ctor_get(v_date_4156_, 15);
v_b_4993_ = lean_ctor_get(v_date_4156_, 17);
v_B_4994_ = lean_ctor_get(v_date_4156_, 18);
v_h_4995_ = lean_ctor_get(v_date_4156_, 19);
v_K_4996_ = lean_ctor_get(v_date_4156_, 20);
v_k_4997_ = lean_ctor_get(v_date_4156_, 21);
v_H_4998_ = lean_ctor_get(v_date_4156_, 22);
v_m_4999_ = lean_ctor_get(v_date_4156_, 23);
v_s_5000_ = lean_ctor_get(v_date_4156_, 24);
v_S_5001_ = lean_ctor_get(v_date_4156_, 25);
v_A_5002_ = lean_ctor_get(v_date_4156_, 26);
v_n_5003_ = lean_ctor_get(v_date_4156_, 27);
v_N_5004_ = lean_ctor_get(v_date_4156_, 28);
v_V_5005_ = lean_ctor_get(v_date_4156_, 29);
v_z_5006_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_5007_ = lean_ctor_get(v_date_4156_, 31);
v_v_5008_ = lean_ctor_get(v_date_4156_, 32);
v_O_5009_ = lean_ctor_get(v_date_4156_, 33);
v_X_5010_ = lean_ctor_get(v_date_4156_, 34);
v_x_5011_ = lean_ctor_get(v_date_4156_, 35);
v_Z_5012_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_5020_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_5020_ == 0)
{
lean_object* v_unused_5021_; 
v_unused_5021_ = lean_ctor_get(v_date_4156_, 16);
lean_dec(v_unused_5021_);
v___x_5014_ = v_date_4156_;
v_isShared_5015_ = v_isSharedCheck_5020_;
goto v_resetjp_5013_;
}
else
{
lean_inc(v_Z_5012_);
lean_inc(v_x_5011_);
lean_inc(v_X_5010_);
lean_inc(v_O_5009_);
lean_inc(v_v_5008_);
lean_inc(v_zabbrev_5007_);
lean_inc(v_z_5006_);
lean_inc(v_V_5005_);
lean_inc(v_N_5004_);
lean_inc(v_n_5003_);
lean_inc(v_A_5002_);
lean_inc(v_S_5001_);
lean_inc(v_s_5000_);
lean_inc(v_m_4999_);
lean_inc(v_H_4998_);
lean_inc(v_k_4997_);
lean_inc(v_K_4996_);
lean_inc(v_h_4995_);
lean_inc(v_B_4994_);
lean_inc(v_b_4993_);
lean_inc(v_F_4992_);
lean_inc(v_c_4991_);
lean_inc(v_e_4990_);
lean_inc(v_E_4989_);
lean_inc(v_W_4988_);
lean_inc(v_w_4987_);
lean_inc(v_q_4986_);
lean_inc(v_Q_4985_);
lean_inc(v_d_4984_);
lean_inc(v_L_4983_);
lean_inc(v_M_4982_);
lean_inc(v_D_4981_);
lean_inc(v_Y_4980_);
lean_inc(v_u_4979_);
lean_inc(v_y_4978_);
lean_inc(v_G_4977_);
lean_dec(v_date_4156_);
v___x_5014_ = lean_box(0);
v_isShared_5015_ = v_isSharedCheck_5020_;
goto v_resetjp_5013_;
}
v_resetjp_5013_:
{
lean_object* v___x_5016_; lean_object* v___x_5018_; 
v___x_5016_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5016_, 0, v_data_4158_);
if (v_isShared_5015_ == 0)
{
lean_ctor_set(v___x_5014_, 16, v___x_5016_);
v___x_5018_ = v___x_5014_;
goto v_reusejp_5017_;
}
else
{
lean_object* v_reuseFailAlloc_5019_; 
v_reuseFailAlloc_5019_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_5019_, 0, v_G_4977_);
lean_ctor_set(v_reuseFailAlloc_5019_, 1, v_y_4978_);
lean_ctor_set(v_reuseFailAlloc_5019_, 2, v_u_4979_);
lean_ctor_set(v_reuseFailAlloc_5019_, 3, v_Y_4980_);
lean_ctor_set(v_reuseFailAlloc_5019_, 4, v_D_4981_);
lean_ctor_set(v_reuseFailAlloc_5019_, 5, v_M_4982_);
lean_ctor_set(v_reuseFailAlloc_5019_, 6, v_L_4983_);
lean_ctor_set(v_reuseFailAlloc_5019_, 7, v_d_4984_);
lean_ctor_set(v_reuseFailAlloc_5019_, 8, v_Q_4985_);
lean_ctor_set(v_reuseFailAlloc_5019_, 9, v_q_4986_);
lean_ctor_set(v_reuseFailAlloc_5019_, 10, v_w_4987_);
lean_ctor_set(v_reuseFailAlloc_5019_, 11, v_W_4988_);
lean_ctor_set(v_reuseFailAlloc_5019_, 12, v_E_4989_);
lean_ctor_set(v_reuseFailAlloc_5019_, 13, v_e_4990_);
lean_ctor_set(v_reuseFailAlloc_5019_, 14, v_c_4991_);
lean_ctor_set(v_reuseFailAlloc_5019_, 15, v_F_4992_);
lean_ctor_set(v_reuseFailAlloc_5019_, 16, v___x_5016_);
lean_ctor_set(v_reuseFailAlloc_5019_, 17, v_b_4993_);
lean_ctor_set(v_reuseFailAlloc_5019_, 18, v_B_4994_);
lean_ctor_set(v_reuseFailAlloc_5019_, 19, v_h_4995_);
lean_ctor_set(v_reuseFailAlloc_5019_, 20, v_K_4996_);
lean_ctor_set(v_reuseFailAlloc_5019_, 21, v_k_4997_);
lean_ctor_set(v_reuseFailAlloc_5019_, 22, v_H_4998_);
lean_ctor_set(v_reuseFailAlloc_5019_, 23, v_m_4999_);
lean_ctor_set(v_reuseFailAlloc_5019_, 24, v_s_5000_);
lean_ctor_set(v_reuseFailAlloc_5019_, 25, v_S_5001_);
lean_ctor_set(v_reuseFailAlloc_5019_, 26, v_A_5002_);
lean_ctor_set(v_reuseFailAlloc_5019_, 27, v_n_5003_);
lean_ctor_set(v_reuseFailAlloc_5019_, 28, v_N_5004_);
lean_ctor_set(v_reuseFailAlloc_5019_, 29, v_V_5005_);
lean_ctor_set(v_reuseFailAlloc_5019_, 30, v_z_5006_);
lean_ctor_set(v_reuseFailAlloc_5019_, 31, v_zabbrev_5007_);
lean_ctor_set(v_reuseFailAlloc_5019_, 32, v_v_5008_);
lean_ctor_set(v_reuseFailAlloc_5019_, 33, v_O_5009_);
lean_ctor_set(v_reuseFailAlloc_5019_, 34, v_X_5010_);
lean_ctor_set(v_reuseFailAlloc_5019_, 35, v_x_5011_);
lean_ctor_set(v_reuseFailAlloc_5019_, 36, v_Z_5012_);
v___x_5018_ = v_reuseFailAlloc_5019_;
goto v_reusejp_5017_;
}
v_reusejp_5017_:
{
return v___x_5018_;
}
}
}
case 17:
{
lean_object* v_G_5022_; lean_object* v_y_5023_; lean_object* v_u_5024_; lean_object* v_Y_5025_; lean_object* v_D_5026_; lean_object* v_M_5027_; lean_object* v_L_5028_; lean_object* v_d_5029_; lean_object* v_Q_5030_; lean_object* v_q_5031_; lean_object* v_w_5032_; lean_object* v_W_5033_; lean_object* v_E_5034_; lean_object* v_e_5035_; lean_object* v_c_5036_; lean_object* v_F_5037_; lean_object* v_a_5038_; lean_object* v_B_5039_; lean_object* v_h_5040_; lean_object* v_K_5041_; lean_object* v_k_5042_; lean_object* v_H_5043_; lean_object* v_m_5044_; lean_object* v_s_5045_; lean_object* v_S_5046_; lean_object* v_A_5047_; lean_object* v_n_5048_; lean_object* v_N_5049_; lean_object* v_V_5050_; lean_object* v_z_5051_; lean_object* v_zabbrev_5052_; lean_object* v_v_5053_; lean_object* v_O_5054_; lean_object* v_X_5055_; lean_object* v_x_5056_; lean_object* v_Z_5057_; lean_object* v___x_5059_; uint8_t v_isShared_5060_; uint8_t v_isSharedCheck_5065_; 
lean_dec_ref_known(v_modifier_4157_, 0);
v_G_5022_ = lean_ctor_get(v_date_4156_, 0);
v_y_5023_ = lean_ctor_get(v_date_4156_, 1);
v_u_5024_ = lean_ctor_get(v_date_4156_, 2);
v_Y_5025_ = lean_ctor_get(v_date_4156_, 3);
v_D_5026_ = lean_ctor_get(v_date_4156_, 4);
v_M_5027_ = lean_ctor_get(v_date_4156_, 5);
v_L_5028_ = lean_ctor_get(v_date_4156_, 6);
v_d_5029_ = lean_ctor_get(v_date_4156_, 7);
v_Q_5030_ = lean_ctor_get(v_date_4156_, 8);
v_q_5031_ = lean_ctor_get(v_date_4156_, 9);
v_w_5032_ = lean_ctor_get(v_date_4156_, 10);
v_W_5033_ = lean_ctor_get(v_date_4156_, 11);
v_E_5034_ = lean_ctor_get(v_date_4156_, 12);
v_e_5035_ = lean_ctor_get(v_date_4156_, 13);
v_c_5036_ = lean_ctor_get(v_date_4156_, 14);
v_F_5037_ = lean_ctor_get(v_date_4156_, 15);
v_a_5038_ = lean_ctor_get(v_date_4156_, 16);
v_B_5039_ = lean_ctor_get(v_date_4156_, 18);
v_h_5040_ = lean_ctor_get(v_date_4156_, 19);
v_K_5041_ = lean_ctor_get(v_date_4156_, 20);
v_k_5042_ = lean_ctor_get(v_date_4156_, 21);
v_H_5043_ = lean_ctor_get(v_date_4156_, 22);
v_m_5044_ = lean_ctor_get(v_date_4156_, 23);
v_s_5045_ = lean_ctor_get(v_date_4156_, 24);
v_S_5046_ = lean_ctor_get(v_date_4156_, 25);
v_A_5047_ = lean_ctor_get(v_date_4156_, 26);
v_n_5048_ = lean_ctor_get(v_date_4156_, 27);
v_N_5049_ = lean_ctor_get(v_date_4156_, 28);
v_V_5050_ = lean_ctor_get(v_date_4156_, 29);
v_z_5051_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_5052_ = lean_ctor_get(v_date_4156_, 31);
v_v_5053_ = lean_ctor_get(v_date_4156_, 32);
v_O_5054_ = lean_ctor_get(v_date_4156_, 33);
v_X_5055_ = lean_ctor_get(v_date_4156_, 34);
v_x_5056_ = lean_ctor_get(v_date_4156_, 35);
v_Z_5057_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_5065_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_5065_ == 0)
{
lean_object* v_unused_5066_; 
v_unused_5066_ = lean_ctor_get(v_date_4156_, 17);
lean_dec(v_unused_5066_);
v___x_5059_ = v_date_4156_;
v_isShared_5060_ = v_isSharedCheck_5065_;
goto v_resetjp_5058_;
}
else
{
lean_inc(v_Z_5057_);
lean_inc(v_x_5056_);
lean_inc(v_X_5055_);
lean_inc(v_O_5054_);
lean_inc(v_v_5053_);
lean_inc(v_zabbrev_5052_);
lean_inc(v_z_5051_);
lean_inc(v_V_5050_);
lean_inc(v_N_5049_);
lean_inc(v_n_5048_);
lean_inc(v_A_5047_);
lean_inc(v_S_5046_);
lean_inc(v_s_5045_);
lean_inc(v_m_5044_);
lean_inc(v_H_5043_);
lean_inc(v_k_5042_);
lean_inc(v_K_5041_);
lean_inc(v_h_5040_);
lean_inc(v_B_5039_);
lean_inc(v_a_5038_);
lean_inc(v_F_5037_);
lean_inc(v_c_5036_);
lean_inc(v_e_5035_);
lean_inc(v_E_5034_);
lean_inc(v_W_5033_);
lean_inc(v_w_5032_);
lean_inc(v_q_5031_);
lean_inc(v_Q_5030_);
lean_inc(v_d_5029_);
lean_inc(v_L_5028_);
lean_inc(v_M_5027_);
lean_inc(v_D_5026_);
lean_inc(v_Y_5025_);
lean_inc(v_u_5024_);
lean_inc(v_y_5023_);
lean_inc(v_G_5022_);
lean_dec(v_date_4156_);
v___x_5059_ = lean_box(0);
v_isShared_5060_ = v_isSharedCheck_5065_;
goto v_resetjp_5058_;
}
v_resetjp_5058_:
{
lean_object* v___x_5061_; lean_object* v___x_5063_; 
v___x_5061_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5061_, 0, v_data_4158_);
if (v_isShared_5060_ == 0)
{
lean_ctor_set(v___x_5059_, 17, v___x_5061_);
v___x_5063_ = v___x_5059_;
goto v_reusejp_5062_;
}
else
{
lean_object* v_reuseFailAlloc_5064_; 
v_reuseFailAlloc_5064_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_5064_, 0, v_G_5022_);
lean_ctor_set(v_reuseFailAlloc_5064_, 1, v_y_5023_);
lean_ctor_set(v_reuseFailAlloc_5064_, 2, v_u_5024_);
lean_ctor_set(v_reuseFailAlloc_5064_, 3, v_Y_5025_);
lean_ctor_set(v_reuseFailAlloc_5064_, 4, v_D_5026_);
lean_ctor_set(v_reuseFailAlloc_5064_, 5, v_M_5027_);
lean_ctor_set(v_reuseFailAlloc_5064_, 6, v_L_5028_);
lean_ctor_set(v_reuseFailAlloc_5064_, 7, v_d_5029_);
lean_ctor_set(v_reuseFailAlloc_5064_, 8, v_Q_5030_);
lean_ctor_set(v_reuseFailAlloc_5064_, 9, v_q_5031_);
lean_ctor_set(v_reuseFailAlloc_5064_, 10, v_w_5032_);
lean_ctor_set(v_reuseFailAlloc_5064_, 11, v_W_5033_);
lean_ctor_set(v_reuseFailAlloc_5064_, 12, v_E_5034_);
lean_ctor_set(v_reuseFailAlloc_5064_, 13, v_e_5035_);
lean_ctor_set(v_reuseFailAlloc_5064_, 14, v_c_5036_);
lean_ctor_set(v_reuseFailAlloc_5064_, 15, v_F_5037_);
lean_ctor_set(v_reuseFailAlloc_5064_, 16, v_a_5038_);
lean_ctor_set(v_reuseFailAlloc_5064_, 17, v___x_5061_);
lean_ctor_set(v_reuseFailAlloc_5064_, 18, v_B_5039_);
lean_ctor_set(v_reuseFailAlloc_5064_, 19, v_h_5040_);
lean_ctor_set(v_reuseFailAlloc_5064_, 20, v_K_5041_);
lean_ctor_set(v_reuseFailAlloc_5064_, 21, v_k_5042_);
lean_ctor_set(v_reuseFailAlloc_5064_, 22, v_H_5043_);
lean_ctor_set(v_reuseFailAlloc_5064_, 23, v_m_5044_);
lean_ctor_set(v_reuseFailAlloc_5064_, 24, v_s_5045_);
lean_ctor_set(v_reuseFailAlloc_5064_, 25, v_S_5046_);
lean_ctor_set(v_reuseFailAlloc_5064_, 26, v_A_5047_);
lean_ctor_set(v_reuseFailAlloc_5064_, 27, v_n_5048_);
lean_ctor_set(v_reuseFailAlloc_5064_, 28, v_N_5049_);
lean_ctor_set(v_reuseFailAlloc_5064_, 29, v_V_5050_);
lean_ctor_set(v_reuseFailAlloc_5064_, 30, v_z_5051_);
lean_ctor_set(v_reuseFailAlloc_5064_, 31, v_zabbrev_5052_);
lean_ctor_set(v_reuseFailAlloc_5064_, 32, v_v_5053_);
lean_ctor_set(v_reuseFailAlloc_5064_, 33, v_O_5054_);
lean_ctor_set(v_reuseFailAlloc_5064_, 34, v_X_5055_);
lean_ctor_set(v_reuseFailAlloc_5064_, 35, v_x_5056_);
lean_ctor_set(v_reuseFailAlloc_5064_, 36, v_Z_5057_);
v___x_5063_ = v_reuseFailAlloc_5064_;
goto v_reusejp_5062_;
}
v_reusejp_5062_:
{
return v___x_5063_;
}
}
}
case 18:
{
lean_object* v_G_5067_; lean_object* v_y_5068_; lean_object* v_u_5069_; lean_object* v_Y_5070_; lean_object* v_D_5071_; lean_object* v_M_5072_; lean_object* v_L_5073_; lean_object* v_d_5074_; lean_object* v_Q_5075_; lean_object* v_q_5076_; lean_object* v_w_5077_; lean_object* v_W_5078_; lean_object* v_E_5079_; lean_object* v_e_5080_; lean_object* v_c_5081_; lean_object* v_F_5082_; lean_object* v_a_5083_; lean_object* v_b_5084_; lean_object* v_h_5085_; lean_object* v_K_5086_; lean_object* v_k_5087_; lean_object* v_H_5088_; lean_object* v_m_5089_; lean_object* v_s_5090_; lean_object* v_S_5091_; lean_object* v_A_5092_; lean_object* v_n_5093_; lean_object* v_N_5094_; lean_object* v_V_5095_; lean_object* v_z_5096_; lean_object* v_zabbrev_5097_; lean_object* v_v_5098_; lean_object* v_O_5099_; lean_object* v_X_5100_; lean_object* v_x_5101_; lean_object* v_Z_5102_; lean_object* v___x_5104_; uint8_t v_isShared_5105_; uint8_t v_isSharedCheck_5110_; 
lean_dec_ref_known(v_modifier_4157_, 0);
v_G_5067_ = lean_ctor_get(v_date_4156_, 0);
v_y_5068_ = lean_ctor_get(v_date_4156_, 1);
v_u_5069_ = lean_ctor_get(v_date_4156_, 2);
v_Y_5070_ = lean_ctor_get(v_date_4156_, 3);
v_D_5071_ = lean_ctor_get(v_date_4156_, 4);
v_M_5072_ = lean_ctor_get(v_date_4156_, 5);
v_L_5073_ = lean_ctor_get(v_date_4156_, 6);
v_d_5074_ = lean_ctor_get(v_date_4156_, 7);
v_Q_5075_ = lean_ctor_get(v_date_4156_, 8);
v_q_5076_ = lean_ctor_get(v_date_4156_, 9);
v_w_5077_ = lean_ctor_get(v_date_4156_, 10);
v_W_5078_ = lean_ctor_get(v_date_4156_, 11);
v_E_5079_ = lean_ctor_get(v_date_4156_, 12);
v_e_5080_ = lean_ctor_get(v_date_4156_, 13);
v_c_5081_ = lean_ctor_get(v_date_4156_, 14);
v_F_5082_ = lean_ctor_get(v_date_4156_, 15);
v_a_5083_ = lean_ctor_get(v_date_4156_, 16);
v_b_5084_ = lean_ctor_get(v_date_4156_, 17);
v_h_5085_ = lean_ctor_get(v_date_4156_, 19);
v_K_5086_ = lean_ctor_get(v_date_4156_, 20);
v_k_5087_ = lean_ctor_get(v_date_4156_, 21);
v_H_5088_ = lean_ctor_get(v_date_4156_, 22);
v_m_5089_ = lean_ctor_get(v_date_4156_, 23);
v_s_5090_ = lean_ctor_get(v_date_4156_, 24);
v_S_5091_ = lean_ctor_get(v_date_4156_, 25);
v_A_5092_ = lean_ctor_get(v_date_4156_, 26);
v_n_5093_ = lean_ctor_get(v_date_4156_, 27);
v_N_5094_ = lean_ctor_get(v_date_4156_, 28);
v_V_5095_ = lean_ctor_get(v_date_4156_, 29);
v_z_5096_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_5097_ = lean_ctor_get(v_date_4156_, 31);
v_v_5098_ = lean_ctor_get(v_date_4156_, 32);
v_O_5099_ = lean_ctor_get(v_date_4156_, 33);
v_X_5100_ = lean_ctor_get(v_date_4156_, 34);
v_x_5101_ = lean_ctor_get(v_date_4156_, 35);
v_Z_5102_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_5110_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_5110_ == 0)
{
lean_object* v_unused_5111_; 
v_unused_5111_ = lean_ctor_get(v_date_4156_, 18);
lean_dec(v_unused_5111_);
v___x_5104_ = v_date_4156_;
v_isShared_5105_ = v_isSharedCheck_5110_;
goto v_resetjp_5103_;
}
else
{
lean_inc(v_Z_5102_);
lean_inc(v_x_5101_);
lean_inc(v_X_5100_);
lean_inc(v_O_5099_);
lean_inc(v_v_5098_);
lean_inc(v_zabbrev_5097_);
lean_inc(v_z_5096_);
lean_inc(v_V_5095_);
lean_inc(v_N_5094_);
lean_inc(v_n_5093_);
lean_inc(v_A_5092_);
lean_inc(v_S_5091_);
lean_inc(v_s_5090_);
lean_inc(v_m_5089_);
lean_inc(v_H_5088_);
lean_inc(v_k_5087_);
lean_inc(v_K_5086_);
lean_inc(v_h_5085_);
lean_inc(v_b_5084_);
lean_inc(v_a_5083_);
lean_inc(v_F_5082_);
lean_inc(v_c_5081_);
lean_inc(v_e_5080_);
lean_inc(v_E_5079_);
lean_inc(v_W_5078_);
lean_inc(v_w_5077_);
lean_inc(v_q_5076_);
lean_inc(v_Q_5075_);
lean_inc(v_d_5074_);
lean_inc(v_L_5073_);
lean_inc(v_M_5072_);
lean_inc(v_D_5071_);
lean_inc(v_Y_5070_);
lean_inc(v_u_5069_);
lean_inc(v_y_5068_);
lean_inc(v_G_5067_);
lean_dec(v_date_4156_);
v___x_5104_ = lean_box(0);
v_isShared_5105_ = v_isSharedCheck_5110_;
goto v_resetjp_5103_;
}
v_resetjp_5103_:
{
lean_object* v___x_5106_; lean_object* v___x_5108_; 
v___x_5106_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5106_, 0, v_data_4158_);
if (v_isShared_5105_ == 0)
{
lean_ctor_set(v___x_5104_, 18, v___x_5106_);
v___x_5108_ = v___x_5104_;
goto v_reusejp_5107_;
}
else
{
lean_object* v_reuseFailAlloc_5109_; 
v_reuseFailAlloc_5109_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_5109_, 0, v_G_5067_);
lean_ctor_set(v_reuseFailAlloc_5109_, 1, v_y_5068_);
lean_ctor_set(v_reuseFailAlloc_5109_, 2, v_u_5069_);
lean_ctor_set(v_reuseFailAlloc_5109_, 3, v_Y_5070_);
lean_ctor_set(v_reuseFailAlloc_5109_, 4, v_D_5071_);
lean_ctor_set(v_reuseFailAlloc_5109_, 5, v_M_5072_);
lean_ctor_set(v_reuseFailAlloc_5109_, 6, v_L_5073_);
lean_ctor_set(v_reuseFailAlloc_5109_, 7, v_d_5074_);
lean_ctor_set(v_reuseFailAlloc_5109_, 8, v_Q_5075_);
lean_ctor_set(v_reuseFailAlloc_5109_, 9, v_q_5076_);
lean_ctor_set(v_reuseFailAlloc_5109_, 10, v_w_5077_);
lean_ctor_set(v_reuseFailAlloc_5109_, 11, v_W_5078_);
lean_ctor_set(v_reuseFailAlloc_5109_, 12, v_E_5079_);
lean_ctor_set(v_reuseFailAlloc_5109_, 13, v_e_5080_);
lean_ctor_set(v_reuseFailAlloc_5109_, 14, v_c_5081_);
lean_ctor_set(v_reuseFailAlloc_5109_, 15, v_F_5082_);
lean_ctor_set(v_reuseFailAlloc_5109_, 16, v_a_5083_);
lean_ctor_set(v_reuseFailAlloc_5109_, 17, v_b_5084_);
lean_ctor_set(v_reuseFailAlloc_5109_, 18, v___x_5106_);
lean_ctor_set(v_reuseFailAlloc_5109_, 19, v_h_5085_);
lean_ctor_set(v_reuseFailAlloc_5109_, 20, v_K_5086_);
lean_ctor_set(v_reuseFailAlloc_5109_, 21, v_k_5087_);
lean_ctor_set(v_reuseFailAlloc_5109_, 22, v_H_5088_);
lean_ctor_set(v_reuseFailAlloc_5109_, 23, v_m_5089_);
lean_ctor_set(v_reuseFailAlloc_5109_, 24, v_s_5090_);
lean_ctor_set(v_reuseFailAlloc_5109_, 25, v_S_5091_);
lean_ctor_set(v_reuseFailAlloc_5109_, 26, v_A_5092_);
lean_ctor_set(v_reuseFailAlloc_5109_, 27, v_n_5093_);
lean_ctor_set(v_reuseFailAlloc_5109_, 28, v_N_5094_);
lean_ctor_set(v_reuseFailAlloc_5109_, 29, v_V_5095_);
lean_ctor_set(v_reuseFailAlloc_5109_, 30, v_z_5096_);
lean_ctor_set(v_reuseFailAlloc_5109_, 31, v_zabbrev_5097_);
lean_ctor_set(v_reuseFailAlloc_5109_, 32, v_v_5098_);
lean_ctor_set(v_reuseFailAlloc_5109_, 33, v_O_5099_);
lean_ctor_set(v_reuseFailAlloc_5109_, 34, v_X_5100_);
lean_ctor_set(v_reuseFailAlloc_5109_, 35, v_x_5101_);
lean_ctor_set(v_reuseFailAlloc_5109_, 36, v_Z_5102_);
v___x_5108_ = v_reuseFailAlloc_5109_;
goto v_reusejp_5107_;
}
v_reusejp_5107_:
{
return v___x_5108_;
}
}
}
case 19:
{
lean_object* v___x_5113_; uint8_t v_isShared_5114_; uint8_t v_isSharedCheck_5162_; 
v_isSharedCheck_5162_ = !lean_is_exclusive(v_modifier_4157_);
if (v_isSharedCheck_5162_ == 0)
{
lean_object* v_unused_5163_; 
v_unused_5163_ = lean_ctor_get(v_modifier_4157_, 0);
lean_dec(v_unused_5163_);
v___x_5113_ = v_modifier_4157_;
v_isShared_5114_ = v_isSharedCheck_5162_;
goto v_resetjp_5112_;
}
else
{
lean_dec(v_modifier_4157_);
v___x_5113_ = lean_box(0);
v_isShared_5114_ = v_isSharedCheck_5162_;
goto v_resetjp_5112_;
}
v_resetjp_5112_:
{
lean_object* v_G_5115_; lean_object* v_y_5116_; lean_object* v_u_5117_; lean_object* v_Y_5118_; lean_object* v_D_5119_; lean_object* v_M_5120_; lean_object* v_L_5121_; lean_object* v_d_5122_; lean_object* v_Q_5123_; lean_object* v_q_5124_; lean_object* v_w_5125_; lean_object* v_W_5126_; lean_object* v_E_5127_; lean_object* v_e_5128_; lean_object* v_c_5129_; lean_object* v_F_5130_; lean_object* v_a_5131_; lean_object* v_b_5132_; lean_object* v_B_5133_; lean_object* v_K_5134_; lean_object* v_k_5135_; lean_object* v_H_5136_; lean_object* v_m_5137_; lean_object* v_s_5138_; lean_object* v_S_5139_; lean_object* v_A_5140_; lean_object* v_n_5141_; lean_object* v_N_5142_; lean_object* v_V_5143_; lean_object* v_z_5144_; lean_object* v_zabbrev_5145_; lean_object* v_v_5146_; lean_object* v_O_5147_; lean_object* v_X_5148_; lean_object* v_x_5149_; lean_object* v_Z_5150_; lean_object* v___x_5152_; uint8_t v_isShared_5153_; uint8_t v_isSharedCheck_5160_; 
v_G_5115_ = lean_ctor_get(v_date_4156_, 0);
v_y_5116_ = lean_ctor_get(v_date_4156_, 1);
v_u_5117_ = lean_ctor_get(v_date_4156_, 2);
v_Y_5118_ = lean_ctor_get(v_date_4156_, 3);
v_D_5119_ = lean_ctor_get(v_date_4156_, 4);
v_M_5120_ = lean_ctor_get(v_date_4156_, 5);
v_L_5121_ = lean_ctor_get(v_date_4156_, 6);
v_d_5122_ = lean_ctor_get(v_date_4156_, 7);
v_Q_5123_ = lean_ctor_get(v_date_4156_, 8);
v_q_5124_ = lean_ctor_get(v_date_4156_, 9);
v_w_5125_ = lean_ctor_get(v_date_4156_, 10);
v_W_5126_ = lean_ctor_get(v_date_4156_, 11);
v_E_5127_ = lean_ctor_get(v_date_4156_, 12);
v_e_5128_ = lean_ctor_get(v_date_4156_, 13);
v_c_5129_ = lean_ctor_get(v_date_4156_, 14);
v_F_5130_ = lean_ctor_get(v_date_4156_, 15);
v_a_5131_ = lean_ctor_get(v_date_4156_, 16);
v_b_5132_ = lean_ctor_get(v_date_4156_, 17);
v_B_5133_ = lean_ctor_get(v_date_4156_, 18);
v_K_5134_ = lean_ctor_get(v_date_4156_, 20);
v_k_5135_ = lean_ctor_get(v_date_4156_, 21);
v_H_5136_ = lean_ctor_get(v_date_4156_, 22);
v_m_5137_ = lean_ctor_get(v_date_4156_, 23);
v_s_5138_ = lean_ctor_get(v_date_4156_, 24);
v_S_5139_ = lean_ctor_get(v_date_4156_, 25);
v_A_5140_ = lean_ctor_get(v_date_4156_, 26);
v_n_5141_ = lean_ctor_get(v_date_4156_, 27);
v_N_5142_ = lean_ctor_get(v_date_4156_, 28);
v_V_5143_ = lean_ctor_get(v_date_4156_, 29);
v_z_5144_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_5145_ = lean_ctor_get(v_date_4156_, 31);
v_v_5146_ = lean_ctor_get(v_date_4156_, 32);
v_O_5147_ = lean_ctor_get(v_date_4156_, 33);
v_X_5148_ = lean_ctor_get(v_date_4156_, 34);
v_x_5149_ = lean_ctor_get(v_date_4156_, 35);
v_Z_5150_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_5160_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_5160_ == 0)
{
lean_object* v_unused_5161_; 
v_unused_5161_ = lean_ctor_get(v_date_4156_, 19);
lean_dec(v_unused_5161_);
v___x_5152_ = v_date_4156_;
v_isShared_5153_ = v_isSharedCheck_5160_;
goto v_resetjp_5151_;
}
else
{
lean_inc(v_Z_5150_);
lean_inc(v_x_5149_);
lean_inc(v_X_5148_);
lean_inc(v_O_5147_);
lean_inc(v_v_5146_);
lean_inc(v_zabbrev_5145_);
lean_inc(v_z_5144_);
lean_inc(v_V_5143_);
lean_inc(v_N_5142_);
lean_inc(v_n_5141_);
lean_inc(v_A_5140_);
lean_inc(v_S_5139_);
lean_inc(v_s_5138_);
lean_inc(v_m_5137_);
lean_inc(v_H_5136_);
lean_inc(v_k_5135_);
lean_inc(v_K_5134_);
lean_inc(v_B_5133_);
lean_inc(v_b_5132_);
lean_inc(v_a_5131_);
lean_inc(v_F_5130_);
lean_inc(v_c_5129_);
lean_inc(v_e_5128_);
lean_inc(v_E_5127_);
lean_inc(v_W_5126_);
lean_inc(v_w_5125_);
lean_inc(v_q_5124_);
lean_inc(v_Q_5123_);
lean_inc(v_d_5122_);
lean_inc(v_L_5121_);
lean_inc(v_M_5120_);
lean_inc(v_D_5119_);
lean_inc(v_Y_5118_);
lean_inc(v_u_5117_);
lean_inc(v_y_5116_);
lean_inc(v_G_5115_);
lean_dec(v_date_4156_);
v___x_5152_ = lean_box(0);
v_isShared_5153_ = v_isSharedCheck_5160_;
goto v_resetjp_5151_;
}
v_resetjp_5151_:
{
lean_object* v___x_5155_; 
if (v_isShared_5114_ == 0)
{
lean_ctor_set_tag(v___x_5113_, 1);
lean_ctor_set(v___x_5113_, 0, v_data_4158_);
v___x_5155_ = v___x_5113_;
goto v_reusejp_5154_;
}
else
{
lean_object* v_reuseFailAlloc_5159_; 
v_reuseFailAlloc_5159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5159_, 0, v_data_4158_);
v___x_5155_ = v_reuseFailAlloc_5159_;
goto v_reusejp_5154_;
}
v_reusejp_5154_:
{
lean_object* v___x_5157_; 
if (v_isShared_5153_ == 0)
{
lean_ctor_set(v___x_5152_, 19, v___x_5155_);
v___x_5157_ = v___x_5152_;
goto v_reusejp_5156_;
}
else
{
lean_object* v_reuseFailAlloc_5158_; 
v_reuseFailAlloc_5158_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_5158_, 0, v_G_5115_);
lean_ctor_set(v_reuseFailAlloc_5158_, 1, v_y_5116_);
lean_ctor_set(v_reuseFailAlloc_5158_, 2, v_u_5117_);
lean_ctor_set(v_reuseFailAlloc_5158_, 3, v_Y_5118_);
lean_ctor_set(v_reuseFailAlloc_5158_, 4, v_D_5119_);
lean_ctor_set(v_reuseFailAlloc_5158_, 5, v_M_5120_);
lean_ctor_set(v_reuseFailAlloc_5158_, 6, v_L_5121_);
lean_ctor_set(v_reuseFailAlloc_5158_, 7, v_d_5122_);
lean_ctor_set(v_reuseFailAlloc_5158_, 8, v_Q_5123_);
lean_ctor_set(v_reuseFailAlloc_5158_, 9, v_q_5124_);
lean_ctor_set(v_reuseFailAlloc_5158_, 10, v_w_5125_);
lean_ctor_set(v_reuseFailAlloc_5158_, 11, v_W_5126_);
lean_ctor_set(v_reuseFailAlloc_5158_, 12, v_E_5127_);
lean_ctor_set(v_reuseFailAlloc_5158_, 13, v_e_5128_);
lean_ctor_set(v_reuseFailAlloc_5158_, 14, v_c_5129_);
lean_ctor_set(v_reuseFailAlloc_5158_, 15, v_F_5130_);
lean_ctor_set(v_reuseFailAlloc_5158_, 16, v_a_5131_);
lean_ctor_set(v_reuseFailAlloc_5158_, 17, v_b_5132_);
lean_ctor_set(v_reuseFailAlloc_5158_, 18, v_B_5133_);
lean_ctor_set(v_reuseFailAlloc_5158_, 19, v___x_5155_);
lean_ctor_set(v_reuseFailAlloc_5158_, 20, v_K_5134_);
lean_ctor_set(v_reuseFailAlloc_5158_, 21, v_k_5135_);
lean_ctor_set(v_reuseFailAlloc_5158_, 22, v_H_5136_);
lean_ctor_set(v_reuseFailAlloc_5158_, 23, v_m_5137_);
lean_ctor_set(v_reuseFailAlloc_5158_, 24, v_s_5138_);
lean_ctor_set(v_reuseFailAlloc_5158_, 25, v_S_5139_);
lean_ctor_set(v_reuseFailAlloc_5158_, 26, v_A_5140_);
lean_ctor_set(v_reuseFailAlloc_5158_, 27, v_n_5141_);
lean_ctor_set(v_reuseFailAlloc_5158_, 28, v_N_5142_);
lean_ctor_set(v_reuseFailAlloc_5158_, 29, v_V_5143_);
lean_ctor_set(v_reuseFailAlloc_5158_, 30, v_z_5144_);
lean_ctor_set(v_reuseFailAlloc_5158_, 31, v_zabbrev_5145_);
lean_ctor_set(v_reuseFailAlloc_5158_, 32, v_v_5146_);
lean_ctor_set(v_reuseFailAlloc_5158_, 33, v_O_5147_);
lean_ctor_set(v_reuseFailAlloc_5158_, 34, v_X_5148_);
lean_ctor_set(v_reuseFailAlloc_5158_, 35, v_x_5149_);
lean_ctor_set(v_reuseFailAlloc_5158_, 36, v_Z_5150_);
v___x_5157_ = v_reuseFailAlloc_5158_;
goto v_reusejp_5156_;
}
v_reusejp_5156_:
{
return v___x_5157_;
}
}
}
}
}
case 20:
{
lean_object* v___x_5165_; uint8_t v_isShared_5166_; uint8_t v_isSharedCheck_5214_; 
v_isSharedCheck_5214_ = !lean_is_exclusive(v_modifier_4157_);
if (v_isSharedCheck_5214_ == 0)
{
lean_object* v_unused_5215_; 
v_unused_5215_ = lean_ctor_get(v_modifier_4157_, 0);
lean_dec(v_unused_5215_);
v___x_5165_ = v_modifier_4157_;
v_isShared_5166_ = v_isSharedCheck_5214_;
goto v_resetjp_5164_;
}
else
{
lean_dec(v_modifier_4157_);
v___x_5165_ = lean_box(0);
v_isShared_5166_ = v_isSharedCheck_5214_;
goto v_resetjp_5164_;
}
v_resetjp_5164_:
{
lean_object* v_G_5167_; lean_object* v_y_5168_; lean_object* v_u_5169_; lean_object* v_Y_5170_; lean_object* v_D_5171_; lean_object* v_M_5172_; lean_object* v_L_5173_; lean_object* v_d_5174_; lean_object* v_Q_5175_; lean_object* v_q_5176_; lean_object* v_w_5177_; lean_object* v_W_5178_; lean_object* v_E_5179_; lean_object* v_e_5180_; lean_object* v_c_5181_; lean_object* v_F_5182_; lean_object* v_a_5183_; lean_object* v_b_5184_; lean_object* v_B_5185_; lean_object* v_h_5186_; lean_object* v_k_5187_; lean_object* v_H_5188_; lean_object* v_m_5189_; lean_object* v_s_5190_; lean_object* v_S_5191_; lean_object* v_A_5192_; lean_object* v_n_5193_; lean_object* v_N_5194_; lean_object* v_V_5195_; lean_object* v_z_5196_; lean_object* v_zabbrev_5197_; lean_object* v_v_5198_; lean_object* v_O_5199_; lean_object* v_X_5200_; lean_object* v_x_5201_; lean_object* v_Z_5202_; lean_object* v___x_5204_; uint8_t v_isShared_5205_; uint8_t v_isSharedCheck_5212_; 
v_G_5167_ = lean_ctor_get(v_date_4156_, 0);
v_y_5168_ = lean_ctor_get(v_date_4156_, 1);
v_u_5169_ = lean_ctor_get(v_date_4156_, 2);
v_Y_5170_ = lean_ctor_get(v_date_4156_, 3);
v_D_5171_ = lean_ctor_get(v_date_4156_, 4);
v_M_5172_ = lean_ctor_get(v_date_4156_, 5);
v_L_5173_ = lean_ctor_get(v_date_4156_, 6);
v_d_5174_ = lean_ctor_get(v_date_4156_, 7);
v_Q_5175_ = lean_ctor_get(v_date_4156_, 8);
v_q_5176_ = lean_ctor_get(v_date_4156_, 9);
v_w_5177_ = lean_ctor_get(v_date_4156_, 10);
v_W_5178_ = lean_ctor_get(v_date_4156_, 11);
v_E_5179_ = lean_ctor_get(v_date_4156_, 12);
v_e_5180_ = lean_ctor_get(v_date_4156_, 13);
v_c_5181_ = lean_ctor_get(v_date_4156_, 14);
v_F_5182_ = lean_ctor_get(v_date_4156_, 15);
v_a_5183_ = lean_ctor_get(v_date_4156_, 16);
v_b_5184_ = lean_ctor_get(v_date_4156_, 17);
v_B_5185_ = lean_ctor_get(v_date_4156_, 18);
v_h_5186_ = lean_ctor_get(v_date_4156_, 19);
v_k_5187_ = lean_ctor_get(v_date_4156_, 21);
v_H_5188_ = lean_ctor_get(v_date_4156_, 22);
v_m_5189_ = lean_ctor_get(v_date_4156_, 23);
v_s_5190_ = lean_ctor_get(v_date_4156_, 24);
v_S_5191_ = lean_ctor_get(v_date_4156_, 25);
v_A_5192_ = lean_ctor_get(v_date_4156_, 26);
v_n_5193_ = lean_ctor_get(v_date_4156_, 27);
v_N_5194_ = lean_ctor_get(v_date_4156_, 28);
v_V_5195_ = lean_ctor_get(v_date_4156_, 29);
v_z_5196_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_5197_ = lean_ctor_get(v_date_4156_, 31);
v_v_5198_ = lean_ctor_get(v_date_4156_, 32);
v_O_5199_ = lean_ctor_get(v_date_4156_, 33);
v_X_5200_ = lean_ctor_get(v_date_4156_, 34);
v_x_5201_ = lean_ctor_get(v_date_4156_, 35);
v_Z_5202_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_5212_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_5212_ == 0)
{
lean_object* v_unused_5213_; 
v_unused_5213_ = lean_ctor_get(v_date_4156_, 20);
lean_dec(v_unused_5213_);
v___x_5204_ = v_date_4156_;
v_isShared_5205_ = v_isSharedCheck_5212_;
goto v_resetjp_5203_;
}
else
{
lean_inc(v_Z_5202_);
lean_inc(v_x_5201_);
lean_inc(v_X_5200_);
lean_inc(v_O_5199_);
lean_inc(v_v_5198_);
lean_inc(v_zabbrev_5197_);
lean_inc(v_z_5196_);
lean_inc(v_V_5195_);
lean_inc(v_N_5194_);
lean_inc(v_n_5193_);
lean_inc(v_A_5192_);
lean_inc(v_S_5191_);
lean_inc(v_s_5190_);
lean_inc(v_m_5189_);
lean_inc(v_H_5188_);
lean_inc(v_k_5187_);
lean_inc(v_h_5186_);
lean_inc(v_B_5185_);
lean_inc(v_b_5184_);
lean_inc(v_a_5183_);
lean_inc(v_F_5182_);
lean_inc(v_c_5181_);
lean_inc(v_e_5180_);
lean_inc(v_E_5179_);
lean_inc(v_W_5178_);
lean_inc(v_w_5177_);
lean_inc(v_q_5176_);
lean_inc(v_Q_5175_);
lean_inc(v_d_5174_);
lean_inc(v_L_5173_);
lean_inc(v_M_5172_);
lean_inc(v_D_5171_);
lean_inc(v_Y_5170_);
lean_inc(v_u_5169_);
lean_inc(v_y_5168_);
lean_inc(v_G_5167_);
lean_dec(v_date_4156_);
v___x_5204_ = lean_box(0);
v_isShared_5205_ = v_isSharedCheck_5212_;
goto v_resetjp_5203_;
}
v_resetjp_5203_:
{
lean_object* v___x_5207_; 
if (v_isShared_5166_ == 0)
{
lean_ctor_set_tag(v___x_5165_, 1);
lean_ctor_set(v___x_5165_, 0, v_data_4158_);
v___x_5207_ = v___x_5165_;
goto v_reusejp_5206_;
}
else
{
lean_object* v_reuseFailAlloc_5211_; 
v_reuseFailAlloc_5211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5211_, 0, v_data_4158_);
v___x_5207_ = v_reuseFailAlloc_5211_;
goto v_reusejp_5206_;
}
v_reusejp_5206_:
{
lean_object* v___x_5209_; 
if (v_isShared_5205_ == 0)
{
lean_ctor_set(v___x_5204_, 20, v___x_5207_);
v___x_5209_ = v___x_5204_;
goto v_reusejp_5208_;
}
else
{
lean_object* v_reuseFailAlloc_5210_; 
v_reuseFailAlloc_5210_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_5210_, 0, v_G_5167_);
lean_ctor_set(v_reuseFailAlloc_5210_, 1, v_y_5168_);
lean_ctor_set(v_reuseFailAlloc_5210_, 2, v_u_5169_);
lean_ctor_set(v_reuseFailAlloc_5210_, 3, v_Y_5170_);
lean_ctor_set(v_reuseFailAlloc_5210_, 4, v_D_5171_);
lean_ctor_set(v_reuseFailAlloc_5210_, 5, v_M_5172_);
lean_ctor_set(v_reuseFailAlloc_5210_, 6, v_L_5173_);
lean_ctor_set(v_reuseFailAlloc_5210_, 7, v_d_5174_);
lean_ctor_set(v_reuseFailAlloc_5210_, 8, v_Q_5175_);
lean_ctor_set(v_reuseFailAlloc_5210_, 9, v_q_5176_);
lean_ctor_set(v_reuseFailAlloc_5210_, 10, v_w_5177_);
lean_ctor_set(v_reuseFailAlloc_5210_, 11, v_W_5178_);
lean_ctor_set(v_reuseFailAlloc_5210_, 12, v_E_5179_);
lean_ctor_set(v_reuseFailAlloc_5210_, 13, v_e_5180_);
lean_ctor_set(v_reuseFailAlloc_5210_, 14, v_c_5181_);
lean_ctor_set(v_reuseFailAlloc_5210_, 15, v_F_5182_);
lean_ctor_set(v_reuseFailAlloc_5210_, 16, v_a_5183_);
lean_ctor_set(v_reuseFailAlloc_5210_, 17, v_b_5184_);
lean_ctor_set(v_reuseFailAlloc_5210_, 18, v_B_5185_);
lean_ctor_set(v_reuseFailAlloc_5210_, 19, v_h_5186_);
lean_ctor_set(v_reuseFailAlloc_5210_, 20, v___x_5207_);
lean_ctor_set(v_reuseFailAlloc_5210_, 21, v_k_5187_);
lean_ctor_set(v_reuseFailAlloc_5210_, 22, v_H_5188_);
lean_ctor_set(v_reuseFailAlloc_5210_, 23, v_m_5189_);
lean_ctor_set(v_reuseFailAlloc_5210_, 24, v_s_5190_);
lean_ctor_set(v_reuseFailAlloc_5210_, 25, v_S_5191_);
lean_ctor_set(v_reuseFailAlloc_5210_, 26, v_A_5192_);
lean_ctor_set(v_reuseFailAlloc_5210_, 27, v_n_5193_);
lean_ctor_set(v_reuseFailAlloc_5210_, 28, v_N_5194_);
lean_ctor_set(v_reuseFailAlloc_5210_, 29, v_V_5195_);
lean_ctor_set(v_reuseFailAlloc_5210_, 30, v_z_5196_);
lean_ctor_set(v_reuseFailAlloc_5210_, 31, v_zabbrev_5197_);
lean_ctor_set(v_reuseFailAlloc_5210_, 32, v_v_5198_);
lean_ctor_set(v_reuseFailAlloc_5210_, 33, v_O_5199_);
lean_ctor_set(v_reuseFailAlloc_5210_, 34, v_X_5200_);
lean_ctor_set(v_reuseFailAlloc_5210_, 35, v_x_5201_);
lean_ctor_set(v_reuseFailAlloc_5210_, 36, v_Z_5202_);
v___x_5209_ = v_reuseFailAlloc_5210_;
goto v_reusejp_5208_;
}
v_reusejp_5208_:
{
return v___x_5209_;
}
}
}
}
}
case 21:
{
lean_object* v___x_5217_; uint8_t v_isShared_5218_; uint8_t v_isSharedCheck_5266_; 
v_isSharedCheck_5266_ = !lean_is_exclusive(v_modifier_4157_);
if (v_isSharedCheck_5266_ == 0)
{
lean_object* v_unused_5267_; 
v_unused_5267_ = lean_ctor_get(v_modifier_4157_, 0);
lean_dec(v_unused_5267_);
v___x_5217_ = v_modifier_4157_;
v_isShared_5218_ = v_isSharedCheck_5266_;
goto v_resetjp_5216_;
}
else
{
lean_dec(v_modifier_4157_);
v___x_5217_ = lean_box(0);
v_isShared_5218_ = v_isSharedCheck_5266_;
goto v_resetjp_5216_;
}
v_resetjp_5216_:
{
lean_object* v_G_5219_; lean_object* v_y_5220_; lean_object* v_u_5221_; lean_object* v_Y_5222_; lean_object* v_D_5223_; lean_object* v_M_5224_; lean_object* v_L_5225_; lean_object* v_d_5226_; lean_object* v_Q_5227_; lean_object* v_q_5228_; lean_object* v_w_5229_; lean_object* v_W_5230_; lean_object* v_E_5231_; lean_object* v_e_5232_; lean_object* v_c_5233_; lean_object* v_F_5234_; lean_object* v_a_5235_; lean_object* v_b_5236_; lean_object* v_B_5237_; lean_object* v_h_5238_; lean_object* v_K_5239_; lean_object* v_H_5240_; lean_object* v_m_5241_; lean_object* v_s_5242_; lean_object* v_S_5243_; lean_object* v_A_5244_; lean_object* v_n_5245_; lean_object* v_N_5246_; lean_object* v_V_5247_; lean_object* v_z_5248_; lean_object* v_zabbrev_5249_; lean_object* v_v_5250_; lean_object* v_O_5251_; lean_object* v_X_5252_; lean_object* v_x_5253_; lean_object* v_Z_5254_; lean_object* v___x_5256_; uint8_t v_isShared_5257_; uint8_t v_isSharedCheck_5264_; 
v_G_5219_ = lean_ctor_get(v_date_4156_, 0);
v_y_5220_ = lean_ctor_get(v_date_4156_, 1);
v_u_5221_ = lean_ctor_get(v_date_4156_, 2);
v_Y_5222_ = lean_ctor_get(v_date_4156_, 3);
v_D_5223_ = lean_ctor_get(v_date_4156_, 4);
v_M_5224_ = lean_ctor_get(v_date_4156_, 5);
v_L_5225_ = lean_ctor_get(v_date_4156_, 6);
v_d_5226_ = lean_ctor_get(v_date_4156_, 7);
v_Q_5227_ = lean_ctor_get(v_date_4156_, 8);
v_q_5228_ = lean_ctor_get(v_date_4156_, 9);
v_w_5229_ = lean_ctor_get(v_date_4156_, 10);
v_W_5230_ = lean_ctor_get(v_date_4156_, 11);
v_E_5231_ = lean_ctor_get(v_date_4156_, 12);
v_e_5232_ = lean_ctor_get(v_date_4156_, 13);
v_c_5233_ = lean_ctor_get(v_date_4156_, 14);
v_F_5234_ = lean_ctor_get(v_date_4156_, 15);
v_a_5235_ = lean_ctor_get(v_date_4156_, 16);
v_b_5236_ = lean_ctor_get(v_date_4156_, 17);
v_B_5237_ = lean_ctor_get(v_date_4156_, 18);
v_h_5238_ = lean_ctor_get(v_date_4156_, 19);
v_K_5239_ = lean_ctor_get(v_date_4156_, 20);
v_H_5240_ = lean_ctor_get(v_date_4156_, 22);
v_m_5241_ = lean_ctor_get(v_date_4156_, 23);
v_s_5242_ = lean_ctor_get(v_date_4156_, 24);
v_S_5243_ = lean_ctor_get(v_date_4156_, 25);
v_A_5244_ = lean_ctor_get(v_date_4156_, 26);
v_n_5245_ = lean_ctor_get(v_date_4156_, 27);
v_N_5246_ = lean_ctor_get(v_date_4156_, 28);
v_V_5247_ = lean_ctor_get(v_date_4156_, 29);
v_z_5248_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_5249_ = lean_ctor_get(v_date_4156_, 31);
v_v_5250_ = lean_ctor_get(v_date_4156_, 32);
v_O_5251_ = lean_ctor_get(v_date_4156_, 33);
v_X_5252_ = lean_ctor_get(v_date_4156_, 34);
v_x_5253_ = lean_ctor_get(v_date_4156_, 35);
v_Z_5254_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_5264_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_5264_ == 0)
{
lean_object* v_unused_5265_; 
v_unused_5265_ = lean_ctor_get(v_date_4156_, 21);
lean_dec(v_unused_5265_);
v___x_5256_ = v_date_4156_;
v_isShared_5257_ = v_isSharedCheck_5264_;
goto v_resetjp_5255_;
}
else
{
lean_inc(v_Z_5254_);
lean_inc(v_x_5253_);
lean_inc(v_X_5252_);
lean_inc(v_O_5251_);
lean_inc(v_v_5250_);
lean_inc(v_zabbrev_5249_);
lean_inc(v_z_5248_);
lean_inc(v_V_5247_);
lean_inc(v_N_5246_);
lean_inc(v_n_5245_);
lean_inc(v_A_5244_);
lean_inc(v_S_5243_);
lean_inc(v_s_5242_);
lean_inc(v_m_5241_);
lean_inc(v_H_5240_);
lean_inc(v_K_5239_);
lean_inc(v_h_5238_);
lean_inc(v_B_5237_);
lean_inc(v_b_5236_);
lean_inc(v_a_5235_);
lean_inc(v_F_5234_);
lean_inc(v_c_5233_);
lean_inc(v_e_5232_);
lean_inc(v_E_5231_);
lean_inc(v_W_5230_);
lean_inc(v_w_5229_);
lean_inc(v_q_5228_);
lean_inc(v_Q_5227_);
lean_inc(v_d_5226_);
lean_inc(v_L_5225_);
lean_inc(v_M_5224_);
lean_inc(v_D_5223_);
lean_inc(v_Y_5222_);
lean_inc(v_u_5221_);
lean_inc(v_y_5220_);
lean_inc(v_G_5219_);
lean_dec(v_date_4156_);
v___x_5256_ = lean_box(0);
v_isShared_5257_ = v_isSharedCheck_5264_;
goto v_resetjp_5255_;
}
v_resetjp_5255_:
{
lean_object* v___x_5259_; 
if (v_isShared_5218_ == 0)
{
lean_ctor_set_tag(v___x_5217_, 1);
lean_ctor_set(v___x_5217_, 0, v_data_4158_);
v___x_5259_ = v___x_5217_;
goto v_reusejp_5258_;
}
else
{
lean_object* v_reuseFailAlloc_5263_; 
v_reuseFailAlloc_5263_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5263_, 0, v_data_4158_);
v___x_5259_ = v_reuseFailAlloc_5263_;
goto v_reusejp_5258_;
}
v_reusejp_5258_:
{
lean_object* v___x_5261_; 
if (v_isShared_5257_ == 0)
{
lean_ctor_set(v___x_5256_, 21, v___x_5259_);
v___x_5261_ = v___x_5256_;
goto v_reusejp_5260_;
}
else
{
lean_object* v_reuseFailAlloc_5262_; 
v_reuseFailAlloc_5262_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_5262_, 0, v_G_5219_);
lean_ctor_set(v_reuseFailAlloc_5262_, 1, v_y_5220_);
lean_ctor_set(v_reuseFailAlloc_5262_, 2, v_u_5221_);
lean_ctor_set(v_reuseFailAlloc_5262_, 3, v_Y_5222_);
lean_ctor_set(v_reuseFailAlloc_5262_, 4, v_D_5223_);
lean_ctor_set(v_reuseFailAlloc_5262_, 5, v_M_5224_);
lean_ctor_set(v_reuseFailAlloc_5262_, 6, v_L_5225_);
lean_ctor_set(v_reuseFailAlloc_5262_, 7, v_d_5226_);
lean_ctor_set(v_reuseFailAlloc_5262_, 8, v_Q_5227_);
lean_ctor_set(v_reuseFailAlloc_5262_, 9, v_q_5228_);
lean_ctor_set(v_reuseFailAlloc_5262_, 10, v_w_5229_);
lean_ctor_set(v_reuseFailAlloc_5262_, 11, v_W_5230_);
lean_ctor_set(v_reuseFailAlloc_5262_, 12, v_E_5231_);
lean_ctor_set(v_reuseFailAlloc_5262_, 13, v_e_5232_);
lean_ctor_set(v_reuseFailAlloc_5262_, 14, v_c_5233_);
lean_ctor_set(v_reuseFailAlloc_5262_, 15, v_F_5234_);
lean_ctor_set(v_reuseFailAlloc_5262_, 16, v_a_5235_);
lean_ctor_set(v_reuseFailAlloc_5262_, 17, v_b_5236_);
lean_ctor_set(v_reuseFailAlloc_5262_, 18, v_B_5237_);
lean_ctor_set(v_reuseFailAlloc_5262_, 19, v_h_5238_);
lean_ctor_set(v_reuseFailAlloc_5262_, 20, v_K_5239_);
lean_ctor_set(v_reuseFailAlloc_5262_, 21, v___x_5259_);
lean_ctor_set(v_reuseFailAlloc_5262_, 22, v_H_5240_);
lean_ctor_set(v_reuseFailAlloc_5262_, 23, v_m_5241_);
lean_ctor_set(v_reuseFailAlloc_5262_, 24, v_s_5242_);
lean_ctor_set(v_reuseFailAlloc_5262_, 25, v_S_5243_);
lean_ctor_set(v_reuseFailAlloc_5262_, 26, v_A_5244_);
lean_ctor_set(v_reuseFailAlloc_5262_, 27, v_n_5245_);
lean_ctor_set(v_reuseFailAlloc_5262_, 28, v_N_5246_);
lean_ctor_set(v_reuseFailAlloc_5262_, 29, v_V_5247_);
lean_ctor_set(v_reuseFailAlloc_5262_, 30, v_z_5248_);
lean_ctor_set(v_reuseFailAlloc_5262_, 31, v_zabbrev_5249_);
lean_ctor_set(v_reuseFailAlloc_5262_, 32, v_v_5250_);
lean_ctor_set(v_reuseFailAlloc_5262_, 33, v_O_5251_);
lean_ctor_set(v_reuseFailAlloc_5262_, 34, v_X_5252_);
lean_ctor_set(v_reuseFailAlloc_5262_, 35, v_x_5253_);
lean_ctor_set(v_reuseFailAlloc_5262_, 36, v_Z_5254_);
v___x_5261_ = v_reuseFailAlloc_5262_;
goto v_reusejp_5260_;
}
v_reusejp_5260_:
{
return v___x_5261_;
}
}
}
}
}
case 22:
{
lean_object* v___x_5269_; uint8_t v_isShared_5270_; uint8_t v_isSharedCheck_5318_; 
v_isSharedCheck_5318_ = !lean_is_exclusive(v_modifier_4157_);
if (v_isSharedCheck_5318_ == 0)
{
lean_object* v_unused_5319_; 
v_unused_5319_ = lean_ctor_get(v_modifier_4157_, 0);
lean_dec(v_unused_5319_);
v___x_5269_ = v_modifier_4157_;
v_isShared_5270_ = v_isSharedCheck_5318_;
goto v_resetjp_5268_;
}
else
{
lean_dec(v_modifier_4157_);
v___x_5269_ = lean_box(0);
v_isShared_5270_ = v_isSharedCheck_5318_;
goto v_resetjp_5268_;
}
v_resetjp_5268_:
{
lean_object* v_G_5271_; lean_object* v_y_5272_; lean_object* v_u_5273_; lean_object* v_Y_5274_; lean_object* v_D_5275_; lean_object* v_M_5276_; lean_object* v_L_5277_; lean_object* v_d_5278_; lean_object* v_Q_5279_; lean_object* v_q_5280_; lean_object* v_w_5281_; lean_object* v_W_5282_; lean_object* v_E_5283_; lean_object* v_e_5284_; lean_object* v_c_5285_; lean_object* v_F_5286_; lean_object* v_a_5287_; lean_object* v_b_5288_; lean_object* v_B_5289_; lean_object* v_h_5290_; lean_object* v_K_5291_; lean_object* v_k_5292_; lean_object* v_m_5293_; lean_object* v_s_5294_; lean_object* v_S_5295_; lean_object* v_A_5296_; lean_object* v_n_5297_; lean_object* v_N_5298_; lean_object* v_V_5299_; lean_object* v_z_5300_; lean_object* v_zabbrev_5301_; lean_object* v_v_5302_; lean_object* v_O_5303_; lean_object* v_X_5304_; lean_object* v_x_5305_; lean_object* v_Z_5306_; lean_object* v___x_5308_; uint8_t v_isShared_5309_; uint8_t v_isSharedCheck_5316_; 
v_G_5271_ = lean_ctor_get(v_date_4156_, 0);
v_y_5272_ = lean_ctor_get(v_date_4156_, 1);
v_u_5273_ = lean_ctor_get(v_date_4156_, 2);
v_Y_5274_ = lean_ctor_get(v_date_4156_, 3);
v_D_5275_ = lean_ctor_get(v_date_4156_, 4);
v_M_5276_ = lean_ctor_get(v_date_4156_, 5);
v_L_5277_ = lean_ctor_get(v_date_4156_, 6);
v_d_5278_ = lean_ctor_get(v_date_4156_, 7);
v_Q_5279_ = lean_ctor_get(v_date_4156_, 8);
v_q_5280_ = lean_ctor_get(v_date_4156_, 9);
v_w_5281_ = lean_ctor_get(v_date_4156_, 10);
v_W_5282_ = lean_ctor_get(v_date_4156_, 11);
v_E_5283_ = lean_ctor_get(v_date_4156_, 12);
v_e_5284_ = lean_ctor_get(v_date_4156_, 13);
v_c_5285_ = lean_ctor_get(v_date_4156_, 14);
v_F_5286_ = lean_ctor_get(v_date_4156_, 15);
v_a_5287_ = lean_ctor_get(v_date_4156_, 16);
v_b_5288_ = lean_ctor_get(v_date_4156_, 17);
v_B_5289_ = lean_ctor_get(v_date_4156_, 18);
v_h_5290_ = lean_ctor_get(v_date_4156_, 19);
v_K_5291_ = lean_ctor_get(v_date_4156_, 20);
v_k_5292_ = lean_ctor_get(v_date_4156_, 21);
v_m_5293_ = lean_ctor_get(v_date_4156_, 23);
v_s_5294_ = lean_ctor_get(v_date_4156_, 24);
v_S_5295_ = lean_ctor_get(v_date_4156_, 25);
v_A_5296_ = lean_ctor_get(v_date_4156_, 26);
v_n_5297_ = lean_ctor_get(v_date_4156_, 27);
v_N_5298_ = lean_ctor_get(v_date_4156_, 28);
v_V_5299_ = lean_ctor_get(v_date_4156_, 29);
v_z_5300_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_5301_ = lean_ctor_get(v_date_4156_, 31);
v_v_5302_ = lean_ctor_get(v_date_4156_, 32);
v_O_5303_ = lean_ctor_get(v_date_4156_, 33);
v_X_5304_ = lean_ctor_get(v_date_4156_, 34);
v_x_5305_ = lean_ctor_get(v_date_4156_, 35);
v_Z_5306_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_5316_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_5316_ == 0)
{
lean_object* v_unused_5317_; 
v_unused_5317_ = lean_ctor_get(v_date_4156_, 22);
lean_dec(v_unused_5317_);
v___x_5308_ = v_date_4156_;
v_isShared_5309_ = v_isSharedCheck_5316_;
goto v_resetjp_5307_;
}
else
{
lean_inc(v_Z_5306_);
lean_inc(v_x_5305_);
lean_inc(v_X_5304_);
lean_inc(v_O_5303_);
lean_inc(v_v_5302_);
lean_inc(v_zabbrev_5301_);
lean_inc(v_z_5300_);
lean_inc(v_V_5299_);
lean_inc(v_N_5298_);
lean_inc(v_n_5297_);
lean_inc(v_A_5296_);
lean_inc(v_S_5295_);
lean_inc(v_s_5294_);
lean_inc(v_m_5293_);
lean_inc(v_k_5292_);
lean_inc(v_K_5291_);
lean_inc(v_h_5290_);
lean_inc(v_B_5289_);
lean_inc(v_b_5288_);
lean_inc(v_a_5287_);
lean_inc(v_F_5286_);
lean_inc(v_c_5285_);
lean_inc(v_e_5284_);
lean_inc(v_E_5283_);
lean_inc(v_W_5282_);
lean_inc(v_w_5281_);
lean_inc(v_q_5280_);
lean_inc(v_Q_5279_);
lean_inc(v_d_5278_);
lean_inc(v_L_5277_);
lean_inc(v_M_5276_);
lean_inc(v_D_5275_);
lean_inc(v_Y_5274_);
lean_inc(v_u_5273_);
lean_inc(v_y_5272_);
lean_inc(v_G_5271_);
lean_dec(v_date_4156_);
v___x_5308_ = lean_box(0);
v_isShared_5309_ = v_isSharedCheck_5316_;
goto v_resetjp_5307_;
}
v_resetjp_5307_:
{
lean_object* v___x_5311_; 
if (v_isShared_5270_ == 0)
{
lean_ctor_set_tag(v___x_5269_, 1);
lean_ctor_set(v___x_5269_, 0, v_data_4158_);
v___x_5311_ = v___x_5269_;
goto v_reusejp_5310_;
}
else
{
lean_object* v_reuseFailAlloc_5315_; 
v_reuseFailAlloc_5315_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5315_, 0, v_data_4158_);
v___x_5311_ = v_reuseFailAlloc_5315_;
goto v_reusejp_5310_;
}
v_reusejp_5310_:
{
lean_object* v___x_5313_; 
if (v_isShared_5309_ == 0)
{
lean_ctor_set(v___x_5308_, 22, v___x_5311_);
v___x_5313_ = v___x_5308_;
goto v_reusejp_5312_;
}
else
{
lean_object* v_reuseFailAlloc_5314_; 
v_reuseFailAlloc_5314_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_5314_, 0, v_G_5271_);
lean_ctor_set(v_reuseFailAlloc_5314_, 1, v_y_5272_);
lean_ctor_set(v_reuseFailAlloc_5314_, 2, v_u_5273_);
lean_ctor_set(v_reuseFailAlloc_5314_, 3, v_Y_5274_);
lean_ctor_set(v_reuseFailAlloc_5314_, 4, v_D_5275_);
lean_ctor_set(v_reuseFailAlloc_5314_, 5, v_M_5276_);
lean_ctor_set(v_reuseFailAlloc_5314_, 6, v_L_5277_);
lean_ctor_set(v_reuseFailAlloc_5314_, 7, v_d_5278_);
lean_ctor_set(v_reuseFailAlloc_5314_, 8, v_Q_5279_);
lean_ctor_set(v_reuseFailAlloc_5314_, 9, v_q_5280_);
lean_ctor_set(v_reuseFailAlloc_5314_, 10, v_w_5281_);
lean_ctor_set(v_reuseFailAlloc_5314_, 11, v_W_5282_);
lean_ctor_set(v_reuseFailAlloc_5314_, 12, v_E_5283_);
lean_ctor_set(v_reuseFailAlloc_5314_, 13, v_e_5284_);
lean_ctor_set(v_reuseFailAlloc_5314_, 14, v_c_5285_);
lean_ctor_set(v_reuseFailAlloc_5314_, 15, v_F_5286_);
lean_ctor_set(v_reuseFailAlloc_5314_, 16, v_a_5287_);
lean_ctor_set(v_reuseFailAlloc_5314_, 17, v_b_5288_);
lean_ctor_set(v_reuseFailAlloc_5314_, 18, v_B_5289_);
lean_ctor_set(v_reuseFailAlloc_5314_, 19, v_h_5290_);
lean_ctor_set(v_reuseFailAlloc_5314_, 20, v_K_5291_);
lean_ctor_set(v_reuseFailAlloc_5314_, 21, v_k_5292_);
lean_ctor_set(v_reuseFailAlloc_5314_, 22, v___x_5311_);
lean_ctor_set(v_reuseFailAlloc_5314_, 23, v_m_5293_);
lean_ctor_set(v_reuseFailAlloc_5314_, 24, v_s_5294_);
lean_ctor_set(v_reuseFailAlloc_5314_, 25, v_S_5295_);
lean_ctor_set(v_reuseFailAlloc_5314_, 26, v_A_5296_);
lean_ctor_set(v_reuseFailAlloc_5314_, 27, v_n_5297_);
lean_ctor_set(v_reuseFailAlloc_5314_, 28, v_N_5298_);
lean_ctor_set(v_reuseFailAlloc_5314_, 29, v_V_5299_);
lean_ctor_set(v_reuseFailAlloc_5314_, 30, v_z_5300_);
lean_ctor_set(v_reuseFailAlloc_5314_, 31, v_zabbrev_5301_);
lean_ctor_set(v_reuseFailAlloc_5314_, 32, v_v_5302_);
lean_ctor_set(v_reuseFailAlloc_5314_, 33, v_O_5303_);
lean_ctor_set(v_reuseFailAlloc_5314_, 34, v_X_5304_);
lean_ctor_set(v_reuseFailAlloc_5314_, 35, v_x_5305_);
lean_ctor_set(v_reuseFailAlloc_5314_, 36, v_Z_5306_);
v___x_5313_ = v_reuseFailAlloc_5314_;
goto v_reusejp_5312_;
}
v_reusejp_5312_:
{
return v___x_5313_;
}
}
}
}
}
case 23:
{
lean_object* v___x_5321_; uint8_t v_isShared_5322_; uint8_t v_isSharedCheck_5370_; 
v_isSharedCheck_5370_ = !lean_is_exclusive(v_modifier_4157_);
if (v_isSharedCheck_5370_ == 0)
{
lean_object* v_unused_5371_; 
v_unused_5371_ = lean_ctor_get(v_modifier_4157_, 0);
lean_dec(v_unused_5371_);
v___x_5321_ = v_modifier_4157_;
v_isShared_5322_ = v_isSharedCheck_5370_;
goto v_resetjp_5320_;
}
else
{
lean_dec(v_modifier_4157_);
v___x_5321_ = lean_box(0);
v_isShared_5322_ = v_isSharedCheck_5370_;
goto v_resetjp_5320_;
}
v_resetjp_5320_:
{
lean_object* v_G_5323_; lean_object* v_y_5324_; lean_object* v_u_5325_; lean_object* v_Y_5326_; lean_object* v_D_5327_; lean_object* v_M_5328_; lean_object* v_L_5329_; lean_object* v_d_5330_; lean_object* v_Q_5331_; lean_object* v_q_5332_; lean_object* v_w_5333_; lean_object* v_W_5334_; lean_object* v_E_5335_; lean_object* v_e_5336_; lean_object* v_c_5337_; lean_object* v_F_5338_; lean_object* v_a_5339_; lean_object* v_b_5340_; lean_object* v_B_5341_; lean_object* v_h_5342_; lean_object* v_K_5343_; lean_object* v_k_5344_; lean_object* v_H_5345_; lean_object* v_s_5346_; lean_object* v_S_5347_; lean_object* v_A_5348_; lean_object* v_n_5349_; lean_object* v_N_5350_; lean_object* v_V_5351_; lean_object* v_z_5352_; lean_object* v_zabbrev_5353_; lean_object* v_v_5354_; lean_object* v_O_5355_; lean_object* v_X_5356_; lean_object* v_x_5357_; lean_object* v_Z_5358_; lean_object* v___x_5360_; uint8_t v_isShared_5361_; uint8_t v_isSharedCheck_5368_; 
v_G_5323_ = lean_ctor_get(v_date_4156_, 0);
v_y_5324_ = lean_ctor_get(v_date_4156_, 1);
v_u_5325_ = lean_ctor_get(v_date_4156_, 2);
v_Y_5326_ = lean_ctor_get(v_date_4156_, 3);
v_D_5327_ = lean_ctor_get(v_date_4156_, 4);
v_M_5328_ = lean_ctor_get(v_date_4156_, 5);
v_L_5329_ = lean_ctor_get(v_date_4156_, 6);
v_d_5330_ = lean_ctor_get(v_date_4156_, 7);
v_Q_5331_ = lean_ctor_get(v_date_4156_, 8);
v_q_5332_ = lean_ctor_get(v_date_4156_, 9);
v_w_5333_ = lean_ctor_get(v_date_4156_, 10);
v_W_5334_ = lean_ctor_get(v_date_4156_, 11);
v_E_5335_ = lean_ctor_get(v_date_4156_, 12);
v_e_5336_ = lean_ctor_get(v_date_4156_, 13);
v_c_5337_ = lean_ctor_get(v_date_4156_, 14);
v_F_5338_ = lean_ctor_get(v_date_4156_, 15);
v_a_5339_ = lean_ctor_get(v_date_4156_, 16);
v_b_5340_ = lean_ctor_get(v_date_4156_, 17);
v_B_5341_ = lean_ctor_get(v_date_4156_, 18);
v_h_5342_ = lean_ctor_get(v_date_4156_, 19);
v_K_5343_ = lean_ctor_get(v_date_4156_, 20);
v_k_5344_ = lean_ctor_get(v_date_4156_, 21);
v_H_5345_ = lean_ctor_get(v_date_4156_, 22);
v_s_5346_ = lean_ctor_get(v_date_4156_, 24);
v_S_5347_ = lean_ctor_get(v_date_4156_, 25);
v_A_5348_ = lean_ctor_get(v_date_4156_, 26);
v_n_5349_ = lean_ctor_get(v_date_4156_, 27);
v_N_5350_ = lean_ctor_get(v_date_4156_, 28);
v_V_5351_ = lean_ctor_get(v_date_4156_, 29);
v_z_5352_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_5353_ = lean_ctor_get(v_date_4156_, 31);
v_v_5354_ = lean_ctor_get(v_date_4156_, 32);
v_O_5355_ = lean_ctor_get(v_date_4156_, 33);
v_X_5356_ = lean_ctor_get(v_date_4156_, 34);
v_x_5357_ = lean_ctor_get(v_date_4156_, 35);
v_Z_5358_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_5368_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_5368_ == 0)
{
lean_object* v_unused_5369_; 
v_unused_5369_ = lean_ctor_get(v_date_4156_, 23);
lean_dec(v_unused_5369_);
v___x_5360_ = v_date_4156_;
v_isShared_5361_ = v_isSharedCheck_5368_;
goto v_resetjp_5359_;
}
else
{
lean_inc(v_Z_5358_);
lean_inc(v_x_5357_);
lean_inc(v_X_5356_);
lean_inc(v_O_5355_);
lean_inc(v_v_5354_);
lean_inc(v_zabbrev_5353_);
lean_inc(v_z_5352_);
lean_inc(v_V_5351_);
lean_inc(v_N_5350_);
lean_inc(v_n_5349_);
lean_inc(v_A_5348_);
lean_inc(v_S_5347_);
lean_inc(v_s_5346_);
lean_inc(v_H_5345_);
lean_inc(v_k_5344_);
lean_inc(v_K_5343_);
lean_inc(v_h_5342_);
lean_inc(v_B_5341_);
lean_inc(v_b_5340_);
lean_inc(v_a_5339_);
lean_inc(v_F_5338_);
lean_inc(v_c_5337_);
lean_inc(v_e_5336_);
lean_inc(v_E_5335_);
lean_inc(v_W_5334_);
lean_inc(v_w_5333_);
lean_inc(v_q_5332_);
lean_inc(v_Q_5331_);
lean_inc(v_d_5330_);
lean_inc(v_L_5329_);
lean_inc(v_M_5328_);
lean_inc(v_D_5327_);
lean_inc(v_Y_5326_);
lean_inc(v_u_5325_);
lean_inc(v_y_5324_);
lean_inc(v_G_5323_);
lean_dec(v_date_4156_);
v___x_5360_ = lean_box(0);
v_isShared_5361_ = v_isSharedCheck_5368_;
goto v_resetjp_5359_;
}
v_resetjp_5359_:
{
lean_object* v___x_5363_; 
if (v_isShared_5322_ == 0)
{
lean_ctor_set_tag(v___x_5321_, 1);
lean_ctor_set(v___x_5321_, 0, v_data_4158_);
v___x_5363_ = v___x_5321_;
goto v_reusejp_5362_;
}
else
{
lean_object* v_reuseFailAlloc_5367_; 
v_reuseFailAlloc_5367_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5367_, 0, v_data_4158_);
v___x_5363_ = v_reuseFailAlloc_5367_;
goto v_reusejp_5362_;
}
v_reusejp_5362_:
{
lean_object* v___x_5365_; 
if (v_isShared_5361_ == 0)
{
lean_ctor_set(v___x_5360_, 23, v___x_5363_);
v___x_5365_ = v___x_5360_;
goto v_reusejp_5364_;
}
else
{
lean_object* v_reuseFailAlloc_5366_; 
v_reuseFailAlloc_5366_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_5366_, 0, v_G_5323_);
lean_ctor_set(v_reuseFailAlloc_5366_, 1, v_y_5324_);
lean_ctor_set(v_reuseFailAlloc_5366_, 2, v_u_5325_);
lean_ctor_set(v_reuseFailAlloc_5366_, 3, v_Y_5326_);
lean_ctor_set(v_reuseFailAlloc_5366_, 4, v_D_5327_);
lean_ctor_set(v_reuseFailAlloc_5366_, 5, v_M_5328_);
lean_ctor_set(v_reuseFailAlloc_5366_, 6, v_L_5329_);
lean_ctor_set(v_reuseFailAlloc_5366_, 7, v_d_5330_);
lean_ctor_set(v_reuseFailAlloc_5366_, 8, v_Q_5331_);
lean_ctor_set(v_reuseFailAlloc_5366_, 9, v_q_5332_);
lean_ctor_set(v_reuseFailAlloc_5366_, 10, v_w_5333_);
lean_ctor_set(v_reuseFailAlloc_5366_, 11, v_W_5334_);
lean_ctor_set(v_reuseFailAlloc_5366_, 12, v_E_5335_);
lean_ctor_set(v_reuseFailAlloc_5366_, 13, v_e_5336_);
lean_ctor_set(v_reuseFailAlloc_5366_, 14, v_c_5337_);
lean_ctor_set(v_reuseFailAlloc_5366_, 15, v_F_5338_);
lean_ctor_set(v_reuseFailAlloc_5366_, 16, v_a_5339_);
lean_ctor_set(v_reuseFailAlloc_5366_, 17, v_b_5340_);
lean_ctor_set(v_reuseFailAlloc_5366_, 18, v_B_5341_);
lean_ctor_set(v_reuseFailAlloc_5366_, 19, v_h_5342_);
lean_ctor_set(v_reuseFailAlloc_5366_, 20, v_K_5343_);
lean_ctor_set(v_reuseFailAlloc_5366_, 21, v_k_5344_);
lean_ctor_set(v_reuseFailAlloc_5366_, 22, v_H_5345_);
lean_ctor_set(v_reuseFailAlloc_5366_, 23, v___x_5363_);
lean_ctor_set(v_reuseFailAlloc_5366_, 24, v_s_5346_);
lean_ctor_set(v_reuseFailAlloc_5366_, 25, v_S_5347_);
lean_ctor_set(v_reuseFailAlloc_5366_, 26, v_A_5348_);
lean_ctor_set(v_reuseFailAlloc_5366_, 27, v_n_5349_);
lean_ctor_set(v_reuseFailAlloc_5366_, 28, v_N_5350_);
lean_ctor_set(v_reuseFailAlloc_5366_, 29, v_V_5351_);
lean_ctor_set(v_reuseFailAlloc_5366_, 30, v_z_5352_);
lean_ctor_set(v_reuseFailAlloc_5366_, 31, v_zabbrev_5353_);
lean_ctor_set(v_reuseFailAlloc_5366_, 32, v_v_5354_);
lean_ctor_set(v_reuseFailAlloc_5366_, 33, v_O_5355_);
lean_ctor_set(v_reuseFailAlloc_5366_, 34, v_X_5356_);
lean_ctor_set(v_reuseFailAlloc_5366_, 35, v_x_5357_);
lean_ctor_set(v_reuseFailAlloc_5366_, 36, v_Z_5358_);
v___x_5365_ = v_reuseFailAlloc_5366_;
goto v_reusejp_5364_;
}
v_reusejp_5364_:
{
return v___x_5365_;
}
}
}
}
}
case 24:
{
lean_object* v___x_5373_; uint8_t v_isShared_5374_; uint8_t v_isSharedCheck_5422_; 
v_isSharedCheck_5422_ = !lean_is_exclusive(v_modifier_4157_);
if (v_isSharedCheck_5422_ == 0)
{
lean_object* v_unused_5423_; 
v_unused_5423_ = lean_ctor_get(v_modifier_4157_, 0);
lean_dec(v_unused_5423_);
v___x_5373_ = v_modifier_4157_;
v_isShared_5374_ = v_isSharedCheck_5422_;
goto v_resetjp_5372_;
}
else
{
lean_dec(v_modifier_4157_);
v___x_5373_ = lean_box(0);
v_isShared_5374_ = v_isSharedCheck_5422_;
goto v_resetjp_5372_;
}
v_resetjp_5372_:
{
lean_object* v_G_5375_; lean_object* v_y_5376_; lean_object* v_u_5377_; lean_object* v_Y_5378_; lean_object* v_D_5379_; lean_object* v_M_5380_; lean_object* v_L_5381_; lean_object* v_d_5382_; lean_object* v_Q_5383_; lean_object* v_q_5384_; lean_object* v_w_5385_; lean_object* v_W_5386_; lean_object* v_E_5387_; lean_object* v_e_5388_; lean_object* v_c_5389_; lean_object* v_F_5390_; lean_object* v_a_5391_; lean_object* v_b_5392_; lean_object* v_B_5393_; lean_object* v_h_5394_; lean_object* v_K_5395_; lean_object* v_k_5396_; lean_object* v_H_5397_; lean_object* v_m_5398_; lean_object* v_S_5399_; lean_object* v_A_5400_; lean_object* v_n_5401_; lean_object* v_N_5402_; lean_object* v_V_5403_; lean_object* v_z_5404_; lean_object* v_zabbrev_5405_; lean_object* v_v_5406_; lean_object* v_O_5407_; lean_object* v_X_5408_; lean_object* v_x_5409_; lean_object* v_Z_5410_; lean_object* v___x_5412_; uint8_t v_isShared_5413_; uint8_t v_isSharedCheck_5420_; 
v_G_5375_ = lean_ctor_get(v_date_4156_, 0);
v_y_5376_ = lean_ctor_get(v_date_4156_, 1);
v_u_5377_ = lean_ctor_get(v_date_4156_, 2);
v_Y_5378_ = lean_ctor_get(v_date_4156_, 3);
v_D_5379_ = lean_ctor_get(v_date_4156_, 4);
v_M_5380_ = lean_ctor_get(v_date_4156_, 5);
v_L_5381_ = lean_ctor_get(v_date_4156_, 6);
v_d_5382_ = lean_ctor_get(v_date_4156_, 7);
v_Q_5383_ = lean_ctor_get(v_date_4156_, 8);
v_q_5384_ = lean_ctor_get(v_date_4156_, 9);
v_w_5385_ = lean_ctor_get(v_date_4156_, 10);
v_W_5386_ = lean_ctor_get(v_date_4156_, 11);
v_E_5387_ = lean_ctor_get(v_date_4156_, 12);
v_e_5388_ = lean_ctor_get(v_date_4156_, 13);
v_c_5389_ = lean_ctor_get(v_date_4156_, 14);
v_F_5390_ = lean_ctor_get(v_date_4156_, 15);
v_a_5391_ = lean_ctor_get(v_date_4156_, 16);
v_b_5392_ = lean_ctor_get(v_date_4156_, 17);
v_B_5393_ = lean_ctor_get(v_date_4156_, 18);
v_h_5394_ = lean_ctor_get(v_date_4156_, 19);
v_K_5395_ = lean_ctor_get(v_date_4156_, 20);
v_k_5396_ = lean_ctor_get(v_date_4156_, 21);
v_H_5397_ = lean_ctor_get(v_date_4156_, 22);
v_m_5398_ = lean_ctor_get(v_date_4156_, 23);
v_S_5399_ = lean_ctor_get(v_date_4156_, 25);
v_A_5400_ = lean_ctor_get(v_date_4156_, 26);
v_n_5401_ = lean_ctor_get(v_date_4156_, 27);
v_N_5402_ = lean_ctor_get(v_date_4156_, 28);
v_V_5403_ = lean_ctor_get(v_date_4156_, 29);
v_z_5404_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_5405_ = lean_ctor_get(v_date_4156_, 31);
v_v_5406_ = lean_ctor_get(v_date_4156_, 32);
v_O_5407_ = lean_ctor_get(v_date_4156_, 33);
v_X_5408_ = lean_ctor_get(v_date_4156_, 34);
v_x_5409_ = lean_ctor_get(v_date_4156_, 35);
v_Z_5410_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_5420_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_5420_ == 0)
{
lean_object* v_unused_5421_; 
v_unused_5421_ = lean_ctor_get(v_date_4156_, 24);
lean_dec(v_unused_5421_);
v___x_5412_ = v_date_4156_;
v_isShared_5413_ = v_isSharedCheck_5420_;
goto v_resetjp_5411_;
}
else
{
lean_inc(v_Z_5410_);
lean_inc(v_x_5409_);
lean_inc(v_X_5408_);
lean_inc(v_O_5407_);
lean_inc(v_v_5406_);
lean_inc(v_zabbrev_5405_);
lean_inc(v_z_5404_);
lean_inc(v_V_5403_);
lean_inc(v_N_5402_);
lean_inc(v_n_5401_);
lean_inc(v_A_5400_);
lean_inc(v_S_5399_);
lean_inc(v_m_5398_);
lean_inc(v_H_5397_);
lean_inc(v_k_5396_);
lean_inc(v_K_5395_);
lean_inc(v_h_5394_);
lean_inc(v_B_5393_);
lean_inc(v_b_5392_);
lean_inc(v_a_5391_);
lean_inc(v_F_5390_);
lean_inc(v_c_5389_);
lean_inc(v_e_5388_);
lean_inc(v_E_5387_);
lean_inc(v_W_5386_);
lean_inc(v_w_5385_);
lean_inc(v_q_5384_);
lean_inc(v_Q_5383_);
lean_inc(v_d_5382_);
lean_inc(v_L_5381_);
lean_inc(v_M_5380_);
lean_inc(v_D_5379_);
lean_inc(v_Y_5378_);
lean_inc(v_u_5377_);
lean_inc(v_y_5376_);
lean_inc(v_G_5375_);
lean_dec(v_date_4156_);
v___x_5412_ = lean_box(0);
v_isShared_5413_ = v_isSharedCheck_5420_;
goto v_resetjp_5411_;
}
v_resetjp_5411_:
{
lean_object* v___x_5415_; 
if (v_isShared_5374_ == 0)
{
lean_ctor_set_tag(v___x_5373_, 1);
lean_ctor_set(v___x_5373_, 0, v_data_4158_);
v___x_5415_ = v___x_5373_;
goto v_reusejp_5414_;
}
else
{
lean_object* v_reuseFailAlloc_5419_; 
v_reuseFailAlloc_5419_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5419_, 0, v_data_4158_);
v___x_5415_ = v_reuseFailAlloc_5419_;
goto v_reusejp_5414_;
}
v_reusejp_5414_:
{
lean_object* v___x_5417_; 
if (v_isShared_5413_ == 0)
{
lean_ctor_set(v___x_5412_, 24, v___x_5415_);
v___x_5417_ = v___x_5412_;
goto v_reusejp_5416_;
}
else
{
lean_object* v_reuseFailAlloc_5418_; 
v_reuseFailAlloc_5418_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_5418_, 0, v_G_5375_);
lean_ctor_set(v_reuseFailAlloc_5418_, 1, v_y_5376_);
lean_ctor_set(v_reuseFailAlloc_5418_, 2, v_u_5377_);
lean_ctor_set(v_reuseFailAlloc_5418_, 3, v_Y_5378_);
lean_ctor_set(v_reuseFailAlloc_5418_, 4, v_D_5379_);
lean_ctor_set(v_reuseFailAlloc_5418_, 5, v_M_5380_);
lean_ctor_set(v_reuseFailAlloc_5418_, 6, v_L_5381_);
lean_ctor_set(v_reuseFailAlloc_5418_, 7, v_d_5382_);
lean_ctor_set(v_reuseFailAlloc_5418_, 8, v_Q_5383_);
lean_ctor_set(v_reuseFailAlloc_5418_, 9, v_q_5384_);
lean_ctor_set(v_reuseFailAlloc_5418_, 10, v_w_5385_);
lean_ctor_set(v_reuseFailAlloc_5418_, 11, v_W_5386_);
lean_ctor_set(v_reuseFailAlloc_5418_, 12, v_E_5387_);
lean_ctor_set(v_reuseFailAlloc_5418_, 13, v_e_5388_);
lean_ctor_set(v_reuseFailAlloc_5418_, 14, v_c_5389_);
lean_ctor_set(v_reuseFailAlloc_5418_, 15, v_F_5390_);
lean_ctor_set(v_reuseFailAlloc_5418_, 16, v_a_5391_);
lean_ctor_set(v_reuseFailAlloc_5418_, 17, v_b_5392_);
lean_ctor_set(v_reuseFailAlloc_5418_, 18, v_B_5393_);
lean_ctor_set(v_reuseFailAlloc_5418_, 19, v_h_5394_);
lean_ctor_set(v_reuseFailAlloc_5418_, 20, v_K_5395_);
lean_ctor_set(v_reuseFailAlloc_5418_, 21, v_k_5396_);
lean_ctor_set(v_reuseFailAlloc_5418_, 22, v_H_5397_);
lean_ctor_set(v_reuseFailAlloc_5418_, 23, v_m_5398_);
lean_ctor_set(v_reuseFailAlloc_5418_, 24, v___x_5415_);
lean_ctor_set(v_reuseFailAlloc_5418_, 25, v_S_5399_);
lean_ctor_set(v_reuseFailAlloc_5418_, 26, v_A_5400_);
lean_ctor_set(v_reuseFailAlloc_5418_, 27, v_n_5401_);
lean_ctor_set(v_reuseFailAlloc_5418_, 28, v_N_5402_);
lean_ctor_set(v_reuseFailAlloc_5418_, 29, v_V_5403_);
lean_ctor_set(v_reuseFailAlloc_5418_, 30, v_z_5404_);
lean_ctor_set(v_reuseFailAlloc_5418_, 31, v_zabbrev_5405_);
lean_ctor_set(v_reuseFailAlloc_5418_, 32, v_v_5406_);
lean_ctor_set(v_reuseFailAlloc_5418_, 33, v_O_5407_);
lean_ctor_set(v_reuseFailAlloc_5418_, 34, v_X_5408_);
lean_ctor_set(v_reuseFailAlloc_5418_, 35, v_x_5409_);
lean_ctor_set(v_reuseFailAlloc_5418_, 36, v_Z_5410_);
v___x_5417_ = v_reuseFailAlloc_5418_;
goto v_reusejp_5416_;
}
v_reusejp_5416_:
{
return v___x_5417_;
}
}
}
}
}
case 25:
{
lean_object* v___x_5425_; uint8_t v_isShared_5426_; uint8_t v_isSharedCheck_5474_; 
v_isSharedCheck_5474_ = !lean_is_exclusive(v_modifier_4157_);
if (v_isSharedCheck_5474_ == 0)
{
lean_object* v_unused_5475_; 
v_unused_5475_ = lean_ctor_get(v_modifier_4157_, 0);
lean_dec(v_unused_5475_);
v___x_5425_ = v_modifier_4157_;
v_isShared_5426_ = v_isSharedCheck_5474_;
goto v_resetjp_5424_;
}
else
{
lean_dec(v_modifier_4157_);
v___x_5425_ = lean_box(0);
v_isShared_5426_ = v_isSharedCheck_5474_;
goto v_resetjp_5424_;
}
v_resetjp_5424_:
{
lean_object* v_G_5427_; lean_object* v_y_5428_; lean_object* v_u_5429_; lean_object* v_Y_5430_; lean_object* v_D_5431_; lean_object* v_M_5432_; lean_object* v_L_5433_; lean_object* v_d_5434_; lean_object* v_Q_5435_; lean_object* v_q_5436_; lean_object* v_w_5437_; lean_object* v_W_5438_; lean_object* v_E_5439_; lean_object* v_e_5440_; lean_object* v_c_5441_; lean_object* v_F_5442_; lean_object* v_a_5443_; lean_object* v_b_5444_; lean_object* v_B_5445_; lean_object* v_h_5446_; lean_object* v_K_5447_; lean_object* v_k_5448_; lean_object* v_H_5449_; lean_object* v_m_5450_; lean_object* v_s_5451_; lean_object* v_A_5452_; lean_object* v_n_5453_; lean_object* v_N_5454_; lean_object* v_V_5455_; lean_object* v_z_5456_; lean_object* v_zabbrev_5457_; lean_object* v_v_5458_; lean_object* v_O_5459_; lean_object* v_X_5460_; lean_object* v_x_5461_; lean_object* v_Z_5462_; lean_object* v___x_5464_; uint8_t v_isShared_5465_; uint8_t v_isSharedCheck_5472_; 
v_G_5427_ = lean_ctor_get(v_date_4156_, 0);
v_y_5428_ = lean_ctor_get(v_date_4156_, 1);
v_u_5429_ = lean_ctor_get(v_date_4156_, 2);
v_Y_5430_ = lean_ctor_get(v_date_4156_, 3);
v_D_5431_ = lean_ctor_get(v_date_4156_, 4);
v_M_5432_ = lean_ctor_get(v_date_4156_, 5);
v_L_5433_ = lean_ctor_get(v_date_4156_, 6);
v_d_5434_ = lean_ctor_get(v_date_4156_, 7);
v_Q_5435_ = lean_ctor_get(v_date_4156_, 8);
v_q_5436_ = lean_ctor_get(v_date_4156_, 9);
v_w_5437_ = lean_ctor_get(v_date_4156_, 10);
v_W_5438_ = lean_ctor_get(v_date_4156_, 11);
v_E_5439_ = lean_ctor_get(v_date_4156_, 12);
v_e_5440_ = lean_ctor_get(v_date_4156_, 13);
v_c_5441_ = lean_ctor_get(v_date_4156_, 14);
v_F_5442_ = lean_ctor_get(v_date_4156_, 15);
v_a_5443_ = lean_ctor_get(v_date_4156_, 16);
v_b_5444_ = lean_ctor_get(v_date_4156_, 17);
v_B_5445_ = lean_ctor_get(v_date_4156_, 18);
v_h_5446_ = lean_ctor_get(v_date_4156_, 19);
v_K_5447_ = lean_ctor_get(v_date_4156_, 20);
v_k_5448_ = lean_ctor_get(v_date_4156_, 21);
v_H_5449_ = lean_ctor_get(v_date_4156_, 22);
v_m_5450_ = lean_ctor_get(v_date_4156_, 23);
v_s_5451_ = lean_ctor_get(v_date_4156_, 24);
v_A_5452_ = lean_ctor_get(v_date_4156_, 26);
v_n_5453_ = lean_ctor_get(v_date_4156_, 27);
v_N_5454_ = lean_ctor_get(v_date_4156_, 28);
v_V_5455_ = lean_ctor_get(v_date_4156_, 29);
v_z_5456_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_5457_ = lean_ctor_get(v_date_4156_, 31);
v_v_5458_ = lean_ctor_get(v_date_4156_, 32);
v_O_5459_ = lean_ctor_get(v_date_4156_, 33);
v_X_5460_ = lean_ctor_get(v_date_4156_, 34);
v_x_5461_ = lean_ctor_get(v_date_4156_, 35);
v_Z_5462_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_5472_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_5472_ == 0)
{
lean_object* v_unused_5473_; 
v_unused_5473_ = lean_ctor_get(v_date_4156_, 25);
lean_dec(v_unused_5473_);
v___x_5464_ = v_date_4156_;
v_isShared_5465_ = v_isSharedCheck_5472_;
goto v_resetjp_5463_;
}
else
{
lean_inc(v_Z_5462_);
lean_inc(v_x_5461_);
lean_inc(v_X_5460_);
lean_inc(v_O_5459_);
lean_inc(v_v_5458_);
lean_inc(v_zabbrev_5457_);
lean_inc(v_z_5456_);
lean_inc(v_V_5455_);
lean_inc(v_N_5454_);
lean_inc(v_n_5453_);
lean_inc(v_A_5452_);
lean_inc(v_s_5451_);
lean_inc(v_m_5450_);
lean_inc(v_H_5449_);
lean_inc(v_k_5448_);
lean_inc(v_K_5447_);
lean_inc(v_h_5446_);
lean_inc(v_B_5445_);
lean_inc(v_b_5444_);
lean_inc(v_a_5443_);
lean_inc(v_F_5442_);
lean_inc(v_c_5441_);
lean_inc(v_e_5440_);
lean_inc(v_E_5439_);
lean_inc(v_W_5438_);
lean_inc(v_w_5437_);
lean_inc(v_q_5436_);
lean_inc(v_Q_5435_);
lean_inc(v_d_5434_);
lean_inc(v_L_5433_);
lean_inc(v_M_5432_);
lean_inc(v_D_5431_);
lean_inc(v_Y_5430_);
lean_inc(v_u_5429_);
lean_inc(v_y_5428_);
lean_inc(v_G_5427_);
lean_dec(v_date_4156_);
v___x_5464_ = lean_box(0);
v_isShared_5465_ = v_isSharedCheck_5472_;
goto v_resetjp_5463_;
}
v_resetjp_5463_:
{
lean_object* v___x_5467_; 
if (v_isShared_5426_ == 0)
{
lean_ctor_set_tag(v___x_5425_, 1);
lean_ctor_set(v___x_5425_, 0, v_data_4158_);
v___x_5467_ = v___x_5425_;
goto v_reusejp_5466_;
}
else
{
lean_object* v_reuseFailAlloc_5471_; 
v_reuseFailAlloc_5471_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5471_, 0, v_data_4158_);
v___x_5467_ = v_reuseFailAlloc_5471_;
goto v_reusejp_5466_;
}
v_reusejp_5466_:
{
lean_object* v___x_5469_; 
if (v_isShared_5465_ == 0)
{
lean_ctor_set(v___x_5464_, 25, v___x_5467_);
v___x_5469_ = v___x_5464_;
goto v_reusejp_5468_;
}
else
{
lean_object* v_reuseFailAlloc_5470_; 
v_reuseFailAlloc_5470_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_5470_, 0, v_G_5427_);
lean_ctor_set(v_reuseFailAlloc_5470_, 1, v_y_5428_);
lean_ctor_set(v_reuseFailAlloc_5470_, 2, v_u_5429_);
lean_ctor_set(v_reuseFailAlloc_5470_, 3, v_Y_5430_);
lean_ctor_set(v_reuseFailAlloc_5470_, 4, v_D_5431_);
lean_ctor_set(v_reuseFailAlloc_5470_, 5, v_M_5432_);
lean_ctor_set(v_reuseFailAlloc_5470_, 6, v_L_5433_);
lean_ctor_set(v_reuseFailAlloc_5470_, 7, v_d_5434_);
lean_ctor_set(v_reuseFailAlloc_5470_, 8, v_Q_5435_);
lean_ctor_set(v_reuseFailAlloc_5470_, 9, v_q_5436_);
lean_ctor_set(v_reuseFailAlloc_5470_, 10, v_w_5437_);
lean_ctor_set(v_reuseFailAlloc_5470_, 11, v_W_5438_);
lean_ctor_set(v_reuseFailAlloc_5470_, 12, v_E_5439_);
lean_ctor_set(v_reuseFailAlloc_5470_, 13, v_e_5440_);
lean_ctor_set(v_reuseFailAlloc_5470_, 14, v_c_5441_);
lean_ctor_set(v_reuseFailAlloc_5470_, 15, v_F_5442_);
lean_ctor_set(v_reuseFailAlloc_5470_, 16, v_a_5443_);
lean_ctor_set(v_reuseFailAlloc_5470_, 17, v_b_5444_);
lean_ctor_set(v_reuseFailAlloc_5470_, 18, v_B_5445_);
lean_ctor_set(v_reuseFailAlloc_5470_, 19, v_h_5446_);
lean_ctor_set(v_reuseFailAlloc_5470_, 20, v_K_5447_);
lean_ctor_set(v_reuseFailAlloc_5470_, 21, v_k_5448_);
lean_ctor_set(v_reuseFailAlloc_5470_, 22, v_H_5449_);
lean_ctor_set(v_reuseFailAlloc_5470_, 23, v_m_5450_);
lean_ctor_set(v_reuseFailAlloc_5470_, 24, v_s_5451_);
lean_ctor_set(v_reuseFailAlloc_5470_, 25, v___x_5467_);
lean_ctor_set(v_reuseFailAlloc_5470_, 26, v_A_5452_);
lean_ctor_set(v_reuseFailAlloc_5470_, 27, v_n_5453_);
lean_ctor_set(v_reuseFailAlloc_5470_, 28, v_N_5454_);
lean_ctor_set(v_reuseFailAlloc_5470_, 29, v_V_5455_);
lean_ctor_set(v_reuseFailAlloc_5470_, 30, v_z_5456_);
lean_ctor_set(v_reuseFailAlloc_5470_, 31, v_zabbrev_5457_);
lean_ctor_set(v_reuseFailAlloc_5470_, 32, v_v_5458_);
lean_ctor_set(v_reuseFailAlloc_5470_, 33, v_O_5459_);
lean_ctor_set(v_reuseFailAlloc_5470_, 34, v_X_5460_);
lean_ctor_set(v_reuseFailAlloc_5470_, 35, v_x_5461_);
lean_ctor_set(v_reuseFailAlloc_5470_, 36, v_Z_5462_);
v___x_5469_ = v_reuseFailAlloc_5470_;
goto v_reusejp_5468_;
}
v_reusejp_5468_:
{
return v___x_5469_;
}
}
}
}
}
case 26:
{
lean_object* v___x_5477_; uint8_t v_isShared_5478_; uint8_t v_isSharedCheck_5526_; 
v_isSharedCheck_5526_ = !lean_is_exclusive(v_modifier_4157_);
if (v_isSharedCheck_5526_ == 0)
{
lean_object* v_unused_5527_; 
v_unused_5527_ = lean_ctor_get(v_modifier_4157_, 0);
lean_dec(v_unused_5527_);
v___x_5477_ = v_modifier_4157_;
v_isShared_5478_ = v_isSharedCheck_5526_;
goto v_resetjp_5476_;
}
else
{
lean_dec(v_modifier_4157_);
v___x_5477_ = lean_box(0);
v_isShared_5478_ = v_isSharedCheck_5526_;
goto v_resetjp_5476_;
}
v_resetjp_5476_:
{
lean_object* v_G_5479_; lean_object* v_y_5480_; lean_object* v_u_5481_; lean_object* v_Y_5482_; lean_object* v_D_5483_; lean_object* v_M_5484_; lean_object* v_L_5485_; lean_object* v_d_5486_; lean_object* v_Q_5487_; lean_object* v_q_5488_; lean_object* v_w_5489_; lean_object* v_W_5490_; lean_object* v_E_5491_; lean_object* v_e_5492_; lean_object* v_c_5493_; lean_object* v_F_5494_; lean_object* v_a_5495_; lean_object* v_b_5496_; lean_object* v_B_5497_; lean_object* v_h_5498_; lean_object* v_K_5499_; lean_object* v_k_5500_; lean_object* v_H_5501_; lean_object* v_m_5502_; lean_object* v_s_5503_; lean_object* v_S_5504_; lean_object* v_n_5505_; lean_object* v_N_5506_; lean_object* v_V_5507_; lean_object* v_z_5508_; lean_object* v_zabbrev_5509_; lean_object* v_v_5510_; lean_object* v_O_5511_; lean_object* v_X_5512_; lean_object* v_x_5513_; lean_object* v_Z_5514_; lean_object* v___x_5516_; uint8_t v_isShared_5517_; uint8_t v_isSharedCheck_5524_; 
v_G_5479_ = lean_ctor_get(v_date_4156_, 0);
v_y_5480_ = lean_ctor_get(v_date_4156_, 1);
v_u_5481_ = lean_ctor_get(v_date_4156_, 2);
v_Y_5482_ = lean_ctor_get(v_date_4156_, 3);
v_D_5483_ = lean_ctor_get(v_date_4156_, 4);
v_M_5484_ = lean_ctor_get(v_date_4156_, 5);
v_L_5485_ = lean_ctor_get(v_date_4156_, 6);
v_d_5486_ = lean_ctor_get(v_date_4156_, 7);
v_Q_5487_ = lean_ctor_get(v_date_4156_, 8);
v_q_5488_ = lean_ctor_get(v_date_4156_, 9);
v_w_5489_ = lean_ctor_get(v_date_4156_, 10);
v_W_5490_ = lean_ctor_get(v_date_4156_, 11);
v_E_5491_ = lean_ctor_get(v_date_4156_, 12);
v_e_5492_ = lean_ctor_get(v_date_4156_, 13);
v_c_5493_ = lean_ctor_get(v_date_4156_, 14);
v_F_5494_ = lean_ctor_get(v_date_4156_, 15);
v_a_5495_ = lean_ctor_get(v_date_4156_, 16);
v_b_5496_ = lean_ctor_get(v_date_4156_, 17);
v_B_5497_ = lean_ctor_get(v_date_4156_, 18);
v_h_5498_ = lean_ctor_get(v_date_4156_, 19);
v_K_5499_ = lean_ctor_get(v_date_4156_, 20);
v_k_5500_ = lean_ctor_get(v_date_4156_, 21);
v_H_5501_ = lean_ctor_get(v_date_4156_, 22);
v_m_5502_ = lean_ctor_get(v_date_4156_, 23);
v_s_5503_ = lean_ctor_get(v_date_4156_, 24);
v_S_5504_ = lean_ctor_get(v_date_4156_, 25);
v_n_5505_ = lean_ctor_get(v_date_4156_, 27);
v_N_5506_ = lean_ctor_get(v_date_4156_, 28);
v_V_5507_ = lean_ctor_get(v_date_4156_, 29);
v_z_5508_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_5509_ = lean_ctor_get(v_date_4156_, 31);
v_v_5510_ = lean_ctor_get(v_date_4156_, 32);
v_O_5511_ = lean_ctor_get(v_date_4156_, 33);
v_X_5512_ = lean_ctor_get(v_date_4156_, 34);
v_x_5513_ = lean_ctor_get(v_date_4156_, 35);
v_Z_5514_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_5524_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_5524_ == 0)
{
lean_object* v_unused_5525_; 
v_unused_5525_ = lean_ctor_get(v_date_4156_, 26);
lean_dec(v_unused_5525_);
v___x_5516_ = v_date_4156_;
v_isShared_5517_ = v_isSharedCheck_5524_;
goto v_resetjp_5515_;
}
else
{
lean_inc(v_Z_5514_);
lean_inc(v_x_5513_);
lean_inc(v_X_5512_);
lean_inc(v_O_5511_);
lean_inc(v_v_5510_);
lean_inc(v_zabbrev_5509_);
lean_inc(v_z_5508_);
lean_inc(v_V_5507_);
lean_inc(v_N_5506_);
lean_inc(v_n_5505_);
lean_inc(v_S_5504_);
lean_inc(v_s_5503_);
lean_inc(v_m_5502_);
lean_inc(v_H_5501_);
lean_inc(v_k_5500_);
lean_inc(v_K_5499_);
lean_inc(v_h_5498_);
lean_inc(v_B_5497_);
lean_inc(v_b_5496_);
lean_inc(v_a_5495_);
lean_inc(v_F_5494_);
lean_inc(v_c_5493_);
lean_inc(v_e_5492_);
lean_inc(v_E_5491_);
lean_inc(v_W_5490_);
lean_inc(v_w_5489_);
lean_inc(v_q_5488_);
lean_inc(v_Q_5487_);
lean_inc(v_d_5486_);
lean_inc(v_L_5485_);
lean_inc(v_M_5484_);
lean_inc(v_D_5483_);
lean_inc(v_Y_5482_);
lean_inc(v_u_5481_);
lean_inc(v_y_5480_);
lean_inc(v_G_5479_);
lean_dec(v_date_4156_);
v___x_5516_ = lean_box(0);
v_isShared_5517_ = v_isSharedCheck_5524_;
goto v_resetjp_5515_;
}
v_resetjp_5515_:
{
lean_object* v___x_5519_; 
if (v_isShared_5478_ == 0)
{
lean_ctor_set_tag(v___x_5477_, 1);
lean_ctor_set(v___x_5477_, 0, v_data_4158_);
v___x_5519_ = v___x_5477_;
goto v_reusejp_5518_;
}
else
{
lean_object* v_reuseFailAlloc_5523_; 
v_reuseFailAlloc_5523_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5523_, 0, v_data_4158_);
v___x_5519_ = v_reuseFailAlloc_5523_;
goto v_reusejp_5518_;
}
v_reusejp_5518_:
{
lean_object* v___x_5521_; 
if (v_isShared_5517_ == 0)
{
lean_ctor_set(v___x_5516_, 26, v___x_5519_);
v___x_5521_ = v___x_5516_;
goto v_reusejp_5520_;
}
else
{
lean_object* v_reuseFailAlloc_5522_; 
v_reuseFailAlloc_5522_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_5522_, 0, v_G_5479_);
lean_ctor_set(v_reuseFailAlloc_5522_, 1, v_y_5480_);
lean_ctor_set(v_reuseFailAlloc_5522_, 2, v_u_5481_);
lean_ctor_set(v_reuseFailAlloc_5522_, 3, v_Y_5482_);
lean_ctor_set(v_reuseFailAlloc_5522_, 4, v_D_5483_);
lean_ctor_set(v_reuseFailAlloc_5522_, 5, v_M_5484_);
lean_ctor_set(v_reuseFailAlloc_5522_, 6, v_L_5485_);
lean_ctor_set(v_reuseFailAlloc_5522_, 7, v_d_5486_);
lean_ctor_set(v_reuseFailAlloc_5522_, 8, v_Q_5487_);
lean_ctor_set(v_reuseFailAlloc_5522_, 9, v_q_5488_);
lean_ctor_set(v_reuseFailAlloc_5522_, 10, v_w_5489_);
lean_ctor_set(v_reuseFailAlloc_5522_, 11, v_W_5490_);
lean_ctor_set(v_reuseFailAlloc_5522_, 12, v_E_5491_);
lean_ctor_set(v_reuseFailAlloc_5522_, 13, v_e_5492_);
lean_ctor_set(v_reuseFailAlloc_5522_, 14, v_c_5493_);
lean_ctor_set(v_reuseFailAlloc_5522_, 15, v_F_5494_);
lean_ctor_set(v_reuseFailAlloc_5522_, 16, v_a_5495_);
lean_ctor_set(v_reuseFailAlloc_5522_, 17, v_b_5496_);
lean_ctor_set(v_reuseFailAlloc_5522_, 18, v_B_5497_);
lean_ctor_set(v_reuseFailAlloc_5522_, 19, v_h_5498_);
lean_ctor_set(v_reuseFailAlloc_5522_, 20, v_K_5499_);
lean_ctor_set(v_reuseFailAlloc_5522_, 21, v_k_5500_);
lean_ctor_set(v_reuseFailAlloc_5522_, 22, v_H_5501_);
lean_ctor_set(v_reuseFailAlloc_5522_, 23, v_m_5502_);
lean_ctor_set(v_reuseFailAlloc_5522_, 24, v_s_5503_);
lean_ctor_set(v_reuseFailAlloc_5522_, 25, v_S_5504_);
lean_ctor_set(v_reuseFailAlloc_5522_, 26, v___x_5519_);
lean_ctor_set(v_reuseFailAlloc_5522_, 27, v_n_5505_);
lean_ctor_set(v_reuseFailAlloc_5522_, 28, v_N_5506_);
lean_ctor_set(v_reuseFailAlloc_5522_, 29, v_V_5507_);
lean_ctor_set(v_reuseFailAlloc_5522_, 30, v_z_5508_);
lean_ctor_set(v_reuseFailAlloc_5522_, 31, v_zabbrev_5509_);
lean_ctor_set(v_reuseFailAlloc_5522_, 32, v_v_5510_);
lean_ctor_set(v_reuseFailAlloc_5522_, 33, v_O_5511_);
lean_ctor_set(v_reuseFailAlloc_5522_, 34, v_X_5512_);
lean_ctor_set(v_reuseFailAlloc_5522_, 35, v_x_5513_);
lean_ctor_set(v_reuseFailAlloc_5522_, 36, v_Z_5514_);
v___x_5521_ = v_reuseFailAlloc_5522_;
goto v_reusejp_5520_;
}
v_reusejp_5520_:
{
return v___x_5521_;
}
}
}
}
}
case 27:
{
lean_object* v___x_5529_; uint8_t v_isShared_5530_; uint8_t v_isSharedCheck_5578_; 
v_isSharedCheck_5578_ = !lean_is_exclusive(v_modifier_4157_);
if (v_isSharedCheck_5578_ == 0)
{
lean_object* v_unused_5579_; 
v_unused_5579_ = lean_ctor_get(v_modifier_4157_, 0);
lean_dec(v_unused_5579_);
v___x_5529_ = v_modifier_4157_;
v_isShared_5530_ = v_isSharedCheck_5578_;
goto v_resetjp_5528_;
}
else
{
lean_dec(v_modifier_4157_);
v___x_5529_ = lean_box(0);
v_isShared_5530_ = v_isSharedCheck_5578_;
goto v_resetjp_5528_;
}
v_resetjp_5528_:
{
lean_object* v_G_5531_; lean_object* v_y_5532_; lean_object* v_u_5533_; lean_object* v_Y_5534_; lean_object* v_D_5535_; lean_object* v_M_5536_; lean_object* v_L_5537_; lean_object* v_d_5538_; lean_object* v_Q_5539_; lean_object* v_q_5540_; lean_object* v_w_5541_; lean_object* v_W_5542_; lean_object* v_E_5543_; lean_object* v_e_5544_; lean_object* v_c_5545_; lean_object* v_F_5546_; lean_object* v_a_5547_; lean_object* v_b_5548_; lean_object* v_B_5549_; lean_object* v_h_5550_; lean_object* v_K_5551_; lean_object* v_k_5552_; lean_object* v_H_5553_; lean_object* v_m_5554_; lean_object* v_s_5555_; lean_object* v_S_5556_; lean_object* v_A_5557_; lean_object* v_N_5558_; lean_object* v_V_5559_; lean_object* v_z_5560_; lean_object* v_zabbrev_5561_; lean_object* v_v_5562_; lean_object* v_O_5563_; lean_object* v_X_5564_; lean_object* v_x_5565_; lean_object* v_Z_5566_; lean_object* v___x_5568_; uint8_t v_isShared_5569_; uint8_t v_isSharedCheck_5576_; 
v_G_5531_ = lean_ctor_get(v_date_4156_, 0);
v_y_5532_ = lean_ctor_get(v_date_4156_, 1);
v_u_5533_ = lean_ctor_get(v_date_4156_, 2);
v_Y_5534_ = lean_ctor_get(v_date_4156_, 3);
v_D_5535_ = lean_ctor_get(v_date_4156_, 4);
v_M_5536_ = lean_ctor_get(v_date_4156_, 5);
v_L_5537_ = lean_ctor_get(v_date_4156_, 6);
v_d_5538_ = lean_ctor_get(v_date_4156_, 7);
v_Q_5539_ = lean_ctor_get(v_date_4156_, 8);
v_q_5540_ = lean_ctor_get(v_date_4156_, 9);
v_w_5541_ = lean_ctor_get(v_date_4156_, 10);
v_W_5542_ = lean_ctor_get(v_date_4156_, 11);
v_E_5543_ = lean_ctor_get(v_date_4156_, 12);
v_e_5544_ = lean_ctor_get(v_date_4156_, 13);
v_c_5545_ = lean_ctor_get(v_date_4156_, 14);
v_F_5546_ = lean_ctor_get(v_date_4156_, 15);
v_a_5547_ = lean_ctor_get(v_date_4156_, 16);
v_b_5548_ = lean_ctor_get(v_date_4156_, 17);
v_B_5549_ = lean_ctor_get(v_date_4156_, 18);
v_h_5550_ = lean_ctor_get(v_date_4156_, 19);
v_K_5551_ = lean_ctor_get(v_date_4156_, 20);
v_k_5552_ = lean_ctor_get(v_date_4156_, 21);
v_H_5553_ = lean_ctor_get(v_date_4156_, 22);
v_m_5554_ = lean_ctor_get(v_date_4156_, 23);
v_s_5555_ = lean_ctor_get(v_date_4156_, 24);
v_S_5556_ = lean_ctor_get(v_date_4156_, 25);
v_A_5557_ = lean_ctor_get(v_date_4156_, 26);
v_N_5558_ = lean_ctor_get(v_date_4156_, 28);
v_V_5559_ = lean_ctor_get(v_date_4156_, 29);
v_z_5560_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_5561_ = lean_ctor_get(v_date_4156_, 31);
v_v_5562_ = lean_ctor_get(v_date_4156_, 32);
v_O_5563_ = lean_ctor_get(v_date_4156_, 33);
v_X_5564_ = lean_ctor_get(v_date_4156_, 34);
v_x_5565_ = lean_ctor_get(v_date_4156_, 35);
v_Z_5566_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_5576_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_5576_ == 0)
{
lean_object* v_unused_5577_; 
v_unused_5577_ = lean_ctor_get(v_date_4156_, 27);
lean_dec(v_unused_5577_);
v___x_5568_ = v_date_4156_;
v_isShared_5569_ = v_isSharedCheck_5576_;
goto v_resetjp_5567_;
}
else
{
lean_inc(v_Z_5566_);
lean_inc(v_x_5565_);
lean_inc(v_X_5564_);
lean_inc(v_O_5563_);
lean_inc(v_v_5562_);
lean_inc(v_zabbrev_5561_);
lean_inc(v_z_5560_);
lean_inc(v_V_5559_);
lean_inc(v_N_5558_);
lean_inc(v_A_5557_);
lean_inc(v_S_5556_);
lean_inc(v_s_5555_);
lean_inc(v_m_5554_);
lean_inc(v_H_5553_);
lean_inc(v_k_5552_);
lean_inc(v_K_5551_);
lean_inc(v_h_5550_);
lean_inc(v_B_5549_);
lean_inc(v_b_5548_);
lean_inc(v_a_5547_);
lean_inc(v_F_5546_);
lean_inc(v_c_5545_);
lean_inc(v_e_5544_);
lean_inc(v_E_5543_);
lean_inc(v_W_5542_);
lean_inc(v_w_5541_);
lean_inc(v_q_5540_);
lean_inc(v_Q_5539_);
lean_inc(v_d_5538_);
lean_inc(v_L_5537_);
lean_inc(v_M_5536_);
lean_inc(v_D_5535_);
lean_inc(v_Y_5534_);
lean_inc(v_u_5533_);
lean_inc(v_y_5532_);
lean_inc(v_G_5531_);
lean_dec(v_date_4156_);
v___x_5568_ = lean_box(0);
v_isShared_5569_ = v_isSharedCheck_5576_;
goto v_resetjp_5567_;
}
v_resetjp_5567_:
{
lean_object* v___x_5571_; 
if (v_isShared_5530_ == 0)
{
lean_ctor_set_tag(v___x_5529_, 1);
lean_ctor_set(v___x_5529_, 0, v_data_4158_);
v___x_5571_ = v___x_5529_;
goto v_reusejp_5570_;
}
else
{
lean_object* v_reuseFailAlloc_5575_; 
v_reuseFailAlloc_5575_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5575_, 0, v_data_4158_);
v___x_5571_ = v_reuseFailAlloc_5575_;
goto v_reusejp_5570_;
}
v_reusejp_5570_:
{
lean_object* v___x_5573_; 
if (v_isShared_5569_ == 0)
{
lean_ctor_set(v___x_5568_, 27, v___x_5571_);
v___x_5573_ = v___x_5568_;
goto v_reusejp_5572_;
}
else
{
lean_object* v_reuseFailAlloc_5574_; 
v_reuseFailAlloc_5574_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_5574_, 0, v_G_5531_);
lean_ctor_set(v_reuseFailAlloc_5574_, 1, v_y_5532_);
lean_ctor_set(v_reuseFailAlloc_5574_, 2, v_u_5533_);
lean_ctor_set(v_reuseFailAlloc_5574_, 3, v_Y_5534_);
lean_ctor_set(v_reuseFailAlloc_5574_, 4, v_D_5535_);
lean_ctor_set(v_reuseFailAlloc_5574_, 5, v_M_5536_);
lean_ctor_set(v_reuseFailAlloc_5574_, 6, v_L_5537_);
lean_ctor_set(v_reuseFailAlloc_5574_, 7, v_d_5538_);
lean_ctor_set(v_reuseFailAlloc_5574_, 8, v_Q_5539_);
lean_ctor_set(v_reuseFailAlloc_5574_, 9, v_q_5540_);
lean_ctor_set(v_reuseFailAlloc_5574_, 10, v_w_5541_);
lean_ctor_set(v_reuseFailAlloc_5574_, 11, v_W_5542_);
lean_ctor_set(v_reuseFailAlloc_5574_, 12, v_E_5543_);
lean_ctor_set(v_reuseFailAlloc_5574_, 13, v_e_5544_);
lean_ctor_set(v_reuseFailAlloc_5574_, 14, v_c_5545_);
lean_ctor_set(v_reuseFailAlloc_5574_, 15, v_F_5546_);
lean_ctor_set(v_reuseFailAlloc_5574_, 16, v_a_5547_);
lean_ctor_set(v_reuseFailAlloc_5574_, 17, v_b_5548_);
lean_ctor_set(v_reuseFailAlloc_5574_, 18, v_B_5549_);
lean_ctor_set(v_reuseFailAlloc_5574_, 19, v_h_5550_);
lean_ctor_set(v_reuseFailAlloc_5574_, 20, v_K_5551_);
lean_ctor_set(v_reuseFailAlloc_5574_, 21, v_k_5552_);
lean_ctor_set(v_reuseFailAlloc_5574_, 22, v_H_5553_);
lean_ctor_set(v_reuseFailAlloc_5574_, 23, v_m_5554_);
lean_ctor_set(v_reuseFailAlloc_5574_, 24, v_s_5555_);
lean_ctor_set(v_reuseFailAlloc_5574_, 25, v_S_5556_);
lean_ctor_set(v_reuseFailAlloc_5574_, 26, v_A_5557_);
lean_ctor_set(v_reuseFailAlloc_5574_, 27, v___x_5571_);
lean_ctor_set(v_reuseFailAlloc_5574_, 28, v_N_5558_);
lean_ctor_set(v_reuseFailAlloc_5574_, 29, v_V_5559_);
lean_ctor_set(v_reuseFailAlloc_5574_, 30, v_z_5560_);
lean_ctor_set(v_reuseFailAlloc_5574_, 31, v_zabbrev_5561_);
lean_ctor_set(v_reuseFailAlloc_5574_, 32, v_v_5562_);
lean_ctor_set(v_reuseFailAlloc_5574_, 33, v_O_5563_);
lean_ctor_set(v_reuseFailAlloc_5574_, 34, v_X_5564_);
lean_ctor_set(v_reuseFailAlloc_5574_, 35, v_x_5565_);
lean_ctor_set(v_reuseFailAlloc_5574_, 36, v_Z_5566_);
v___x_5573_ = v_reuseFailAlloc_5574_;
goto v_reusejp_5572_;
}
v_reusejp_5572_:
{
return v___x_5573_;
}
}
}
}
}
case 28:
{
lean_object* v___x_5581_; uint8_t v_isShared_5582_; uint8_t v_isSharedCheck_5630_; 
v_isSharedCheck_5630_ = !lean_is_exclusive(v_modifier_4157_);
if (v_isSharedCheck_5630_ == 0)
{
lean_object* v_unused_5631_; 
v_unused_5631_ = lean_ctor_get(v_modifier_4157_, 0);
lean_dec(v_unused_5631_);
v___x_5581_ = v_modifier_4157_;
v_isShared_5582_ = v_isSharedCheck_5630_;
goto v_resetjp_5580_;
}
else
{
lean_dec(v_modifier_4157_);
v___x_5581_ = lean_box(0);
v_isShared_5582_ = v_isSharedCheck_5630_;
goto v_resetjp_5580_;
}
v_resetjp_5580_:
{
lean_object* v_G_5583_; lean_object* v_y_5584_; lean_object* v_u_5585_; lean_object* v_Y_5586_; lean_object* v_D_5587_; lean_object* v_M_5588_; lean_object* v_L_5589_; lean_object* v_d_5590_; lean_object* v_Q_5591_; lean_object* v_q_5592_; lean_object* v_w_5593_; lean_object* v_W_5594_; lean_object* v_E_5595_; lean_object* v_e_5596_; lean_object* v_c_5597_; lean_object* v_F_5598_; lean_object* v_a_5599_; lean_object* v_b_5600_; lean_object* v_B_5601_; lean_object* v_h_5602_; lean_object* v_K_5603_; lean_object* v_k_5604_; lean_object* v_H_5605_; lean_object* v_m_5606_; lean_object* v_s_5607_; lean_object* v_S_5608_; lean_object* v_A_5609_; lean_object* v_n_5610_; lean_object* v_V_5611_; lean_object* v_z_5612_; lean_object* v_zabbrev_5613_; lean_object* v_v_5614_; lean_object* v_O_5615_; lean_object* v_X_5616_; lean_object* v_x_5617_; lean_object* v_Z_5618_; lean_object* v___x_5620_; uint8_t v_isShared_5621_; uint8_t v_isSharedCheck_5628_; 
v_G_5583_ = lean_ctor_get(v_date_4156_, 0);
v_y_5584_ = lean_ctor_get(v_date_4156_, 1);
v_u_5585_ = lean_ctor_get(v_date_4156_, 2);
v_Y_5586_ = lean_ctor_get(v_date_4156_, 3);
v_D_5587_ = lean_ctor_get(v_date_4156_, 4);
v_M_5588_ = lean_ctor_get(v_date_4156_, 5);
v_L_5589_ = lean_ctor_get(v_date_4156_, 6);
v_d_5590_ = lean_ctor_get(v_date_4156_, 7);
v_Q_5591_ = lean_ctor_get(v_date_4156_, 8);
v_q_5592_ = lean_ctor_get(v_date_4156_, 9);
v_w_5593_ = lean_ctor_get(v_date_4156_, 10);
v_W_5594_ = lean_ctor_get(v_date_4156_, 11);
v_E_5595_ = lean_ctor_get(v_date_4156_, 12);
v_e_5596_ = lean_ctor_get(v_date_4156_, 13);
v_c_5597_ = lean_ctor_get(v_date_4156_, 14);
v_F_5598_ = lean_ctor_get(v_date_4156_, 15);
v_a_5599_ = lean_ctor_get(v_date_4156_, 16);
v_b_5600_ = lean_ctor_get(v_date_4156_, 17);
v_B_5601_ = lean_ctor_get(v_date_4156_, 18);
v_h_5602_ = lean_ctor_get(v_date_4156_, 19);
v_K_5603_ = lean_ctor_get(v_date_4156_, 20);
v_k_5604_ = lean_ctor_get(v_date_4156_, 21);
v_H_5605_ = lean_ctor_get(v_date_4156_, 22);
v_m_5606_ = lean_ctor_get(v_date_4156_, 23);
v_s_5607_ = lean_ctor_get(v_date_4156_, 24);
v_S_5608_ = lean_ctor_get(v_date_4156_, 25);
v_A_5609_ = lean_ctor_get(v_date_4156_, 26);
v_n_5610_ = lean_ctor_get(v_date_4156_, 27);
v_V_5611_ = lean_ctor_get(v_date_4156_, 29);
v_z_5612_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_5613_ = lean_ctor_get(v_date_4156_, 31);
v_v_5614_ = lean_ctor_get(v_date_4156_, 32);
v_O_5615_ = lean_ctor_get(v_date_4156_, 33);
v_X_5616_ = lean_ctor_get(v_date_4156_, 34);
v_x_5617_ = lean_ctor_get(v_date_4156_, 35);
v_Z_5618_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_5628_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_5628_ == 0)
{
lean_object* v_unused_5629_; 
v_unused_5629_ = lean_ctor_get(v_date_4156_, 28);
lean_dec(v_unused_5629_);
v___x_5620_ = v_date_4156_;
v_isShared_5621_ = v_isSharedCheck_5628_;
goto v_resetjp_5619_;
}
else
{
lean_inc(v_Z_5618_);
lean_inc(v_x_5617_);
lean_inc(v_X_5616_);
lean_inc(v_O_5615_);
lean_inc(v_v_5614_);
lean_inc(v_zabbrev_5613_);
lean_inc(v_z_5612_);
lean_inc(v_V_5611_);
lean_inc(v_n_5610_);
lean_inc(v_A_5609_);
lean_inc(v_S_5608_);
lean_inc(v_s_5607_);
lean_inc(v_m_5606_);
lean_inc(v_H_5605_);
lean_inc(v_k_5604_);
lean_inc(v_K_5603_);
lean_inc(v_h_5602_);
lean_inc(v_B_5601_);
lean_inc(v_b_5600_);
lean_inc(v_a_5599_);
lean_inc(v_F_5598_);
lean_inc(v_c_5597_);
lean_inc(v_e_5596_);
lean_inc(v_E_5595_);
lean_inc(v_W_5594_);
lean_inc(v_w_5593_);
lean_inc(v_q_5592_);
lean_inc(v_Q_5591_);
lean_inc(v_d_5590_);
lean_inc(v_L_5589_);
lean_inc(v_M_5588_);
lean_inc(v_D_5587_);
lean_inc(v_Y_5586_);
lean_inc(v_u_5585_);
lean_inc(v_y_5584_);
lean_inc(v_G_5583_);
lean_dec(v_date_4156_);
v___x_5620_ = lean_box(0);
v_isShared_5621_ = v_isSharedCheck_5628_;
goto v_resetjp_5619_;
}
v_resetjp_5619_:
{
lean_object* v___x_5623_; 
if (v_isShared_5582_ == 0)
{
lean_ctor_set_tag(v___x_5581_, 1);
lean_ctor_set(v___x_5581_, 0, v_data_4158_);
v___x_5623_ = v___x_5581_;
goto v_reusejp_5622_;
}
else
{
lean_object* v_reuseFailAlloc_5627_; 
v_reuseFailAlloc_5627_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5627_, 0, v_data_4158_);
v___x_5623_ = v_reuseFailAlloc_5627_;
goto v_reusejp_5622_;
}
v_reusejp_5622_:
{
lean_object* v___x_5625_; 
if (v_isShared_5621_ == 0)
{
lean_ctor_set(v___x_5620_, 28, v___x_5623_);
v___x_5625_ = v___x_5620_;
goto v_reusejp_5624_;
}
else
{
lean_object* v_reuseFailAlloc_5626_; 
v_reuseFailAlloc_5626_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_5626_, 0, v_G_5583_);
lean_ctor_set(v_reuseFailAlloc_5626_, 1, v_y_5584_);
lean_ctor_set(v_reuseFailAlloc_5626_, 2, v_u_5585_);
lean_ctor_set(v_reuseFailAlloc_5626_, 3, v_Y_5586_);
lean_ctor_set(v_reuseFailAlloc_5626_, 4, v_D_5587_);
lean_ctor_set(v_reuseFailAlloc_5626_, 5, v_M_5588_);
lean_ctor_set(v_reuseFailAlloc_5626_, 6, v_L_5589_);
lean_ctor_set(v_reuseFailAlloc_5626_, 7, v_d_5590_);
lean_ctor_set(v_reuseFailAlloc_5626_, 8, v_Q_5591_);
lean_ctor_set(v_reuseFailAlloc_5626_, 9, v_q_5592_);
lean_ctor_set(v_reuseFailAlloc_5626_, 10, v_w_5593_);
lean_ctor_set(v_reuseFailAlloc_5626_, 11, v_W_5594_);
lean_ctor_set(v_reuseFailAlloc_5626_, 12, v_E_5595_);
lean_ctor_set(v_reuseFailAlloc_5626_, 13, v_e_5596_);
lean_ctor_set(v_reuseFailAlloc_5626_, 14, v_c_5597_);
lean_ctor_set(v_reuseFailAlloc_5626_, 15, v_F_5598_);
lean_ctor_set(v_reuseFailAlloc_5626_, 16, v_a_5599_);
lean_ctor_set(v_reuseFailAlloc_5626_, 17, v_b_5600_);
lean_ctor_set(v_reuseFailAlloc_5626_, 18, v_B_5601_);
lean_ctor_set(v_reuseFailAlloc_5626_, 19, v_h_5602_);
lean_ctor_set(v_reuseFailAlloc_5626_, 20, v_K_5603_);
lean_ctor_set(v_reuseFailAlloc_5626_, 21, v_k_5604_);
lean_ctor_set(v_reuseFailAlloc_5626_, 22, v_H_5605_);
lean_ctor_set(v_reuseFailAlloc_5626_, 23, v_m_5606_);
lean_ctor_set(v_reuseFailAlloc_5626_, 24, v_s_5607_);
lean_ctor_set(v_reuseFailAlloc_5626_, 25, v_S_5608_);
lean_ctor_set(v_reuseFailAlloc_5626_, 26, v_A_5609_);
lean_ctor_set(v_reuseFailAlloc_5626_, 27, v_n_5610_);
lean_ctor_set(v_reuseFailAlloc_5626_, 28, v___x_5623_);
lean_ctor_set(v_reuseFailAlloc_5626_, 29, v_V_5611_);
lean_ctor_set(v_reuseFailAlloc_5626_, 30, v_z_5612_);
lean_ctor_set(v_reuseFailAlloc_5626_, 31, v_zabbrev_5613_);
lean_ctor_set(v_reuseFailAlloc_5626_, 32, v_v_5614_);
lean_ctor_set(v_reuseFailAlloc_5626_, 33, v_O_5615_);
lean_ctor_set(v_reuseFailAlloc_5626_, 34, v_X_5616_);
lean_ctor_set(v_reuseFailAlloc_5626_, 35, v_x_5617_);
lean_ctor_set(v_reuseFailAlloc_5626_, 36, v_Z_5618_);
v___x_5625_ = v_reuseFailAlloc_5626_;
goto v_reusejp_5624_;
}
v_reusejp_5624_:
{
return v___x_5625_;
}
}
}
}
}
case 29:
{
lean_object* v_G_5632_; lean_object* v_y_5633_; lean_object* v_u_5634_; lean_object* v_Y_5635_; lean_object* v_D_5636_; lean_object* v_M_5637_; lean_object* v_L_5638_; lean_object* v_d_5639_; lean_object* v_Q_5640_; lean_object* v_q_5641_; lean_object* v_w_5642_; lean_object* v_W_5643_; lean_object* v_E_5644_; lean_object* v_e_5645_; lean_object* v_c_5646_; lean_object* v_F_5647_; lean_object* v_a_5648_; lean_object* v_b_5649_; lean_object* v_B_5650_; lean_object* v_h_5651_; lean_object* v_K_5652_; lean_object* v_k_5653_; lean_object* v_H_5654_; lean_object* v_m_5655_; lean_object* v_s_5656_; lean_object* v_S_5657_; lean_object* v_A_5658_; lean_object* v_n_5659_; lean_object* v_N_5660_; lean_object* v_z_5661_; lean_object* v_zabbrev_5662_; lean_object* v_v_5663_; lean_object* v_O_5664_; lean_object* v_X_5665_; lean_object* v_x_5666_; lean_object* v_Z_5667_; lean_object* v___x_5669_; uint8_t v_isShared_5670_; uint8_t v_isSharedCheck_5675_; 
lean_dec_ref_known(v_modifier_4157_, 0);
v_G_5632_ = lean_ctor_get(v_date_4156_, 0);
v_y_5633_ = lean_ctor_get(v_date_4156_, 1);
v_u_5634_ = lean_ctor_get(v_date_4156_, 2);
v_Y_5635_ = lean_ctor_get(v_date_4156_, 3);
v_D_5636_ = lean_ctor_get(v_date_4156_, 4);
v_M_5637_ = lean_ctor_get(v_date_4156_, 5);
v_L_5638_ = lean_ctor_get(v_date_4156_, 6);
v_d_5639_ = lean_ctor_get(v_date_4156_, 7);
v_Q_5640_ = lean_ctor_get(v_date_4156_, 8);
v_q_5641_ = lean_ctor_get(v_date_4156_, 9);
v_w_5642_ = lean_ctor_get(v_date_4156_, 10);
v_W_5643_ = lean_ctor_get(v_date_4156_, 11);
v_E_5644_ = lean_ctor_get(v_date_4156_, 12);
v_e_5645_ = lean_ctor_get(v_date_4156_, 13);
v_c_5646_ = lean_ctor_get(v_date_4156_, 14);
v_F_5647_ = lean_ctor_get(v_date_4156_, 15);
v_a_5648_ = lean_ctor_get(v_date_4156_, 16);
v_b_5649_ = lean_ctor_get(v_date_4156_, 17);
v_B_5650_ = lean_ctor_get(v_date_4156_, 18);
v_h_5651_ = lean_ctor_get(v_date_4156_, 19);
v_K_5652_ = lean_ctor_get(v_date_4156_, 20);
v_k_5653_ = lean_ctor_get(v_date_4156_, 21);
v_H_5654_ = lean_ctor_get(v_date_4156_, 22);
v_m_5655_ = lean_ctor_get(v_date_4156_, 23);
v_s_5656_ = lean_ctor_get(v_date_4156_, 24);
v_S_5657_ = lean_ctor_get(v_date_4156_, 25);
v_A_5658_ = lean_ctor_get(v_date_4156_, 26);
v_n_5659_ = lean_ctor_get(v_date_4156_, 27);
v_N_5660_ = lean_ctor_get(v_date_4156_, 28);
v_z_5661_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_5662_ = lean_ctor_get(v_date_4156_, 31);
v_v_5663_ = lean_ctor_get(v_date_4156_, 32);
v_O_5664_ = lean_ctor_get(v_date_4156_, 33);
v_X_5665_ = lean_ctor_get(v_date_4156_, 34);
v_x_5666_ = lean_ctor_get(v_date_4156_, 35);
v_Z_5667_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_5675_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_5675_ == 0)
{
lean_object* v_unused_5676_; 
v_unused_5676_ = lean_ctor_get(v_date_4156_, 29);
lean_dec(v_unused_5676_);
v___x_5669_ = v_date_4156_;
v_isShared_5670_ = v_isSharedCheck_5675_;
goto v_resetjp_5668_;
}
else
{
lean_inc(v_Z_5667_);
lean_inc(v_x_5666_);
lean_inc(v_X_5665_);
lean_inc(v_O_5664_);
lean_inc(v_v_5663_);
lean_inc(v_zabbrev_5662_);
lean_inc(v_z_5661_);
lean_inc(v_N_5660_);
lean_inc(v_n_5659_);
lean_inc(v_A_5658_);
lean_inc(v_S_5657_);
lean_inc(v_s_5656_);
lean_inc(v_m_5655_);
lean_inc(v_H_5654_);
lean_inc(v_k_5653_);
lean_inc(v_K_5652_);
lean_inc(v_h_5651_);
lean_inc(v_B_5650_);
lean_inc(v_b_5649_);
lean_inc(v_a_5648_);
lean_inc(v_F_5647_);
lean_inc(v_c_5646_);
lean_inc(v_e_5645_);
lean_inc(v_E_5644_);
lean_inc(v_W_5643_);
lean_inc(v_w_5642_);
lean_inc(v_q_5641_);
lean_inc(v_Q_5640_);
lean_inc(v_d_5639_);
lean_inc(v_L_5638_);
lean_inc(v_M_5637_);
lean_inc(v_D_5636_);
lean_inc(v_Y_5635_);
lean_inc(v_u_5634_);
lean_inc(v_y_5633_);
lean_inc(v_G_5632_);
lean_dec(v_date_4156_);
v___x_5669_ = lean_box(0);
v_isShared_5670_ = v_isSharedCheck_5675_;
goto v_resetjp_5668_;
}
v_resetjp_5668_:
{
lean_object* v___x_5671_; lean_object* v___x_5673_; 
v___x_5671_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5671_, 0, v_data_4158_);
if (v_isShared_5670_ == 0)
{
lean_ctor_set(v___x_5669_, 29, v___x_5671_);
v___x_5673_ = v___x_5669_;
goto v_reusejp_5672_;
}
else
{
lean_object* v_reuseFailAlloc_5674_; 
v_reuseFailAlloc_5674_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_5674_, 0, v_G_5632_);
lean_ctor_set(v_reuseFailAlloc_5674_, 1, v_y_5633_);
lean_ctor_set(v_reuseFailAlloc_5674_, 2, v_u_5634_);
lean_ctor_set(v_reuseFailAlloc_5674_, 3, v_Y_5635_);
lean_ctor_set(v_reuseFailAlloc_5674_, 4, v_D_5636_);
lean_ctor_set(v_reuseFailAlloc_5674_, 5, v_M_5637_);
lean_ctor_set(v_reuseFailAlloc_5674_, 6, v_L_5638_);
lean_ctor_set(v_reuseFailAlloc_5674_, 7, v_d_5639_);
lean_ctor_set(v_reuseFailAlloc_5674_, 8, v_Q_5640_);
lean_ctor_set(v_reuseFailAlloc_5674_, 9, v_q_5641_);
lean_ctor_set(v_reuseFailAlloc_5674_, 10, v_w_5642_);
lean_ctor_set(v_reuseFailAlloc_5674_, 11, v_W_5643_);
lean_ctor_set(v_reuseFailAlloc_5674_, 12, v_E_5644_);
lean_ctor_set(v_reuseFailAlloc_5674_, 13, v_e_5645_);
lean_ctor_set(v_reuseFailAlloc_5674_, 14, v_c_5646_);
lean_ctor_set(v_reuseFailAlloc_5674_, 15, v_F_5647_);
lean_ctor_set(v_reuseFailAlloc_5674_, 16, v_a_5648_);
lean_ctor_set(v_reuseFailAlloc_5674_, 17, v_b_5649_);
lean_ctor_set(v_reuseFailAlloc_5674_, 18, v_B_5650_);
lean_ctor_set(v_reuseFailAlloc_5674_, 19, v_h_5651_);
lean_ctor_set(v_reuseFailAlloc_5674_, 20, v_K_5652_);
lean_ctor_set(v_reuseFailAlloc_5674_, 21, v_k_5653_);
lean_ctor_set(v_reuseFailAlloc_5674_, 22, v_H_5654_);
lean_ctor_set(v_reuseFailAlloc_5674_, 23, v_m_5655_);
lean_ctor_set(v_reuseFailAlloc_5674_, 24, v_s_5656_);
lean_ctor_set(v_reuseFailAlloc_5674_, 25, v_S_5657_);
lean_ctor_set(v_reuseFailAlloc_5674_, 26, v_A_5658_);
lean_ctor_set(v_reuseFailAlloc_5674_, 27, v_n_5659_);
lean_ctor_set(v_reuseFailAlloc_5674_, 28, v_N_5660_);
lean_ctor_set(v_reuseFailAlloc_5674_, 29, v___x_5671_);
lean_ctor_set(v_reuseFailAlloc_5674_, 30, v_z_5661_);
lean_ctor_set(v_reuseFailAlloc_5674_, 31, v_zabbrev_5662_);
lean_ctor_set(v_reuseFailAlloc_5674_, 32, v_v_5663_);
lean_ctor_set(v_reuseFailAlloc_5674_, 33, v_O_5664_);
lean_ctor_set(v_reuseFailAlloc_5674_, 34, v_X_5665_);
lean_ctor_set(v_reuseFailAlloc_5674_, 35, v_x_5666_);
lean_ctor_set(v_reuseFailAlloc_5674_, 36, v_Z_5667_);
v___x_5673_ = v_reuseFailAlloc_5674_;
goto v_reusejp_5672_;
}
v_reusejp_5672_:
{
return v___x_5673_;
}
}
}
case 30:
{
uint8_t v_presentation_5677_; 
v_presentation_5677_ = lean_ctor_get_uint8(v_modifier_4157_, 0);
lean_dec_ref_known(v_modifier_4157_, 0);
if (v_presentation_5677_ == 0)
{
lean_object* v_G_5678_; lean_object* v_y_5679_; lean_object* v_u_5680_; lean_object* v_Y_5681_; lean_object* v_D_5682_; lean_object* v_M_5683_; lean_object* v_L_5684_; lean_object* v_d_5685_; lean_object* v_Q_5686_; lean_object* v_q_5687_; lean_object* v_w_5688_; lean_object* v_W_5689_; lean_object* v_E_5690_; lean_object* v_e_5691_; lean_object* v_c_5692_; lean_object* v_F_5693_; lean_object* v_a_5694_; lean_object* v_b_5695_; lean_object* v_B_5696_; lean_object* v_h_5697_; lean_object* v_K_5698_; lean_object* v_k_5699_; lean_object* v_H_5700_; lean_object* v_m_5701_; lean_object* v_s_5702_; lean_object* v_S_5703_; lean_object* v_A_5704_; lean_object* v_n_5705_; lean_object* v_N_5706_; lean_object* v_V_5707_; lean_object* v_z_5708_; lean_object* v_v_5709_; lean_object* v_O_5710_; lean_object* v_X_5711_; lean_object* v_x_5712_; lean_object* v_Z_5713_; lean_object* v___x_5715_; uint8_t v_isShared_5716_; uint8_t v_isSharedCheck_5721_; 
v_G_5678_ = lean_ctor_get(v_date_4156_, 0);
v_y_5679_ = lean_ctor_get(v_date_4156_, 1);
v_u_5680_ = lean_ctor_get(v_date_4156_, 2);
v_Y_5681_ = lean_ctor_get(v_date_4156_, 3);
v_D_5682_ = lean_ctor_get(v_date_4156_, 4);
v_M_5683_ = lean_ctor_get(v_date_4156_, 5);
v_L_5684_ = lean_ctor_get(v_date_4156_, 6);
v_d_5685_ = lean_ctor_get(v_date_4156_, 7);
v_Q_5686_ = lean_ctor_get(v_date_4156_, 8);
v_q_5687_ = lean_ctor_get(v_date_4156_, 9);
v_w_5688_ = lean_ctor_get(v_date_4156_, 10);
v_W_5689_ = lean_ctor_get(v_date_4156_, 11);
v_E_5690_ = lean_ctor_get(v_date_4156_, 12);
v_e_5691_ = lean_ctor_get(v_date_4156_, 13);
v_c_5692_ = lean_ctor_get(v_date_4156_, 14);
v_F_5693_ = lean_ctor_get(v_date_4156_, 15);
v_a_5694_ = lean_ctor_get(v_date_4156_, 16);
v_b_5695_ = lean_ctor_get(v_date_4156_, 17);
v_B_5696_ = lean_ctor_get(v_date_4156_, 18);
v_h_5697_ = lean_ctor_get(v_date_4156_, 19);
v_K_5698_ = lean_ctor_get(v_date_4156_, 20);
v_k_5699_ = lean_ctor_get(v_date_4156_, 21);
v_H_5700_ = lean_ctor_get(v_date_4156_, 22);
v_m_5701_ = lean_ctor_get(v_date_4156_, 23);
v_s_5702_ = lean_ctor_get(v_date_4156_, 24);
v_S_5703_ = lean_ctor_get(v_date_4156_, 25);
v_A_5704_ = lean_ctor_get(v_date_4156_, 26);
v_n_5705_ = lean_ctor_get(v_date_4156_, 27);
v_N_5706_ = lean_ctor_get(v_date_4156_, 28);
v_V_5707_ = lean_ctor_get(v_date_4156_, 29);
v_z_5708_ = lean_ctor_get(v_date_4156_, 30);
v_v_5709_ = lean_ctor_get(v_date_4156_, 32);
v_O_5710_ = lean_ctor_get(v_date_4156_, 33);
v_X_5711_ = lean_ctor_get(v_date_4156_, 34);
v_x_5712_ = lean_ctor_get(v_date_4156_, 35);
v_Z_5713_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_5721_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_5721_ == 0)
{
lean_object* v_unused_5722_; 
v_unused_5722_ = lean_ctor_get(v_date_4156_, 31);
lean_dec(v_unused_5722_);
v___x_5715_ = v_date_4156_;
v_isShared_5716_ = v_isSharedCheck_5721_;
goto v_resetjp_5714_;
}
else
{
lean_inc(v_Z_5713_);
lean_inc(v_x_5712_);
lean_inc(v_X_5711_);
lean_inc(v_O_5710_);
lean_inc(v_v_5709_);
lean_inc(v_z_5708_);
lean_inc(v_V_5707_);
lean_inc(v_N_5706_);
lean_inc(v_n_5705_);
lean_inc(v_A_5704_);
lean_inc(v_S_5703_);
lean_inc(v_s_5702_);
lean_inc(v_m_5701_);
lean_inc(v_H_5700_);
lean_inc(v_k_5699_);
lean_inc(v_K_5698_);
lean_inc(v_h_5697_);
lean_inc(v_B_5696_);
lean_inc(v_b_5695_);
lean_inc(v_a_5694_);
lean_inc(v_F_5693_);
lean_inc(v_c_5692_);
lean_inc(v_e_5691_);
lean_inc(v_E_5690_);
lean_inc(v_W_5689_);
lean_inc(v_w_5688_);
lean_inc(v_q_5687_);
lean_inc(v_Q_5686_);
lean_inc(v_d_5685_);
lean_inc(v_L_5684_);
lean_inc(v_M_5683_);
lean_inc(v_D_5682_);
lean_inc(v_Y_5681_);
lean_inc(v_u_5680_);
lean_inc(v_y_5679_);
lean_inc(v_G_5678_);
lean_dec(v_date_4156_);
v___x_5715_ = lean_box(0);
v_isShared_5716_ = v_isSharedCheck_5721_;
goto v_resetjp_5714_;
}
v_resetjp_5714_:
{
lean_object* v___x_5717_; lean_object* v___x_5719_; 
v___x_5717_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5717_, 0, v_data_4158_);
if (v_isShared_5716_ == 0)
{
lean_ctor_set(v___x_5715_, 31, v___x_5717_);
v___x_5719_ = v___x_5715_;
goto v_reusejp_5718_;
}
else
{
lean_object* v_reuseFailAlloc_5720_; 
v_reuseFailAlloc_5720_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_5720_, 0, v_G_5678_);
lean_ctor_set(v_reuseFailAlloc_5720_, 1, v_y_5679_);
lean_ctor_set(v_reuseFailAlloc_5720_, 2, v_u_5680_);
lean_ctor_set(v_reuseFailAlloc_5720_, 3, v_Y_5681_);
lean_ctor_set(v_reuseFailAlloc_5720_, 4, v_D_5682_);
lean_ctor_set(v_reuseFailAlloc_5720_, 5, v_M_5683_);
lean_ctor_set(v_reuseFailAlloc_5720_, 6, v_L_5684_);
lean_ctor_set(v_reuseFailAlloc_5720_, 7, v_d_5685_);
lean_ctor_set(v_reuseFailAlloc_5720_, 8, v_Q_5686_);
lean_ctor_set(v_reuseFailAlloc_5720_, 9, v_q_5687_);
lean_ctor_set(v_reuseFailAlloc_5720_, 10, v_w_5688_);
lean_ctor_set(v_reuseFailAlloc_5720_, 11, v_W_5689_);
lean_ctor_set(v_reuseFailAlloc_5720_, 12, v_E_5690_);
lean_ctor_set(v_reuseFailAlloc_5720_, 13, v_e_5691_);
lean_ctor_set(v_reuseFailAlloc_5720_, 14, v_c_5692_);
lean_ctor_set(v_reuseFailAlloc_5720_, 15, v_F_5693_);
lean_ctor_set(v_reuseFailAlloc_5720_, 16, v_a_5694_);
lean_ctor_set(v_reuseFailAlloc_5720_, 17, v_b_5695_);
lean_ctor_set(v_reuseFailAlloc_5720_, 18, v_B_5696_);
lean_ctor_set(v_reuseFailAlloc_5720_, 19, v_h_5697_);
lean_ctor_set(v_reuseFailAlloc_5720_, 20, v_K_5698_);
lean_ctor_set(v_reuseFailAlloc_5720_, 21, v_k_5699_);
lean_ctor_set(v_reuseFailAlloc_5720_, 22, v_H_5700_);
lean_ctor_set(v_reuseFailAlloc_5720_, 23, v_m_5701_);
lean_ctor_set(v_reuseFailAlloc_5720_, 24, v_s_5702_);
lean_ctor_set(v_reuseFailAlloc_5720_, 25, v_S_5703_);
lean_ctor_set(v_reuseFailAlloc_5720_, 26, v_A_5704_);
lean_ctor_set(v_reuseFailAlloc_5720_, 27, v_n_5705_);
lean_ctor_set(v_reuseFailAlloc_5720_, 28, v_N_5706_);
lean_ctor_set(v_reuseFailAlloc_5720_, 29, v_V_5707_);
lean_ctor_set(v_reuseFailAlloc_5720_, 30, v_z_5708_);
lean_ctor_set(v_reuseFailAlloc_5720_, 31, v___x_5717_);
lean_ctor_set(v_reuseFailAlloc_5720_, 32, v_v_5709_);
lean_ctor_set(v_reuseFailAlloc_5720_, 33, v_O_5710_);
lean_ctor_set(v_reuseFailAlloc_5720_, 34, v_X_5711_);
lean_ctor_set(v_reuseFailAlloc_5720_, 35, v_x_5712_);
lean_ctor_set(v_reuseFailAlloc_5720_, 36, v_Z_5713_);
v___x_5719_ = v_reuseFailAlloc_5720_;
goto v_reusejp_5718_;
}
v_reusejp_5718_:
{
return v___x_5719_;
}
}
}
else
{
lean_object* v_G_5723_; lean_object* v_y_5724_; lean_object* v_u_5725_; lean_object* v_Y_5726_; lean_object* v_D_5727_; lean_object* v_M_5728_; lean_object* v_L_5729_; lean_object* v_d_5730_; lean_object* v_Q_5731_; lean_object* v_q_5732_; lean_object* v_w_5733_; lean_object* v_W_5734_; lean_object* v_E_5735_; lean_object* v_e_5736_; lean_object* v_c_5737_; lean_object* v_F_5738_; lean_object* v_a_5739_; lean_object* v_b_5740_; lean_object* v_B_5741_; lean_object* v_h_5742_; lean_object* v_K_5743_; lean_object* v_k_5744_; lean_object* v_H_5745_; lean_object* v_m_5746_; lean_object* v_s_5747_; lean_object* v_S_5748_; lean_object* v_A_5749_; lean_object* v_n_5750_; lean_object* v_N_5751_; lean_object* v_V_5752_; lean_object* v_zabbrev_5753_; lean_object* v_v_5754_; lean_object* v_O_5755_; lean_object* v_X_5756_; lean_object* v_x_5757_; lean_object* v_Z_5758_; lean_object* v___x_5760_; uint8_t v_isShared_5761_; uint8_t v_isSharedCheck_5766_; 
v_G_5723_ = lean_ctor_get(v_date_4156_, 0);
v_y_5724_ = lean_ctor_get(v_date_4156_, 1);
v_u_5725_ = lean_ctor_get(v_date_4156_, 2);
v_Y_5726_ = lean_ctor_get(v_date_4156_, 3);
v_D_5727_ = lean_ctor_get(v_date_4156_, 4);
v_M_5728_ = lean_ctor_get(v_date_4156_, 5);
v_L_5729_ = lean_ctor_get(v_date_4156_, 6);
v_d_5730_ = lean_ctor_get(v_date_4156_, 7);
v_Q_5731_ = lean_ctor_get(v_date_4156_, 8);
v_q_5732_ = lean_ctor_get(v_date_4156_, 9);
v_w_5733_ = lean_ctor_get(v_date_4156_, 10);
v_W_5734_ = lean_ctor_get(v_date_4156_, 11);
v_E_5735_ = lean_ctor_get(v_date_4156_, 12);
v_e_5736_ = lean_ctor_get(v_date_4156_, 13);
v_c_5737_ = lean_ctor_get(v_date_4156_, 14);
v_F_5738_ = lean_ctor_get(v_date_4156_, 15);
v_a_5739_ = lean_ctor_get(v_date_4156_, 16);
v_b_5740_ = lean_ctor_get(v_date_4156_, 17);
v_B_5741_ = lean_ctor_get(v_date_4156_, 18);
v_h_5742_ = lean_ctor_get(v_date_4156_, 19);
v_K_5743_ = lean_ctor_get(v_date_4156_, 20);
v_k_5744_ = lean_ctor_get(v_date_4156_, 21);
v_H_5745_ = lean_ctor_get(v_date_4156_, 22);
v_m_5746_ = lean_ctor_get(v_date_4156_, 23);
v_s_5747_ = lean_ctor_get(v_date_4156_, 24);
v_S_5748_ = lean_ctor_get(v_date_4156_, 25);
v_A_5749_ = lean_ctor_get(v_date_4156_, 26);
v_n_5750_ = lean_ctor_get(v_date_4156_, 27);
v_N_5751_ = lean_ctor_get(v_date_4156_, 28);
v_V_5752_ = lean_ctor_get(v_date_4156_, 29);
v_zabbrev_5753_ = lean_ctor_get(v_date_4156_, 31);
v_v_5754_ = lean_ctor_get(v_date_4156_, 32);
v_O_5755_ = lean_ctor_get(v_date_4156_, 33);
v_X_5756_ = lean_ctor_get(v_date_4156_, 34);
v_x_5757_ = lean_ctor_get(v_date_4156_, 35);
v_Z_5758_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_5766_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_5766_ == 0)
{
lean_object* v_unused_5767_; 
v_unused_5767_ = lean_ctor_get(v_date_4156_, 30);
lean_dec(v_unused_5767_);
v___x_5760_ = v_date_4156_;
v_isShared_5761_ = v_isSharedCheck_5766_;
goto v_resetjp_5759_;
}
else
{
lean_inc(v_Z_5758_);
lean_inc(v_x_5757_);
lean_inc(v_X_5756_);
lean_inc(v_O_5755_);
lean_inc(v_v_5754_);
lean_inc(v_zabbrev_5753_);
lean_inc(v_V_5752_);
lean_inc(v_N_5751_);
lean_inc(v_n_5750_);
lean_inc(v_A_5749_);
lean_inc(v_S_5748_);
lean_inc(v_s_5747_);
lean_inc(v_m_5746_);
lean_inc(v_H_5745_);
lean_inc(v_k_5744_);
lean_inc(v_K_5743_);
lean_inc(v_h_5742_);
lean_inc(v_B_5741_);
lean_inc(v_b_5740_);
lean_inc(v_a_5739_);
lean_inc(v_F_5738_);
lean_inc(v_c_5737_);
lean_inc(v_e_5736_);
lean_inc(v_E_5735_);
lean_inc(v_W_5734_);
lean_inc(v_w_5733_);
lean_inc(v_q_5732_);
lean_inc(v_Q_5731_);
lean_inc(v_d_5730_);
lean_inc(v_L_5729_);
lean_inc(v_M_5728_);
lean_inc(v_D_5727_);
lean_inc(v_Y_5726_);
lean_inc(v_u_5725_);
lean_inc(v_y_5724_);
lean_inc(v_G_5723_);
lean_dec(v_date_4156_);
v___x_5760_ = lean_box(0);
v_isShared_5761_ = v_isSharedCheck_5766_;
goto v_resetjp_5759_;
}
v_resetjp_5759_:
{
lean_object* v___x_5762_; lean_object* v___x_5764_; 
v___x_5762_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5762_, 0, v_data_4158_);
if (v_isShared_5761_ == 0)
{
lean_ctor_set(v___x_5760_, 30, v___x_5762_);
v___x_5764_ = v___x_5760_;
goto v_reusejp_5763_;
}
else
{
lean_object* v_reuseFailAlloc_5765_; 
v_reuseFailAlloc_5765_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_5765_, 0, v_G_5723_);
lean_ctor_set(v_reuseFailAlloc_5765_, 1, v_y_5724_);
lean_ctor_set(v_reuseFailAlloc_5765_, 2, v_u_5725_);
lean_ctor_set(v_reuseFailAlloc_5765_, 3, v_Y_5726_);
lean_ctor_set(v_reuseFailAlloc_5765_, 4, v_D_5727_);
lean_ctor_set(v_reuseFailAlloc_5765_, 5, v_M_5728_);
lean_ctor_set(v_reuseFailAlloc_5765_, 6, v_L_5729_);
lean_ctor_set(v_reuseFailAlloc_5765_, 7, v_d_5730_);
lean_ctor_set(v_reuseFailAlloc_5765_, 8, v_Q_5731_);
lean_ctor_set(v_reuseFailAlloc_5765_, 9, v_q_5732_);
lean_ctor_set(v_reuseFailAlloc_5765_, 10, v_w_5733_);
lean_ctor_set(v_reuseFailAlloc_5765_, 11, v_W_5734_);
lean_ctor_set(v_reuseFailAlloc_5765_, 12, v_E_5735_);
lean_ctor_set(v_reuseFailAlloc_5765_, 13, v_e_5736_);
lean_ctor_set(v_reuseFailAlloc_5765_, 14, v_c_5737_);
lean_ctor_set(v_reuseFailAlloc_5765_, 15, v_F_5738_);
lean_ctor_set(v_reuseFailAlloc_5765_, 16, v_a_5739_);
lean_ctor_set(v_reuseFailAlloc_5765_, 17, v_b_5740_);
lean_ctor_set(v_reuseFailAlloc_5765_, 18, v_B_5741_);
lean_ctor_set(v_reuseFailAlloc_5765_, 19, v_h_5742_);
lean_ctor_set(v_reuseFailAlloc_5765_, 20, v_K_5743_);
lean_ctor_set(v_reuseFailAlloc_5765_, 21, v_k_5744_);
lean_ctor_set(v_reuseFailAlloc_5765_, 22, v_H_5745_);
lean_ctor_set(v_reuseFailAlloc_5765_, 23, v_m_5746_);
lean_ctor_set(v_reuseFailAlloc_5765_, 24, v_s_5747_);
lean_ctor_set(v_reuseFailAlloc_5765_, 25, v_S_5748_);
lean_ctor_set(v_reuseFailAlloc_5765_, 26, v_A_5749_);
lean_ctor_set(v_reuseFailAlloc_5765_, 27, v_n_5750_);
lean_ctor_set(v_reuseFailAlloc_5765_, 28, v_N_5751_);
lean_ctor_set(v_reuseFailAlloc_5765_, 29, v_V_5752_);
lean_ctor_set(v_reuseFailAlloc_5765_, 30, v___x_5762_);
lean_ctor_set(v_reuseFailAlloc_5765_, 31, v_zabbrev_5753_);
lean_ctor_set(v_reuseFailAlloc_5765_, 32, v_v_5754_);
lean_ctor_set(v_reuseFailAlloc_5765_, 33, v_O_5755_);
lean_ctor_set(v_reuseFailAlloc_5765_, 34, v_X_5756_);
lean_ctor_set(v_reuseFailAlloc_5765_, 35, v_x_5757_);
lean_ctor_set(v_reuseFailAlloc_5765_, 36, v_Z_5758_);
v___x_5764_ = v_reuseFailAlloc_5765_;
goto v_reusejp_5763_;
}
v_reusejp_5763_:
{
return v___x_5764_;
}
}
}
}
case 31:
{
uint8_t v_presentation_5768_; 
v_presentation_5768_ = lean_ctor_get_uint8(v_modifier_4157_, 0);
lean_dec_ref_known(v_modifier_4157_, 0);
if (v_presentation_5768_ == 0)
{
lean_object* v_G_5769_; lean_object* v_y_5770_; lean_object* v_u_5771_; lean_object* v_Y_5772_; lean_object* v_D_5773_; lean_object* v_M_5774_; lean_object* v_L_5775_; lean_object* v_d_5776_; lean_object* v_Q_5777_; lean_object* v_q_5778_; lean_object* v_w_5779_; lean_object* v_W_5780_; lean_object* v_E_5781_; lean_object* v_e_5782_; lean_object* v_c_5783_; lean_object* v_F_5784_; lean_object* v_a_5785_; lean_object* v_b_5786_; lean_object* v_B_5787_; lean_object* v_h_5788_; lean_object* v_K_5789_; lean_object* v_k_5790_; lean_object* v_H_5791_; lean_object* v_m_5792_; lean_object* v_s_5793_; lean_object* v_S_5794_; lean_object* v_A_5795_; lean_object* v_n_5796_; lean_object* v_N_5797_; lean_object* v_V_5798_; lean_object* v_z_5799_; lean_object* v_v_5800_; lean_object* v_O_5801_; lean_object* v_X_5802_; lean_object* v_x_5803_; lean_object* v_Z_5804_; lean_object* v___x_5806_; uint8_t v_isShared_5807_; uint8_t v_isSharedCheck_5812_; 
v_G_5769_ = lean_ctor_get(v_date_4156_, 0);
v_y_5770_ = lean_ctor_get(v_date_4156_, 1);
v_u_5771_ = lean_ctor_get(v_date_4156_, 2);
v_Y_5772_ = lean_ctor_get(v_date_4156_, 3);
v_D_5773_ = lean_ctor_get(v_date_4156_, 4);
v_M_5774_ = lean_ctor_get(v_date_4156_, 5);
v_L_5775_ = lean_ctor_get(v_date_4156_, 6);
v_d_5776_ = lean_ctor_get(v_date_4156_, 7);
v_Q_5777_ = lean_ctor_get(v_date_4156_, 8);
v_q_5778_ = lean_ctor_get(v_date_4156_, 9);
v_w_5779_ = lean_ctor_get(v_date_4156_, 10);
v_W_5780_ = lean_ctor_get(v_date_4156_, 11);
v_E_5781_ = lean_ctor_get(v_date_4156_, 12);
v_e_5782_ = lean_ctor_get(v_date_4156_, 13);
v_c_5783_ = lean_ctor_get(v_date_4156_, 14);
v_F_5784_ = lean_ctor_get(v_date_4156_, 15);
v_a_5785_ = lean_ctor_get(v_date_4156_, 16);
v_b_5786_ = lean_ctor_get(v_date_4156_, 17);
v_B_5787_ = lean_ctor_get(v_date_4156_, 18);
v_h_5788_ = lean_ctor_get(v_date_4156_, 19);
v_K_5789_ = lean_ctor_get(v_date_4156_, 20);
v_k_5790_ = lean_ctor_get(v_date_4156_, 21);
v_H_5791_ = lean_ctor_get(v_date_4156_, 22);
v_m_5792_ = lean_ctor_get(v_date_4156_, 23);
v_s_5793_ = lean_ctor_get(v_date_4156_, 24);
v_S_5794_ = lean_ctor_get(v_date_4156_, 25);
v_A_5795_ = lean_ctor_get(v_date_4156_, 26);
v_n_5796_ = lean_ctor_get(v_date_4156_, 27);
v_N_5797_ = lean_ctor_get(v_date_4156_, 28);
v_V_5798_ = lean_ctor_get(v_date_4156_, 29);
v_z_5799_ = lean_ctor_get(v_date_4156_, 30);
v_v_5800_ = lean_ctor_get(v_date_4156_, 32);
v_O_5801_ = lean_ctor_get(v_date_4156_, 33);
v_X_5802_ = lean_ctor_get(v_date_4156_, 34);
v_x_5803_ = lean_ctor_get(v_date_4156_, 35);
v_Z_5804_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_5812_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_5812_ == 0)
{
lean_object* v_unused_5813_; 
v_unused_5813_ = lean_ctor_get(v_date_4156_, 31);
lean_dec(v_unused_5813_);
v___x_5806_ = v_date_4156_;
v_isShared_5807_ = v_isSharedCheck_5812_;
goto v_resetjp_5805_;
}
else
{
lean_inc(v_Z_5804_);
lean_inc(v_x_5803_);
lean_inc(v_X_5802_);
lean_inc(v_O_5801_);
lean_inc(v_v_5800_);
lean_inc(v_z_5799_);
lean_inc(v_V_5798_);
lean_inc(v_N_5797_);
lean_inc(v_n_5796_);
lean_inc(v_A_5795_);
lean_inc(v_S_5794_);
lean_inc(v_s_5793_);
lean_inc(v_m_5792_);
lean_inc(v_H_5791_);
lean_inc(v_k_5790_);
lean_inc(v_K_5789_);
lean_inc(v_h_5788_);
lean_inc(v_B_5787_);
lean_inc(v_b_5786_);
lean_inc(v_a_5785_);
lean_inc(v_F_5784_);
lean_inc(v_c_5783_);
lean_inc(v_e_5782_);
lean_inc(v_E_5781_);
lean_inc(v_W_5780_);
lean_inc(v_w_5779_);
lean_inc(v_q_5778_);
lean_inc(v_Q_5777_);
lean_inc(v_d_5776_);
lean_inc(v_L_5775_);
lean_inc(v_M_5774_);
lean_inc(v_D_5773_);
lean_inc(v_Y_5772_);
lean_inc(v_u_5771_);
lean_inc(v_y_5770_);
lean_inc(v_G_5769_);
lean_dec(v_date_4156_);
v___x_5806_ = lean_box(0);
v_isShared_5807_ = v_isSharedCheck_5812_;
goto v_resetjp_5805_;
}
v_resetjp_5805_:
{
lean_object* v___x_5808_; lean_object* v___x_5810_; 
v___x_5808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5808_, 0, v_data_4158_);
if (v_isShared_5807_ == 0)
{
lean_ctor_set(v___x_5806_, 31, v___x_5808_);
v___x_5810_ = v___x_5806_;
goto v_reusejp_5809_;
}
else
{
lean_object* v_reuseFailAlloc_5811_; 
v_reuseFailAlloc_5811_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_5811_, 0, v_G_5769_);
lean_ctor_set(v_reuseFailAlloc_5811_, 1, v_y_5770_);
lean_ctor_set(v_reuseFailAlloc_5811_, 2, v_u_5771_);
lean_ctor_set(v_reuseFailAlloc_5811_, 3, v_Y_5772_);
lean_ctor_set(v_reuseFailAlloc_5811_, 4, v_D_5773_);
lean_ctor_set(v_reuseFailAlloc_5811_, 5, v_M_5774_);
lean_ctor_set(v_reuseFailAlloc_5811_, 6, v_L_5775_);
lean_ctor_set(v_reuseFailAlloc_5811_, 7, v_d_5776_);
lean_ctor_set(v_reuseFailAlloc_5811_, 8, v_Q_5777_);
lean_ctor_set(v_reuseFailAlloc_5811_, 9, v_q_5778_);
lean_ctor_set(v_reuseFailAlloc_5811_, 10, v_w_5779_);
lean_ctor_set(v_reuseFailAlloc_5811_, 11, v_W_5780_);
lean_ctor_set(v_reuseFailAlloc_5811_, 12, v_E_5781_);
lean_ctor_set(v_reuseFailAlloc_5811_, 13, v_e_5782_);
lean_ctor_set(v_reuseFailAlloc_5811_, 14, v_c_5783_);
lean_ctor_set(v_reuseFailAlloc_5811_, 15, v_F_5784_);
lean_ctor_set(v_reuseFailAlloc_5811_, 16, v_a_5785_);
lean_ctor_set(v_reuseFailAlloc_5811_, 17, v_b_5786_);
lean_ctor_set(v_reuseFailAlloc_5811_, 18, v_B_5787_);
lean_ctor_set(v_reuseFailAlloc_5811_, 19, v_h_5788_);
lean_ctor_set(v_reuseFailAlloc_5811_, 20, v_K_5789_);
lean_ctor_set(v_reuseFailAlloc_5811_, 21, v_k_5790_);
lean_ctor_set(v_reuseFailAlloc_5811_, 22, v_H_5791_);
lean_ctor_set(v_reuseFailAlloc_5811_, 23, v_m_5792_);
lean_ctor_set(v_reuseFailAlloc_5811_, 24, v_s_5793_);
lean_ctor_set(v_reuseFailAlloc_5811_, 25, v_S_5794_);
lean_ctor_set(v_reuseFailAlloc_5811_, 26, v_A_5795_);
lean_ctor_set(v_reuseFailAlloc_5811_, 27, v_n_5796_);
lean_ctor_set(v_reuseFailAlloc_5811_, 28, v_N_5797_);
lean_ctor_set(v_reuseFailAlloc_5811_, 29, v_V_5798_);
lean_ctor_set(v_reuseFailAlloc_5811_, 30, v_z_5799_);
lean_ctor_set(v_reuseFailAlloc_5811_, 31, v___x_5808_);
lean_ctor_set(v_reuseFailAlloc_5811_, 32, v_v_5800_);
lean_ctor_set(v_reuseFailAlloc_5811_, 33, v_O_5801_);
lean_ctor_set(v_reuseFailAlloc_5811_, 34, v_X_5802_);
lean_ctor_set(v_reuseFailAlloc_5811_, 35, v_x_5803_);
lean_ctor_set(v_reuseFailAlloc_5811_, 36, v_Z_5804_);
v___x_5810_ = v_reuseFailAlloc_5811_;
goto v_reusejp_5809_;
}
v_reusejp_5809_:
{
return v___x_5810_;
}
}
}
else
{
lean_object* v_G_5814_; lean_object* v_y_5815_; lean_object* v_u_5816_; lean_object* v_Y_5817_; lean_object* v_D_5818_; lean_object* v_M_5819_; lean_object* v_L_5820_; lean_object* v_d_5821_; lean_object* v_Q_5822_; lean_object* v_q_5823_; lean_object* v_w_5824_; lean_object* v_W_5825_; lean_object* v_E_5826_; lean_object* v_e_5827_; lean_object* v_c_5828_; lean_object* v_F_5829_; lean_object* v_a_5830_; lean_object* v_b_5831_; lean_object* v_B_5832_; lean_object* v_h_5833_; lean_object* v_K_5834_; lean_object* v_k_5835_; lean_object* v_H_5836_; lean_object* v_m_5837_; lean_object* v_s_5838_; lean_object* v_S_5839_; lean_object* v_A_5840_; lean_object* v_n_5841_; lean_object* v_N_5842_; lean_object* v_V_5843_; lean_object* v_z_5844_; lean_object* v_zabbrev_5845_; lean_object* v_O_5846_; lean_object* v_X_5847_; lean_object* v_x_5848_; lean_object* v_Z_5849_; lean_object* v___x_5851_; uint8_t v_isShared_5852_; uint8_t v_isSharedCheck_5857_; 
v_G_5814_ = lean_ctor_get(v_date_4156_, 0);
v_y_5815_ = lean_ctor_get(v_date_4156_, 1);
v_u_5816_ = lean_ctor_get(v_date_4156_, 2);
v_Y_5817_ = lean_ctor_get(v_date_4156_, 3);
v_D_5818_ = lean_ctor_get(v_date_4156_, 4);
v_M_5819_ = lean_ctor_get(v_date_4156_, 5);
v_L_5820_ = lean_ctor_get(v_date_4156_, 6);
v_d_5821_ = lean_ctor_get(v_date_4156_, 7);
v_Q_5822_ = lean_ctor_get(v_date_4156_, 8);
v_q_5823_ = lean_ctor_get(v_date_4156_, 9);
v_w_5824_ = lean_ctor_get(v_date_4156_, 10);
v_W_5825_ = lean_ctor_get(v_date_4156_, 11);
v_E_5826_ = lean_ctor_get(v_date_4156_, 12);
v_e_5827_ = lean_ctor_get(v_date_4156_, 13);
v_c_5828_ = lean_ctor_get(v_date_4156_, 14);
v_F_5829_ = lean_ctor_get(v_date_4156_, 15);
v_a_5830_ = lean_ctor_get(v_date_4156_, 16);
v_b_5831_ = lean_ctor_get(v_date_4156_, 17);
v_B_5832_ = lean_ctor_get(v_date_4156_, 18);
v_h_5833_ = lean_ctor_get(v_date_4156_, 19);
v_K_5834_ = lean_ctor_get(v_date_4156_, 20);
v_k_5835_ = lean_ctor_get(v_date_4156_, 21);
v_H_5836_ = lean_ctor_get(v_date_4156_, 22);
v_m_5837_ = lean_ctor_get(v_date_4156_, 23);
v_s_5838_ = lean_ctor_get(v_date_4156_, 24);
v_S_5839_ = lean_ctor_get(v_date_4156_, 25);
v_A_5840_ = lean_ctor_get(v_date_4156_, 26);
v_n_5841_ = lean_ctor_get(v_date_4156_, 27);
v_N_5842_ = lean_ctor_get(v_date_4156_, 28);
v_V_5843_ = lean_ctor_get(v_date_4156_, 29);
v_z_5844_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_5845_ = lean_ctor_get(v_date_4156_, 31);
v_O_5846_ = lean_ctor_get(v_date_4156_, 33);
v_X_5847_ = lean_ctor_get(v_date_4156_, 34);
v_x_5848_ = lean_ctor_get(v_date_4156_, 35);
v_Z_5849_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_5857_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_5857_ == 0)
{
lean_object* v_unused_5858_; 
v_unused_5858_ = lean_ctor_get(v_date_4156_, 32);
lean_dec(v_unused_5858_);
v___x_5851_ = v_date_4156_;
v_isShared_5852_ = v_isSharedCheck_5857_;
goto v_resetjp_5850_;
}
else
{
lean_inc(v_Z_5849_);
lean_inc(v_x_5848_);
lean_inc(v_X_5847_);
lean_inc(v_O_5846_);
lean_inc(v_zabbrev_5845_);
lean_inc(v_z_5844_);
lean_inc(v_V_5843_);
lean_inc(v_N_5842_);
lean_inc(v_n_5841_);
lean_inc(v_A_5840_);
lean_inc(v_S_5839_);
lean_inc(v_s_5838_);
lean_inc(v_m_5837_);
lean_inc(v_H_5836_);
lean_inc(v_k_5835_);
lean_inc(v_K_5834_);
lean_inc(v_h_5833_);
lean_inc(v_B_5832_);
lean_inc(v_b_5831_);
lean_inc(v_a_5830_);
lean_inc(v_F_5829_);
lean_inc(v_c_5828_);
lean_inc(v_e_5827_);
lean_inc(v_E_5826_);
lean_inc(v_W_5825_);
lean_inc(v_w_5824_);
lean_inc(v_q_5823_);
lean_inc(v_Q_5822_);
lean_inc(v_d_5821_);
lean_inc(v_L_5820_);
lean_inc(v_M_5819_);
lean_inc(v_D_5818_);
lean_inc(v_Y_5817_);
lean_inc(v_u_5816_);
lean_inc(v_y_5815_);
lean_inc(v_G_5814_);
lean_dec(v_date_4156_);
v___x_5851_ = lean_box(0);
v_isShared_5852_ = v_isSharedCheck_5857_;
goto v_resetjp_5850_;
}
v_resetjp_5850_:
{
lean_object* v___x_5853_; lean_object* v___x_5855_; 
v___x_5853_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5853_, 0, v_data_4158_);
if (v_isShared_5852_ == 0)
{
lean_ctor_set(v___x_5851_, 32, v___x_5853_);
v___x_5855_ = v___x_5851_;
goto v_reusejp_5854_;
}
else
{
lean_object* v_reuseFailAlloc_5856_; 
v_reuseFailAlloc_5856_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_5856_, 0, v_G_5814_);
lean_ctor_set(v_reuseFailAlloc_5856_, 1, v_y_5815_);
lean_ctor_set(v_reuseFailAlloc_5856_, 2, v_u_5816_);
lean_ctor_set(v_reuseFailAlloc_5856_, 3, v_Y_5817_);
lean_ctor_set(v_reuseFailAlloc_5856_, 4, v_D_5818_);
lean_ctor_set(v_reuseFailAlloc_5856_, 5, v_M_5819_);
lean_ctor_set(v_reuseFailAlloc_5856_, 6, v_L_5820_);
lean_ctor_set(v_reuseFailAlloc_5856_, 7, v_d_5821_);
lean_ctor_set(v_reuseFailAlloc_5856_, 8, v_Q_5822_);
lean_ctor_set(v_reuseFailAlloc_5856_, 9, v_q_5823_);
lean_ctor_set(v_reuseFailAlloc_5856_, 10, v_w_5824_);
lean_ctor_set(v_reuseFailAlloc_5856_, 11, v_W_5825_);
lean_ctor_set(v_reuseFailAlloc_5856_, 12, v_E_5826_);
lean_ctor_set(v_reuseFailAlloc_5856_, 13, v_e_5827_);
lean_ctor_set(v_reuseFailAlloc_5856_, 14, v_c_5828_);
lean_ctor_set(v_reuseFailAlloc_5856_, 15, v_F_5829_);
lean_ctor_set(v_reuseFailAlloc_5856_, 16, v_a_5830_);
lean_ctor_set(v_reuseFailAlloc_5856_, 17, v_b_5831_);
lean_ctor_set(v_reuseFailAlloc_5856_, 18, v_B_5832_);
lean_ctor_set(v_reuseFailAlloc_5856_, 19, v_h_5833_);
lean_ctor_set(v_reuseFailAlloc_5856_, 20, v_K_5834_);
lean_ctor_set(v_reuseFailAlloc_5856_, 21, v_k_5835_);
lean_ctor_set(v_reuseFailAlloc_5856_, 22, v_H_5836_);
lean_ctor_set(v_reuseFailAlloc_5856_, 23, v_m_5837_);
lean_ctor_set(v_reuseFailAlloc_5856_, 24, v_s_5838_);
lean_ctor_set(v_reuseFailAlloc_5856_, 25, v_S_5839_);
lean_ctor_set(v_reuseFailAlloc_5856_, 26, v_A_5840_);
lean_ctor_set(v_reuseFailAlloc_5856_, 27, v_n_5841_);
lean_ctor_set(v_reuseFailAlloc_5856_, 28, v_N_5842_);
lean_ctor_set(v_reuseFailAlloc_5856_, 29, v_V_5843_);
lean_ctor_set(v_reuseFailAlloc_5856_, 30, v_z_5844_);
lean_ctor_set(v_reuseFailAlloc_5856_, 31, v_zabbrev_5845_);
lean_ctor_set(v_reuseFailAlloc_5856_, 32, v___x_5853_);
lean_ctor_set(v_reuseFailAlloc_5856_, 33, v_O_5846_);
lean_ctor_set(v_reuseFailAlloc_5856_, 34, v_X_5847_);
lean_ctor_set(v_reuseFailAlloc_5856_, 35, v_x_5848_);
lean_ctor_set(v_reuseFailAlloc_5856_, 36, v_Z_5849_);
v___x_5855_ = v_reuseFailAlloc_5856_;
goto v_reusejp_5854_;
}
v_reusejp_5854_:
{
return v___x_5855_;
}
}
}
}
case 32:
{
lean_object* v_G_5859_; lean_object* v_y_5860_; lean_object* v_u_5861_; lean_object* v_Y_5862_; lean_object* v_D_5863_; lean_object* v_M_5864_; lean_object* v_L_5865_; lean_object* v_d_5866_; lean_object* v_Q_5867_; lean_object* v_q_5868_; lean_object* v_w_5869_; lean_object* v_W_5870_; lean_object* v_E_5871_; lean_object* v_e_5872_; lean_object* v_c_5873_; lean_object* v_F_5874_; lean_object* v_a_5875_; lean_object* v_b_5876_; lean_object* v_B_5877_; lean_object* v_h_5878_; lean_object* v_K_5879_; lean_object* v_k_5880_; lean_object* v_H_5881_; lean_object* v_m_5882_; lean_object* v_s_5883_; lean_object* v_S_5884_; lean_object* v_A_5885_; lean_object* v_n_5886_; lean_object* v_N_5887_; lean_object* v_V_5888_; lean_object* v_z_5889_; lean_object* v_zabbrev_5890_; lean_object* v_v_5891_; lean_object* v_X_5892_; lean_object* v_x_5893_; lean_object* v_Z_5894_; lean_object* v___x_5896_; uint8_t v_isShared_5897_; uint8_t v_isSharedCheck_5902_; 
lean_dec_ref_known(v_modifier_4157_, 0);
v_G_5859_ = lean_ctor_get(v_date_4156_, 0);
v_y_5860_ = lean_ctor_get(v_date_4156_, 1);
v_u_5861_ = lean_ctor_get(v_date_4156_, 2);
v_Y_5862_ = lean_ctor_get(v_date_4156_, 3);
v_D_5863_ = lean_ctor_get(v_date_4156_, 4);
v_M_5864_ = lean_ctor_get(v_date_4156_, 5);
v_L_5865_ = lean_ctor_get(v_date_4156_, 6);
v_d_5866_ = lean_ctor_get(v_date_4156_, 7);
v_Q_5867_ = lean_ctor_get(v_date_4156_, 8);
v_q_5868_ = lean_ctor_get(v_date_4156_, 9);
v_w_5869_ = lean_ctor_get(v_date_4156_, 10);
v_W_5870_ = lean_ctor_get(v_date_4156_, 11);
v_E_5871_ = lean_ctor_get(v_date_4156_, 12);
v_e_5872_ = lean_ctor_get(v_date_4156_, 13);
v_c_5873_ = lean_ctor_get(v_date_4156_, 14);
v_F_5874_ = lean_ctor_get(v_date_4156_, 15);
v_a_5875_ = lean_ctor_get(v_date_4156_, 16);
v_b_5876_ = lean_ctor_get(v_date_4156_, 17);
v_B_5877_ = lean_ctor_get(v_date_4156_, 18);
v_h_5878_ = lean_ctor_get(v_date_4156_, 19);
v_K_5879_ = lean_ctor_get(v_date_4156_, 20);
v_k_5880_ = lean_ctor_get(v_date_4156_, 21);
v_H_5881_ = lean_ctor_get(v_date_4156_, 22);
v_m_5882_ = lean_ctor_get(v_date_4156_, 23);
v_s_5883_ = lean_ctor_get(v_date_4156_, 24);
v_S_5884_ = lean_ctor_get(v_date_4156_, 25);
v_A_5885_ = lean_ctor_get(v_date_4156_, 26);
v_n_5886_ = lean_ctor_get(v_date_4156_, 27);
v_N_5887_ = lean_ctor_get(v_date_4156_, 28);
v_V_5888_ = lean_ctor_get(v_date_4156_, 29);
v_z_5889_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_5890_ = lean_ctor_get(v_date_4156_, 31);
v_v_5891_ = lean_ctor_get(v_date_4156_, 32);
v_X_5892_ = lean_ctor_get(v_date_4156_, 34);
v_x_5893_ = lean_ctor_get(v_date_4156_, 35);
v_Z_5894_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_5902_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_5902_ == 0)
{
lean_object* v_unused_5903_; 
v_unused_5903_ = lean_ctor_get(v_date_4156_, 33);
lean_dec(v_unused_5903_);
v___x_5896_ = v_date_4156_;
v_isShared_5897_ = v_isSharedCheck_5902_;
goto v_resetjp_5895_;
}
else
{
lean_inc(v_Z_5894_);
lean_inc(v_x_5893_);
lean_inc(v_X_5892_);
lean_inc(v_v_5891_);
lean_inc(v_zabbrev_5890_);
lean_inc(v_z_5889_);
lean_inc(v_V_5888_);
lean_inc(v_N_5887_);
lean_inc(v_n_5886_);
lean_inc(v_A_5885_);
lean_inc(v_S_5884_);
lean_inc(v_s_5883_);
lean_inc(v_m_5882_);
lean_inc(v_H_5881_);
lean_inc(v_k_5880_);
lean_inc(v_K_5879_);
lean_inc(v_h_5878_);
lean_inc(v_B_5877_);
lean_inc(v_b_5876_);
lean_inc(v_a_5875_);
lean_inc(v_F_5874_);
lean_inc(v_c_5873_);
lean_inc(v_e_5872_);
lean_inc(v_E_5871_);
lean_inc(v_W_5870_);
lean_inc(v_w_5869_);
lean_inc(v_q_5868_);
lean_inc(v_Q_5867_);
lean_inc(v_d_5866_);
lean_inc(v_L_5865_);
lean_inc(v_M_5864_);
lean_inc(v_D_5863_);
lean_inc(v_Y_5862_);
lean_inc(v_u_5861_);
lean_inc(v_y_5860_);
lean_inc(v_G_5859_);
lean_dec(v_date_4156_);
v___x_5896_ = lean_box(0);
v_isShared_5897_ = v_isSharedCheck_5902_;
goto v_resetjp_5895_;
}
v_resetjp_5895_:
{
lean_object* v___x_5898_; lean_object* v___x_5900_; 
v___x_5898_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5898_, 0, v_data_4158_);
if (v_isShared_5897_ == 0)
{
lean_ctor_set(v___x_5896_, 33, v___x_5898_);
v___x_5900_ = v___x_5896_;
goto v_reusejp_5899_;
}
else
{
lean_object* v_reuseFailAlloc_5901_; 
v_reuseFailAlloc_5901_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_5901_, 0, v_G_5859_);
lean_ctor_set(v_reuseFailAlloc_5901_, 1, v_y_5860_);
lean_ctor_set(v_reuseFailAlloc_5901_, 2, v_u_5861_);
lean_ctor_set(v_reuseFailAlloc_5901_, 3, v_Y_5862_);
lean_ctor_set(v_reuseFailAlloc_5901_, 4, v_D_5863_);
lean_ctor_set(v_reuseFailAlloc_5901_, 5, v_M_5864_);
lean_ctor_set(v_reuseFailAlloc_5901_, 6, v_L_5865_);
lean_ctor_set(v_reuseFailAlloc_5901_, 7, v_d_5866_);
lean_ctor_set(v_reuseFailAlloc_5901_, 8, v_Q_5867_);
lean_ctor_set(v_reuseFailAlloc_5901_, 9, v_q_5868_);
lean_ctor_set(v_reuseFailAlloc_5901_, 10, v_w_5869_);
lean_ctor_set(v_reuseFailAlloc_5901_, 11, v_W_5870_);
lean_ctor_set(v_reuseFailAlloc_5901_, 12, v_E_5871_);
lean_ctor_set(v_reuseFailAlloc_5901_, 13, v_e_5872_);
lean_ctor_set(v_reuseFailAlloc_5901_, 14, v_c_5873_);
lean_ctor_set(v_reuseFailAlloc_5901_, 15, v_F_5874_);
lean_ctor_set(v_reuseFailAlloc_5901_, 16, v_a_5875_);
lean_ctor_set(v_reuseFailAlloc_5901_, 17, v_b_5876_);
lean_ctor_set(v_reuseFailAlloc_5901_, 18, v_B_5877_);
lean_ctor_set(v_reuseFailAlloc_5901_, 19, v_h_5878_);
lean_ctor_set(v_reuseFailAlloc_5901_, 20, v_K_5879_);
lean_ctor_set(v_reuseFailAlloc_5901_, 21, v_k_5880_);
lean_ctor_set(v_reuseFailAlloc_5901_, 22, v_H_5881_);
lean_ctor_set(v_reuseFailAlloc_5901_, 23, v_m_5882_);
lean_ctor_set(v_reuseFailAlloc_5901_, 24, v_s_5883_);
lean_ctor_set(v_reuseFailAlloc_5901_, 25, v_S_5884_);
lean_ctor_set(v_reuseFailAlloc_5901_, 26, v_A_5885_);
lean_ctor_set(v_reuseFailAlloc_5901_, 27, v_n_5886_);
lean_ctor_set(v_reuseFailAlloc_5901_, 28, v_N_5887_);
lean_ctor_set(v_reuseFailAlloc_5901_, 29, v_V_5888_);
lean_ctor_set(v_reuseFailAlloc_5901_, 30, v_z_5889_);
lean_ctor_set(v_reuseFailAlloc_5901_, 31, v_zabbrev_5890_);
lean_ctor_set(v_reuseFailAlloc_5901_, 32, v_v_5891_);
lean_ctor_set(v_reuseFailAlloc_5901_, 33, v___x_5898_);
lean_ctor_set(v_reuseFailAlloc_5901_, 34, v_X_5892_);
lean_ctor_set(v_reuseFailAlloc_5901_, 35, v_x_5893_);
lean_ctor_set(v_reuseFailAlloc_5901_, 36, v_Z_5894_);
v___x_5900_ = v_reuseFailAlloc_5901_;
goto v_reusejp_5899_;
}
v_reusejp_5899_:
{
return v___x_5900_;
}
}
}
case 33:
{
lean_object* v_G_5904_; lean_object* v_y_5905_; lean_object* v_u_5906_; lean_object* v_Y_5907_; lean_object* v_D_5908_; lean_object* v_M_5909_; lean_object* v_L_5910_; lean_object* v_d_5911_; lean_object* v_Q_5912_; lean_object* v_q_5913_; lean_object* v_w_5914_; lean_object* v_W_5915_; lean_object* v_E_5916_; lean_object* v_e_5917_; lean_object* v_c_5918_; lean_object* v_F_5919_; lean_object* v_a_5920_; lean_object* v_b_5921_; lean_object* v_B_5922_; lean_object* v_h_5923_; lean_object* v_K_5924_; lean_object* v_k_5925_; lean_object* v_H_5926_; lean_object* v_m_5927_; lean_object* v_s_5928_; lean_object* v_S_5929_; lean_object* v_A_5930_; lean_object* v_n_5931_; lean_object* v_N_5932_; lean_object* v_V_5933_; lean_object* v_z_5934_; lean_object* v_zabbrev_5935_; lean_object* v_v_5936_; lean_object* v_O_5937_; lean_object* v_x_5938_; lean_object* v_Z_5939_; lean_object* v___x_5941_; uint8_t v_isShared_5942_; uint8_t v_isSharedCheck_5947_; 
lean_dec_ref_known(v_modifier_4157_, 0);
v_G_5904_ = lean_ctor_get(v_date_4156_, 0);
v_y_5905_ = lean_ctor_get(v_date_4156_, 1);
v_u_5906_ = lean_ctor_get(v_date_4156_, 2);
v_Y_5907_ = lean_ctor_get(v_date_4156_, 3);
v_D_5908_ = lean_ctor_get(v_date_4156_, 4);
v_M_5909_ = lean_ctor_get(v_date_4156_, 5);
v_L_5910_ = lean_ctor_get(v_date_4156_, 6);
v_d_5911_ = lean_ctor_get(v_date_4156_, 7);
v_Q_5912_ = lean_ctor_get(v_date_4156_, 8);
v_q_5913_ = lean_ctor_get(v_date_4156_, 9);
v_w_5914_ = lean_ctor_get(v_date_4156_, 10);
v_W_5915_ = lean_ctor_get(v_date_4156_, 11);
v_E_5916_ = lean_ctor_get(v_date_4156_, 12);
v_e_5917_ = lean_ctor_get(v_date_4156_, 13);
v_c_5918_ = lean_ctor_get(v_date_4156_, 14);
v_F_5919_ = lean_ctor_get(v_date_4156_, 15);
v_a_5920_ = lean_ctor_get(v_date_4156_, 16);
v_b_5921_ = lean_ctor_get(v_date_4156_, 17);
v_B_5922_ = lean_ctor_get(v_date_4156_, 18);
v_h_5923_ = lean_ctor_get(v_date_4156_, 19);
v_K_5924_ = lean_ctor_get(v_date_4156_, 20);
v_k_5925_ = lean_ctor_get(v_date_4156_, 21);
v_H_5926_ = lean_ctor_get(v_date_4156_, 22);
v_m_5927_ = lean_ctor_get(v_date_4156_, 23);
v_s_5928_ = lean_ctor_get(v_date_4156_, 24);
v_S_5929_ = lean_ctor_get(v_date_4156_, 25);
v_A_5930_ = lean_ctor_get(v_date_4156_, 26);
v_n_5931_ = lean_ctor_get(v_date_4156_, 27);
v_N_5932_ = lean_ctor_get(v_date_4156_, 28);
v_V_5933_ = lean_ctor_get(v_date_4156_, 29);
v_z_5934_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_5935_ = lean_ctor_get(v_date_4156_, 31);
v_v_5936_ = lean_ctor_get(v_date_4156_, 32);
v_O_5937_ = lean_ctor_get(v_date_4156_, 33);
v_x_5938_ = lean_ctor_get(v_date_4156_, 35);
v_Z_5939_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_5947_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_5947_ == 0)
{
lean_object* v_unused_5948_; 
v_unused_5948_ = lean_ctor_get(v_date_4156_, 34);
lean_dec(v_unused_5948_);
v___x_5941_ = v_date_4156_;
v_isShared_5942_ = v_isSharedCheck_5947_;
goto v_resetjp_5940_;
}
else
{
lean_inc(v_Z_5939_);
lean_inc(v_x_5938_);
lean_inc(v_O_5937_);
lean_inc(v_v_5936_);
lean_inc(v_zabbrev_5935_);
lean_inc(v_z_5934_);
lean_inc(v_V_5933_);
lean_inc(v_N_5932_);
lean_inc(v_n_5931_);
lean_inc(v_A_5930_);
lean_inc(v_S_5929_);
lean_inc(v_s_5928_);
lean_inc(v_m_5927_);
lean_inc(v_H_5926_);
lean_inc(v_k_5925_);
lean_inc(v_K_5924_);
lean_inc(v_h_5923_);
lean_inc(v_B_5922_);
lean_inc(v_b_5921_);
lean_inc(v_a_5920_);
lean_inc(v_F_5919_);
lean_inc(v_c_5918_);
lean_inc(v_e_5917_);
lean_inc(v_E_5916_);
lean_inc(v_W_5915_);
lean_inc(v_w_5914_);
lean_inc(v_q_5913_);
lean_inc(v_Q_5912_);
lean_inc(v_d_5911_);
lean_inc(v_L_5910_);
lean_inc(v_M_5909_);
lean_inc(v_D_5908_);
lean_inc(v_Y_5907_);
lean_inc(v_u_5906_);
lean_inc(v_y_5905_);
lean_inc(v_G_5904_);
lean_dec(v_date_4156_);
v___x_5941_ = lean_box(0);
v_isShared_5942_ = v_isSharedCheck_5947_;
goto v_resetjp_5940_;
}
v_resetjp_5940_:
{
lean_object* v___x_5943_; lean_object* v___x_5945_; 
v___x_5943_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5943_, 0, v_data_4158_);
if (v_isShared_5942_ == 0)
{
lean_ctor_set(v___x_5941_, 34, v___x_5943_);
v___x_5945_ = v___x_5941_;
goto v_reusejp_5944_;
}
else
{
lean_object* v_reuseFailAlloc_5946_; 
v_reuseFailAlloc_5946_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_5946_, 0, v_G_5904_);
lean_ctor_set(v_reuseFailAlloc_5946_, 1, v_y_5905_);
lean_ctor_set(v_reuseFailAlloc_5946_, 2, v_u_5906_);
lean_ctor_set(v_reuseFailAlloc_5946_, 3, v_Y_5907_);
lean_ctor_set(v_reuseFailAlloc_5946_, 4, v_D_5908_);
lean_ctor_set(v_reuseFailAlloc_5946_, 5, v_M_5909_);
lean_ctor_set(v_reuseFailAlloc_5946_, 6, v_L_5910_);
lean_ctor_set(v_reuseFailAlloc_5946_, 7, v_d_5911_);
lean_ctor_set(v_reuseFailAlloc_5946_, 8, v_Q_5912_);
lean_ctor_set(v_reuseFailAlloc_5946_, 9, v_q_5913_);
lean_ctor_set(v_reuseFailAlloc_5946_, 10, v_w_5914_);
lean_ctor_set(v_reuseFailAlloc_5946_, 11, v_W_5915_);
lean_ctor_set(v_reuseFailAlloc_5946_, 12, v_E_5916_);
lean_ctor_set(v_reuseFailAlloc_5946_, 13, v_e_5917_);
lean_ctor_set(v_reuseFailAlloc_5946_, 14, v_c_5918_);
lean_ctor_set(v_reuseFailAlloc_5946_, 15, v_F_5919_);
lean_ctor_set(v_reuseFailAlloc_5946_, 16, v_a_5920_);
lean_ctor_set(v_reuseFailAlloc_5946_, 17, v_b_5921_);
lean_ctor_set(v_reuseFailAlloc_5946_, 18, v_B_5922_);
lean_ctor_set(v_reuseFailAlloc_5946_, 19, v_h_5923_);
lean_ctor_set(v_reuseFailAlloc_5946_, 20, v_K_5924_);
lean_ctor_set(v_reuseFailAlloc_5946_, 21, v_k_5925_);
lean_ctor_set(v_reuseFailAlloc_5946_, 22, v_H_5926_);
lean_ctor_set(v_reuseFailAlloc_5946_, 23, v_m_5927_);
lean_ctor_set(v_reuseFailAlloc_5946_, 24, v_s_5928_);
lean_ctor_set(v_reuseFailAlloc_5946_, 25, v_S_5929_);
lean_ctor_set(v_reuseFailAlloc_5946_, 26, v_A_5930_);
lean_ctor_set(v_reuseFailAlloc_5946_, 27, v_n_5931_);
lean_ctor_set(v_reuseFailAlloc_5946_, 28, v_N_5932_);
lean_ctor_set(v_reuseFailAlloc_5946_, 29, v_V_5933_);
lean_ctor_set(v_reuseFailAlloc_5946_, 30, v_z_5934_);
lean_ctor_set(v_reuseFailAlloc_5946_, 31, v_zabbrev_5935_);
lean_ctor_set(v_reuseFailAlloc_5946_, 32, v_v_5936_);
lean_ctor_set(v_reuseFailAlloc_5946_, 33, v_O_5937_);
lean_ctor_set(v_reuseFailAlloc_5946_, 34, v___x_5943_);
lean_ctor_set(v_reuseFailAlloc_5946_, 35, v_x_5938_);
lean_ctor_set(v_reuseFailAlloc_5946_, 36, v_Z_5939_);
v___x_5945_ = v_reuseFailAlloc_5946_;
goto v_reusejp_5944_;
}
v_reusejp_5944_:
{
return v___x_5945_;
}
}
}
case 34:
{
lean_object* v_G_5949_; lean_object* v_y_5950_; lean_object* v_u_5951_; lean_object* v_Y_5952_; lean_object* v_D_5953_; lean_object* v_M_5954_; lean_object* v_L_5955_; lean_object* v_d_5956_; lean_object* v_Q_5957_; lean_object* v_q_5958_; lean_object* v_w_5959_; lean_object* v_W_5960_; lean_object* v_E_5961_; lean_object* v_e_5962_; lean_object* v_c_5963_; lean_object* v_F_5964_; lean_object* v_a_5965_; lean_object* v_b_5966_; lean_object* v_B_5967_; lean_object* v_h_5968_; lean_object* v_K_5969_; lean_object* v_k_5970_; lean_object* v_H_5971_; lean_object* v_m_5972_; lean_object* v_s_5973_; lean_object* v_S_5974_; lean_object* v_A_5975_; lean_object* v_n_5976_; lean_object* v_N_5977_; lean_object* v_V_5978_; lean_object* v_z_5979_; lean_object* v_zabbrev_5980_; lean_object* v_v_5981_; lean_object* v_O_5982_; lean_object* v_X_5983_; lean_object* v_Z_5984_; lean_object* v___x_5986_; uint8_t v_isShared_5987_; uint8_t v_isSharedCheck_5992_; 
lean_dec_ref_known(v_modifier_4157_, 0);
v_G_5949_ = lean_ctor_get(v_date_4156_, 0);
v_y_5950_ = lean_ctor_get(v_date_4156_, 1);
v_u_5951_ = lean_ctor_get(v_date_4156_, 2);
v_Y_5952_ = lean_ctor_get(v_date_4156_, 3);
v_D_5953_ = lean_ctor_get(v_date_4156_, 4);
v_M_5954_ = lean_ctor_get(v_date_4156_, 5);
v_L_5955_ = lean_ctor_get(v_date_4156_, 6);
v_d_5956_ = lean_ctor_get(v_date_4156_, 7);
v_Q_5957_ = lean_ctor_get(v_date_4156_, 8);
v_q_5958_ = lean_ctor_get(v_date_4156_, 9);
v_w_5959_ = lean_ctor_get(v_date_4156_, 10);
v_W_5960_ = lean_ctor_get(v_date_4156_, 11);
v_E_5961_ = lean_ctor_get(v_date_4156_, 12);
v_e_5962_ = lean_ctor_get(v_date_4156_, 13);
v_c_5963_ = lean_ctor_get(v_date_4156_, 14);
v_F_5964_ = lean_ctor_get(v_date_4156_, 15);
v_a_5965_ = lean_ctor_get(v_date_4156_, 16);
v_b_5966_ = lean_ctor_get(v_date_4156_, 17);
v_B_5967_ = lean_ctor_get(v_date_4156_, 18);
v_h_5968_ = lean_ctor_get(v_date_4156_, 19);
v_K_5969_ = lean_ctor_get(v_date_4156_, 20);
v_k_5970_ = lean_ctor_get(v_date_4156_, 21);
v_H_5971_ = lean_ctor_get(v_date_4156_, 22);
v_m_5972_ = lean_ctor_get(v_date_4156_, 23);
v_s_5973_ = lean_ctor_get(v_date_4156_, 24);
v_S_5974_ = lean_ctor_get(v_date_4156_, 25);
v_A_5975_ = lean_ctor_get(v_date_4156_, 26);
v_n_5976_ = lean_ctor_get(v_date_4156_, 27);
v_N_5977_ = lean_ctor_get(v_date_4156_, 28);
v_V_5978_ = lean_ctor_get(v_date_4156_, 29);
v_z_5979_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_5980_ = lean_ctor_get(v_date_4156_, 31);
v_v_5981_ = lean_ctor_get(v_date_4156_, 32);
v_O_5982_ = lean_ctor_get(v_date_4156_, 33);
v_X_5983_ = lean_ctor_get(v_date_4156_, 34);
v_Z_5984_ = lean_ctor_get(v_date_4156_, 36);
v_isSharedCheck_5992_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_5992_ == 0)
{
lean_object* v_unused_5993_; 
v_unused_5993_ = lean_ctor_get(v_date_4156_, 35);
lean_dec(v_unused_5993_);
v___x_5986_ = v_date_4156_;
v_isShared_5987_ = v_isSharedCheck_5992_;
goto v_resetjp_5985_;
}
else
{
lean_inc(v_Z_5984_);
lean_inc(v_X_5983_);
lean_inc(v_O_5982_);
lean_inc(v_v_5981_);
lean_inc(v_zabbrev_5980_);
lean_inc(v_z_5979_);
lean_inc(v_V_5978_);
lean_inc(v_N_5977_);
lean_inc(v_n_5976_);
lean_inc(v_A_5975_);
lean_inc(v_S_5974_);
lean_inc(v_s_5973_);
lean_inc(v_m_5972_);
lean_inc(v_H_5971_);
lean_inc(v_k_5970_);
lean_inc(v_K_5969_);
lean_inc(v_h_5968_);
lean_inc(v_B_5967_);
lean_inc(v_b_5966_);
lean_inc(v_a_5965_);
lean_inc(v_F_5964_);
lean_inc(v_c_5963_);
lean_inc(v_e_5962_);
lean_inc(v_E_5961_);
lean_inc(v_W_5960_);
lean_inc(v_w_5959_);
lean_inc(v_q_5958_);
lean_inc(v_Q_5957_);
lean_inc(v_d_5956_);
lean_inc(v_L_5955_);
lean_inc(v_M_5954_);
lean_inc(v_D_5953_);
lean_inc(v_Y_5952_);
lean_inc(v_u_5951_);
lean_inc(v_y_5950_);
lean_inc(v_G_5949_);
lean_dec(v_date_4156_);
v___x_5986_ = lean_box(0);
v_isShared_5987_ = v_isSharedCheck_5992_;
goto v_resetjp_5985_;
}
v_resetjp_5985_:
{
lean_object* v___x_5988_; lean_object* v___x_5990_; 
v___x_5988_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5988_, 0, v_data_4158_);
if (v_isShared_5987_ == 0)
{
lean_ctor_set(v___x_5986_, 35, v___x_5988_);
v___x_5990_ = v___x_5986_;
goto v_reusejp_5989_;
}
else
{
lean_object* v_reuseFailAlloc_5991_; 
v_reuseFailAlloc_5991_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_5991_, 0, v_G_5949_);
lean_ctor_set(v_reuseFailAlloc_5991_, 1, v_y_5950_);
lean_ctor_set(v_reuseFailAlloc_5991_, 2, v_u_5951_);
lean_ctor_set(v_reuseFailAlloc_5991_, 3, v_Y_5952_);
lean_ctor_set(v_reuseFailAlloc_5991_, 4, v_D_5953_);
lean_ctor_set(v_reuseFailAlloc_5991_, 5, v_M_5954_);
lean_ctor_set(v_reuseFailAlloc_5991_, 6, v_L_5955_);
lean_ctor_set(v_reuseFailAlloc_5991_, 7, v_d_5956_);
lean_ctor_set(v_reuseFailAlloc_5991_, 8, v_Q_5957_);
lean_ctor_set(v_reuseFailAlloc_5991_, 9, v_q_5958_);
lean_ctor_set(v_reuseFailAlloc_5991_, 10, v_w_5959_);
lean_ctor_set(v_reuseFailAlloc_5991_, 11, v_W_5960_);
lean_ctor_set(v_reuseFailAlloc_5991_, 12, v_E_5961_);
lean_ctor_set(v_reuseFailAlloc_5991_, 13, v_e_5962_);
lean_ctor_set(v_reuseFailAlloc_5991_, 14, v_c_5963_);
lean_ctor_set(v_reuseFailAlloc_5991_, 15, v_F_5964_);
lean_ctor_set(v_reuseFailAlloc_5991_, 16, v_a_5965_);
lean_ctor_set(v_reuseFailAlloc_5991_, 17, v_b_5966_);
lean_ctor_set(v_reuseFailAlloc_5991_, 18, v_B_5967_);
lean_ctor_set(v_reuseFailAlloc_5991_, 19, v_h_5968_);
lean_ctor_set(v_reuseFailAlloc_5991_, 20, v_K_5969_);
lean_ctor_set(v_reuseFailAlloc_5991_, 21, v_k_5970_);
lean_ctor_set(v_reuseFailAlloc_5991_, 22, v_H_5971_);
lean_ctor_set(v_reuseFailAlloc_5991_, 23, v_m_5972_);
lean_ctor_set(v_reuseFailAlloc_5991_, 24, v_s_5973_);
lean_ctor_set(v_reuseFailAlloc_5991_, 25, v_S_5974_);
lean_ctor_set(v_reuseFailAlloc_5991_, 26, v_A_5975_);
lean_ctor_set(v_reuseFailAlloc_5991_, 27, v_n_5976_);
lean_ctor_set(v_reuseFailAlloc_5991_, 28, v_N_5977_);
lean_ctor_set(v_reuseFailAlloc_5991_, 29, v_V_5978_);
lean_ctor_set(v_reuseFailAlloc_5991_, 30, v_z_5979_);
lean_ctor_set(v_reuseFailAlloc_5991_, 31, v_zabbrev_5980_);
lean_ctor_set(v_reuseFailAlloc_5991_, 32, v_v_5981_);
lean_ctor_set(v_reuseFailAlloc_5991_, 33, v_O_5982_);
lean_ctor_set(v_reuseFailAlloc_5991_, 34, v_X_5983_);
lean_ctor_set(v_reuseFailAlloc_5991_, 35, v___x_5988_);
lean_ctor_set(v_reuseFailAlloc_5991_, 36, v_Z_5984_);
v___x_5990_ = v_reuseFailAlloc_5991_;
goto v_reusejp_5989_;
}
v_reusejp_5989_:
{
return v___x_5990_;
}
}
}
default: 
{
lean_object* v_G_5994_; lean_object* v_y_5995_; lean_object* v_u_5996_; lean_object* v_Y_5997_; lean_object* v_D_5998_; lean_object* v_M_5999_; lean_object* v_L_6000_; lean_object* v_d_6001_; lean_object* v_Q_6002_; lean_object* v_q_6003_; lean_object* v_w_6004_; lean_object* v_W_6005_; lean_object* v_E_6006_; lean_object* v_e_6007_; lean_object* v_c_6008_; lean_object* v_F_6009_; lean_object* v_a_6010_; lean_object* v_b_6011_; lean_object* v_B_6012_; lean_object* v_h_6013_; lean_object* v_K_6014_; lean_object* v_k_6015_; lean_object* v_H_6016_; lean_object* v_m_6017_; lean_object* v_s_6018_; lean_object* v_S_6019_; lean_object* v_A_6020_; lean_object* v_n_6021_; lean_object* v_N_6022_; lean_object* v_V_6023_; lean_object* v_z_6024_; lean_object* v_zabbrev_6025_; lean_object* v_v_6026_; lean_object* v_O_6027_; lean_object* v_X_6028_; lean_object* v_x_6029_; lean_object* v___x_6031_; uint8_t v_isShared_6032_; uint8_t v_isSharedCheck_6037_; 
lean_dec_ref_known(v_modifier_4157_, 0);
v_G_5994_ = lean_ctor_get(v_date_4156_, 0);
v_y_5995_ = lean_ctor_get(v_date_4156_, 1);
v_u_5996_ = lean_ctor_get(v_date_4156_, 2);
v_Y_5997_ = lean_ctor_get(v_date_4156_, 3);
v_D_5998_ = lean_ctor_get(v_date_4156_, 4);
v_M_5999_ = lean_ctor_get(v_date_4156_, 5);
v_L_6000_ = lean_ctor_get(v_date_4156_, 6);
v_d_6001_ = lean_ctor_get(v_date_4156_, 7);
v_Q_6002_ = lean_ctor_get(v_date_4156_, 8);
v_q_6003_ = lean_ctor_get(v_date_4156_, 9);
v_w_6004_ = lean_ctor_get(v_date_4156_, 10);
v_W_6005_ = lean_ctor_get(v_date_4156_, 11);
v_E_6006_ = lean_ctor_get(v_date_4156_, 12);
v_e_6007_ = lean_ctor_get(v_date_4156_, 13);
v_c_6008_ = lean_ctor_get(v_date_4156_, 14);
v_F_6009_ = lean_ctor_get(v_date_4156_, 15);
v_a_6010_ = lean_ctor_get(v_date_4156_, 16);
v_b_6011_ = lean_ctor_get(v_date_4156_, 17);
v_B_6012_ = lean_ctor_get(v_date_4156_, 18);
v_h_6013_ = lean_ctor_get(v_date_4156_, 19);
v_K_6014_ = lean_ctor_get(v_date_4156_, 20);
v_k_6015_ = lean_ctor_get(v_date_4156_, 21);
v_H_6016_ = lean_ctor_get(v_date_4156_, 22);
v_m_6017_ = lean_ctor_get(v_date_4156_, 23);
v_s_6018_ = lean_ctor_get(v_date_4156_, 24);
v_S_6019_ = lean_ctor_get(v_date_4156_, 25);
v_A_6020_ = lean_ctor_get(v_date_4156_, 26);
v_n_6021_ = lean_ctor_get(v_date_4156_, 27);
v_N_6022_ = lean_ctor_get(v_date_4156_, 28);
v_V_6023_ = lean_ctor_get(v_date_4156_, 29);
v_z_6024_ = lean_ctor_get(v_date_4156_, 30);
v_zabbrev_6025_ = lean_ctor_get(v_date_4156_, 31);
v_v_6026_ = lean_ctor_get(v_date_4156_, 32);
v_O_6027_ = lean_ctor_get(v_date_4156_, 33);
v_X_6028_ = lean_ctor_get(v_date_4156_, 34);
v_x_6029_ = lean_ctor_get(v_date_4156_, 35);
v_isSharedCheck_6037_ = !lean_is_exclusive(v_date_4156_);
if (v_isSharedCheck_6037_ == 0)
{
lean_object* v_unused_6038_; 
v_unused_6038_ = lean_ctor_get(v_date_4156_, 36);
lean_dec(v_unused_6038_);
v___x_6031_ = v_date_4156_;
v_isShared_6032_ = v_isSharedCheck_6037_;
goto v_resetjp_6030_;
}
else
{
lean_inc(v_x_6029_);
lean_inc(v_X_6028_);
lean_inc(v_O_6027_);
lean_inc(v_v_6026_);
lean_inc(v_zabbrev_6025_);
lean_inc(v_z_6024_);
lean_inc(v_V_6023_);
lean_inc(v_N_6022_);
lean_inc(v_n_6021_);
lean_inc(v_A_6020_);
lean_inc(v_S_6019_);
lean_inc(v_s_6018_);
lean_inc(v_m_6017_);
lean_inc(v_H_6016_);
lean_inc(v_k_6015_);
lean_inc(v_K_6014_);
lean_inc(v_h_6013_);
lean_inc(v_B_6012_);
lean_inc(v_b_6011_);
lean_inc(v_a_6010_);
lean_inc(v_F_6009_);
lean_inc(v_c_6008_);
lean_inc(v_e_6007_);
lean_inc(v_E_6006_);
lean_inc(v_W_6005_);
lean_inc(v_w_6004_);
lean_inc(v_q_6003_);
lean_inc(v_Q_6002_);
lean_inc(v_d_6001_);
lean_inc(v_L_6000_);
lean_inc(v_M_5999_);
lean_inc(v_D_5998_);
lean_inc(v_Y_5997_);
lean_inc(v_u_5996_);
lean_inc(v_y_5995_);
lean_inc(v_G_5994_);
lean_dec(v_date_4156_);
v___x_6031_ = lean_box(0);
v_isShared_6032_ = v_isSharedCheck_6037_;
goto v_resetjp_6030_;
}
v_resetjp_6030_:
{
lean_object* v___x_6033_; lean_object* v___x_6035_; 
v___x_6033_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6033_, 0, v_data_4158_);
if (v_isShared_6032_ == 0)
{
lean_ctor_set(v___x_6031_, 36, v___x_6033_);
v___x_6035_ = v___x_6031_;
goto v_reusejp_6034_;
}
else
{
lean_object* v_reuseFailAlloc_6036_; 
v_reuseFailAlloc_6036_ = lean_alloc_ctor(0, 37, 0);
lean_ctor_set(v_reuseFailAlloc_6036_, 0, v_G_5994_);
lean_ctor_set(v_reuseFailAlloc_6036_, 1, v_y_5995_);
lean_ctor_set(v_reuseFailAlloc_6036_, 2, v_u_5996_);
lean_ctor_set(v_reuseFailAlloc_6036_, 3, v_Y_5997_);
lean_ctor_set(v_reuseFailAlloc_6036_, 4, v_D_5998_);
lean_ctor_set(v_reuseFailAlloc_6036_, 5, v_M_5999_);
lean_ctor_set(v_reuseFailAlloc_6036_, 6, v_L_6000_);
lean_ctor_set(v_reuseFailAlloc_6036_, 7, v_d_6001_);
lean_ctor_set(v_reuseFailAlloc_6036_, 8, v_Q_6002_);
lean_ctor_set(v_reuseFailAlloc_6036_, 9, v_q_6003_);
lean_ctor_set(v_reuseFailAlloc_6036_, 10, v_w_6004_);
lean_ctor_set(v_reuseFailAlloc_6036_, 11, v_W_6005_);
lean_ctor_set(v_reuseFailAlloc_6036_, 12, v_E_6006_);
lean_ctor_set(v_reuseFailAlloc_6036_, 13, v_e_6007_);
lean_ctor_set(v_reuseFailAlloc_6036_, 14, v_c_6008_);
lean_ctor_set(v_reuseFailAlloc_6036_, 15, v_F_6009_);
lean_ctor_set(v_reuseFailAlloc_6036_, 16, v_a_6010_);
lean_ctor_set(v_reuseFailAlloc_6036_, 17, v_b_6011_);
lean_ctor_set(v_reuseFailAlloc_6036_, 18, v_B_6012_);
lean_ctor_set(v_reuseFailAlloc_6036_, 19, v_h_6013_);
lean_ctor_set(v_reuseFailAlloc_6036_, 20, v_K_6014_);
lean_ctor_set(v_reuseFailAlloc_6036_, 21, v_k_6015_);
lean_ctor_set(v_reuseFailAlloc_6036_, 22, v_H_6016_);
lean_ctor_set(v_reuseFailAlloc_6036_, 23, v_m_6017_);
lean_ctor_set(v_reuseFailAlloc_6036_, 24, v_s_6018_);
lean_ctor_set(v_reuseFailAlloc_6036_, 25, v_S_6019_);
lean_ctor_set(v_reuseFailAlloc_6036_, 26, v_A_6020_);
lean_ctor_set(v_reuseFailAlloc_6036_, 27, v_n_6021_);
lean_ctor_set(v_reuseFailAlloc_6036_, 28, v_N_6022_);
lean_ctor_set(v_reuseFailAlloc_6036_, 29, v_V_6023_);
lean_ctor_set(v_reuseFailAlloc_6036_, 30, v_z_6024_);
lean_ctor_set(v_reuseFailAlloc_6036_, 31, v_zabbrev_6025_);
lean_ctor_set(v_reuseFailAlloc_6036_, 32, v_v_6026_);
lean_ctor_set(v_reuseFailAlloc_6036_, 33, v_O_6027_);
lean_ctor_set(v_reuseFailAlloc_6036_, 34, v_X_6028_);
lean_ctor_set(v_reuseFailAlloc_6036_, 35, v_x_6029_);
lean_ctor_set(v_reuseFailAlloc_6036_, 36, v___x_6033_);
v___x_6035_ = v_reuseFailAlloc_6036_;
goto v_reusejp_6034_;
}
v_reusejp_6034_:
{
return v___x_6035_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_convertYearAndEra(lean_object* v_year_6039_, uint8_t v_x_6040_){
_start:
{
if (v_x_6040_ == 0)
{
lean_object* v___x_6041_; lean_object* v___x_6042_; 
v___x_6041_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_6042_ = lean_int_sub(v___x_6041_, v_year_6039_);
return v___x_6042_;
}
else
{
lean_inc(v_year_6039_);
return v_year_6039_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_convertYearAndEra___boxed(lean_object* v_year_6043_, lean_object* v_x_6044_){
_start:
{
uint8_t v_x_36__boxed_6045_; lean_object* v_res_6046_; 
v_x_36__boxed_6045_ = lean_unbox(v_x_6044_);
v_res_6046_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_convertYearAndEra(v_year_6043_, v_x_36__boxed_6045_);
lean_dec(v_year_6043_);
return v_res_6046_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_markerOfDayPeriod(uint8_t v_x_6047_){
_start:
{
switch(v_x_6047_)
{
case 1:
{
uint8_t v___x_6048_; 
v___x_6048_ = 1;
return v___x_6048_;
}
case 2:
{
uint8_t v___x_6049_; 
v___x_6049_ = 1;
return v___x_6049_;
}
default: 
{
uint8_t v___x_6050_; 
v___x_6050_ = 0;
return v___x_6050_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_markerOfDayPeriod___boxed(lean_object* v_x_6051_){
_start:
{
uint8_t v_x_28__boxed_6052_; uint8_t v_res_6053_; lean_object* v_r_6054_; 
v_x_28__boxed_6052_ = lean_unbox(v_x_6051_);
v_res_6053_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_markerOfDayPeriod(v_x_28__boxed_6052_);
v_r_6054_ = lean_box(v_res_6053_);
return v_r_6054_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_markerOfExtendedDayPeriod(lean_object* v_hour_6055_, uint8_t v_x_6056_){
_start:
{
switch(v_x_6056_)
{
case 1:
{
lean_object* v___x_6057_; uint8_t v___x_6058_; 
v___x_6057_ = lean_obj_once(&l_Std_Time_classifyExtendedDayPeriod___closed__0, &l_Std_Time_classifyExtendedDayPeriod___closed__0_once, _init_l_Std_Time_classifyExtendedDayPeriod___closed__0);
v___x_6058_ = lean_int_dec_lt(v_hour_6055_, v___x_6057_);
if (v___x_6058_ == 0)
{
uint8_t v___x_6059_; 
v___x_6059_ = 1;
return v___x_6059_;
}
else
{
uint8_t v___x_6060_; 
v___x_6060_ = 0;
return v___x_6060_;
}
}
case 3:
{
uint8_t v___x_6061_; 
v___x_6061_ = 1;
return v___x_6061_;
}
case 4:
{
uint8_t v___x_6062_; 
v___x_6062_ = 1;
return v___x_6062_;
}
case 5:
{
uint8_t v___x_6063_; 
v___x_6063_ = 1;
return v___x_6063_;
}
default: 
{
uint8_t v___x_6064_; 
v___x_6064_ = 0;
return v___x_6064_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_markerOfExtendedDayPeriod___boxed(lean_object* v_hour_6065_, lean_object* v_x_6066_){
_start:
{
uint8_t v_x_56__boxed_6067_; uint8_t v_res_6068_; lean_object* v_r_6069_; 
v_x_56__boxed_6067_ = lean_unbox(v_x_6066_);
v_res_6068_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_markerOfExtendedDayPeriod(v_hour_6065_, v_x_56__boxed_6067_);
lean_dec(v_hour_6065_);
v_r_6069_ = lean_box(v_res_6068_);
return v_r_6069_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_offsetOfZoneId_x3f___lam__0(lean_object* v___x_6070_, lean_object* v___y_6071_){
_start:
{
lean_object* v_pos_6073_; lean_object* v___x_6093_; 
lean_inc_ref(v___y_6071_);
v___x_6093_ = l_Std_Internal_Parsec_String_pstring(v___x_6070_, v___y_6071_);
if (lean_obj_tag(v___x_6093_) == 0)
{
lean_object* v_pos_6094_; 
lean_dec_ref(v___y_6071_);
v_pos_6094_ = lean_ctor_get(v___x_6093_, 0);
lean_inc(v_pos_6094_);
lean_dec_ref_known(v___x_6093_, 2);
v_pos_6073_ = v_pos_6094_;
goto v___jp_6072_;
}
else
{
lean_object* v_pos_6095_; lean_object* v_err_6096_; lean_object* v___x_6098_; uint8_t v_isShared_6099_; uint8_t v_isSharedCheck_6106_; 
v_pos_6095_ = lean_ctor_get(v___x_6093_, 0);
v_err_6096_ = lean_ctor_get(v___x_6093_, 1);
v_isSharedCheck_6106_ = !lean_is_exclusive(v___x_6093_);
if (v_isSharedCheck_6106_ == 0)
{
v___x_6098_ = v___x_6093_;
v_isShared_6099_ = v_isSharedCheck_6106_;
goto v_resetjp_6097_;
}
else
{
lean_inc(v_err_6096_);
lean_inc(v_pos_6095_);
lean_dec(v___x_6093_);
v___x_6098_ = lean_box(0);
v_isShared_6099_ = v_isSharedCheck_6106_;
goto v_resetjp_6097_;
}
v_resetjp_6097_:
{
lean_object* v_snd_6100_; lean_object* v_snd_6101_; uint8_t v_decide_6102_; 
v_snd_6100_ = lean_ctor_get(v___y_6071_, 1);
lean_inc(v_snd_6100_);
lean_dec_ref(v___y_6071_);
v_snd_6101_ = lean_ctor_get(v_pos_6095_, 1);
v_decide_6102_ = lean_nat_dec_eq(v_snd_6100_, v_snd_6101_);
lean_dec(v_snd_6100_);
if (v_decide_6102_ == 0)
{
lean_object* v___x_6104_; 
if (v_isShared_6099_ == 0)
{
v___x_6104_ = v___x_6098_;
goto v_reusejp_6103_;
}
else
{
lean_object* v_reuseFailAlloc_6105_; 
v_reuseFailAlloc_6105_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6105_, 0, v_pos_6095_);
lean_ctor_set(v_reuseFailAlloc_6105_, 1, v_err_6096_);
v___x_6104_ = v_reuseFailAlloc_6105_;
goto v_reusejp_6103_;
}
v_reusejp_6103_:
{
return v___x_6104_;
}
}
else
{
lean_del_object(v___x_6098_);
lean_dec(v_err_6096_);
v_pos_6073_ = v_pos_6095_;
goto v___jp_6072_;
}
}
}
v___jp_6072_:
{
uint8_t v___x_6074_; uint8_t v___x_6075_; uint8_t v___x_6076_; lean_object* v___x_6077_; 
v___x_6074_ = 0;
v___x_6075_ = 2;
v___x_6076_ = 1;
v___x_6077_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset(v___x_6074_, v___x_6075_, v___x_6076_, v_pos_6073_);
if (lean_obj_tag(v___x_6077_) == 0)
{
lean_object* v_pos_6078_; lean_object* v_fst_6079_; lean_object* v_snd_6080_; lean_object* v___x_6081_; uint8_t v_decide_6082_; 
v_pos_6078_ = lean_ctor_get(v___x_6077_, 0);
v_fst_6079_ = lean_ctor_get(v_pos_6078_, 0);
v_snd_6080_ = lean_ctor_get(v_pos_6078_, 1);
v___x_6081_ = lean_string_utf8_byte_size(v_fst_6079_);
v_decide_6082_ = lean_nat_dec_eq(v_snd_6080_, v___x_6081_);
if (v_decide_6082_ == 0)
{
lean_object* v___x_6084_; uint8_t v_isShared_6085_; uint8_t v_isSharedCheck_6090_; 
lean_inc(v_pos_6078_);
v_isSharedCheck_6090_ = !lean_is_exclusive(v___x_6077_);
if (v_isSharedCheck_6090_ == 0)
{
lean_object* v_unused_6091_; lean_object* v_unused_6092_; 
v_unused_6091_ = lean_ctor_get(v___x_6077_, 1);
lean_dec(v_unused_6091_);
v_unused_6092_ = lean_ctor_get(v___x_6077_, 0);
lean_dec(v_unused_6092_);
v___x_6084_ = v___x_6077_;
v_isShared_6085_ = v_isSharedCheck_6090_;
goto v_resetjp_6083_;
}
else
{
lean_dec(v___x_6077_);
v___x_6084_ = lean_box(0);
v_isShared_6085_ = v_isSharedCheck_6090_;
goto v_resetjp_6083_;
}
v_resetjp_6083_:
{
lean_object* v___x_6086_; lean_object* v___x_6088_; 
v___x_6086_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_specParser___closed__2));
if (v_isShared_6085_ == 0)
{
lean_ctor_set_tag(v___x_6084_, 1);
lean_ctor_set(v___x_6084_, 1, v___x_6086_);
v___x_6088_ = v___x_6084_;
goto v_reusejp_6087_;
}
else
{
lean_object* v_reuseFailAlloc_6089_; 
v_reuseFailAlloc_6089_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6089_, 0, v_pos_6078_);
lean_ctor_set(v_reuseFailAlloc_6089_, 1, v___x_6086_);
v___x_6088_ = v_reuseFailAlloc_6089_;
goto v_reusejp_6087_;
}
v_reusejp_6087_:
{
return v___x_6088_;
}
}
}
else
{
return v___x_6077_;
}
}
else
{
return v___x_6077_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_offsetOfZoneId_x3f(lean_object* v_id_6109_){
_start:
{
lean_object* v___f_6110_; lean_object* v___x_6111_; 
v___f_6110_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_offsetOfZoneId_x3f___closed__0));
v___x_6111_ = l_Std_Internal_Parsec_String_Parser_run___redArg(v___f_6110_, v_id_6109_);
if (lean_obj_tag(v___x_6111_) == 0)
{
lean_object* v___x_6112_; 
lean_dec_ref_known(v___x_6111_, 1);
v___x_6112_ = lean_box(0);
return v___x_6112_;
}
else
{
lean_object* v_a_6113_; lean_object* v___x_6115_; uint8_t v_isShared_6116_; uint8_t v_isSharedCheck_6120_; 
v_a_6113_ = lean_ctor_get(v___x_6111_, 0);
v_isSharedCheck_6120_ = !lean_is_exclusive(v___x_6111_);
if (v_isSharedCheck_6120_ == 0)
{
v___x_6115_ = v___x_6111_;
v_isShared_6116_ = v_isSharedCheck_6120_;
goto v_resetjp_6114_;
}
else
{
lean_inc(v_a_6113_);
lean_dec(v___x_6111_);
v___x_6115_ = lean_box(0);
v_isShared_6116_ = v_isSharedCheck_6120_;
goto v_resetjp_6114_;
}
v_resetjp_6114_:
{
lean_object* v___x_6118_; 
if (v_isShared_6116_ == 0)
{
v___x_6118_ = v___x_6115_;
goto v_reusejp_6117_;
}
else
{
lean_object* v_reuseFailAlloc_6119_; 
v_reuseFailAlloc_6119_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6119_, 0, v_a_6113_);
v___x_6118_ = v_reuseFailAlloc_6119_;
goto v_reusejp_6117_;
}
v_reusejp_6117_:
{
return v___x_6118_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_ofWeekDate(lean_object* v_dateformat_6121_, lean_object* v_year_6122_, lean_object* v_week_6123_, uint8_t v_weekday_6124_){
_start:
{
uint8_t v_firstDayOfWeek_6125_; lean_object* v_minimalDaysInFirstWeek_6126_; lean_object* v_start_6127_; lean_object* v___x_6128_; lean_object* v___x_6129_; lean_object* v___x_6130_; lean_object* v___x_6131_; lean_object* v_dayOfWeek_6132_; lean_object* v___x_6133_; lean_object* v___x_6134_; lean_object* v___x_6135_; lean_object* v___x_6136_; lean_object* v_dateDays_6137_; lean_object* v___x_6138_; lean_object* v_date_6139_; lean_object* v___x_6140_; uint8_t v___x_6141_; 
v_firstDayOfWeek_6125_ = lean_ctor_get_uint8(v_dateformat_6121_, sizeof(void*)*2);
v_minimalDaysInFirstWeek_6126_ = lean_ctor_get(v_dateformat_6121_, 0);
lean_inc(v_year_6122_);
v_start_6127_ = l_Std_Time_PlainDate_startOfWeekBasedYear(v_year_6122_, v_firstDayOfWeek_6125_, v_minimalDaysInFirstWeek_6126_);
v___x_6128_ = l_Std_Time_Weekday_toOrdinal(v_weekday_6124_);
v___x_6129_ = l_Std_Time_Weekday_toOrdinal(v_firstDayOfWeek_6125_);
v___x_6130_ = lean_int_sub(v___x_6128_, v___x_6129_);
lean_dec(v___x_6129_);
lean_dec(v___x_6128_);
v___x_6131_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__1, &l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__1_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__1);
v_dayOfWeek_6132_ = lean_int_emod(v___x_6130_, v___x_6131_);
lean_dec(v___x_6130_);
v___x_6133_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_6134_ = lean_int_sub(v_week_6123_, v___x_6133_);
v___x_6135_ = lean_int_mul(v___x_6134_, v___x_6131_);
lean_dec(v___x_6134_);
v___x_6136_ = lean_int_add(v___x_6135_, v_dayOfWeek_6132_);
lean_dec(v_dayOfWeek_6132_);
lean_dec(v___x_6135_);
v_dateDays_6137_ = l_Std_Time_PlainDate_toEpochDay(v_start_6127_);
v___x_6138_ = lean_int_add(v_dateDays_6137_, v___x_6136_);
lean_dec(v___x_6136_);
lean_dec(v_dateDays_6137_);
v_date_6139_ = l_Std_Time_PlainDate_ofEpochDay(v___x_6138_);
lean_dec(v___x_6138_);
lean_inc_ref(v_date_6139_);
v___x_6140_ = l_Std_Time_PlainDate_weekYear(v_date_6139_, v_firstDayOfWeek_6125_, v_minimalDaysInFirstWeek_6126_);
v___x_6141_ = lean_int_dec_eq(v___x_6140_, v_year_6122_);
lean_dec(v_year_6122_);
lean_dec(v___x_6140_);
if (v___x_6141_ == 0)
{
lean_object* v___x_6142_; 
lean_dec_ref(v_date_6139_);
v___x_6142_ = lean_box(0);
return v___x_6142_;
}
else
{
lean_object* v___x_6143_; 
v___x_6143_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6143_, 0, v_date_6139_);
return v___x_6143_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_ofWeekDate___boxed(lean_object* v_dateformat_6144_, lean_object* v_year_6145_, lean_object* v_week_6146_, lean_object* v_weekday_6147_){
_start:
{
uint8_t v_weekday_boxed_6148_; lean_object* v_res_6149_; 
v_weekday_boxed_6148_ = lean_unbox(v_weekday_6147_);
v_res_6149_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_ofWeekDate(v_dateformat_6144_, v_year_6145_, v_week_6146_, v_weekday_boxed_6148_);
lean_dec(v_week_6146_);
lean_dec_ref(v_dateformat_6144_);
return v_res_6149_;
}
}
LEAN_EXPORT lean_object* l_List_findSome_x3f___at___00__private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_ofWeekYearMonthDay_spec__0(lean_object* v_month_6150_, lean_object* v_day_6151_, lean_object* v_dateformat_6152_, lean_object* v_year_6153_, lean_object* v_x_6154_){
_start:
{
if (lean_obj_tag(v_x_6154_) == 0)
{
lean_object* v___x_6155_; 
lean_dec(v_day_6151_);
lean_dec(v_month_6150_);
v___x_6155_ = lean_box(0);
return v___x_6155_;
}
else
{
lean_object* v_head_6156_; lean_object* v_tail_6157_; uint8_t v___y_6159_; lean_object* v___x_6170_; lean_object* v___x_6171_; lean_object* v___x_6172_; uint8_t v___x_6173_; 
v_head_6156_ = lean_ctor_get(v_x_6154_, 0);
v_tail_6157_ = lean_ctor_get(v_x_6154_, 1);
v___x_6170_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__0);
v___x_6171_ = lean_int_mod(v_head_6156_, v___x_6170_);
v___x_6172_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___x_6173_ = lean_int_dec_eq(v___x_6171_, v___x_6172_);
lean_dec(v___x_6171_);
if (v___x_6173_ == 0)
{
v___y_6159_ = v___x_6173_;
goto v___jp_6158_;
}
else
{
lean_object* v___x_6174_; lean_object* v___x_6175_; uint8_t v___x_6176_; 
v___x_6174_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0);
v___x_6175_ = lean_int_mod(v_head_6156_, v___x_6174_);
v___x_6176_ = lean_int_dec_eq(v___x_6175_, v___x_6172_);
lean_dec(v___x_6175_);
if (v___x_6176_ == 0)
{
v___y_6159_ = v___x_6173_;
goto v___jp_6158_;
}
else
{
lean_object* v___x_6177_; lean_object* v___x_6178_; uint8_t v___x_6179_; 
v___x_6177_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__1, &l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__1_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__1);
v___x_6178_ = lean_int_mod(v_head_6156_, v___x_6177_);
v___x_6179_ = lean_int_dec_eq(v___x_6178_, v___x_6172_);
lean_dec(v___x_6178_);
v___y_6159_ = v___x_6179_;
goto v___jp_6158_;
}
}
v___jp_6158_:
{
lean_object* v___x_6160_; uint8_t v___x_6161_; 
v___x_6160_ = l_Std_Time_Month_Ordinal_days(v___y_6159_, v_month_6150_);
v___x_6161_ = lean_int_dec_le(v_day_6151_, v___x_6160_);
lean_dec(v___x_6160_);
if (v___x_6161_ == 0)
{
v_x_6154_ = v_tail_6157_;
goto _start;
}
else
{
uint8_t v_firstDayOfWeek_6163_; lean_object* v_minimalDaysInFirstWeek_6164_; lean_object* v___x_6165_; lean_object* v___x_6166_; lean_object* v___x_6167_; uint8_t v___x_6168_; 
v_firstDayOfWeek_6163_ = lean_ctor_get_uint8(v_dateformat_6152_, sizeof(void*)*2);
v_minimalDaysInFirstWeek_6164_ = lean_ctor_get(v_dateformat_6152_, 0);
lean_inc(v_day_6151_);
lean_inc(v_month_6150_);
lean_inc(v_head_6156_);
v___x_6165_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6165_, 0, v_head_6156_);
lean_ctor_set(v___x_6165_, 1, v_month_6150_);
lean_ctor_set(v___x_6165_, 2, v_day_6151_);
lean_inc_ref(v___x_6165_);
v___x_6166_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6166_, 0, v___x_6165_);
v___x_6167_ = l_Std_Time_PlainDate_weekYear(v___x_6165_, v_firstDayOfWeek_6163_, v_minimalDaysInFirstWeek_6164_);
v___x_6168_ = lean_int_dec_eq(v___x_6167_, v_year_6153_);
lean_dec(v___x_6167_);
if (v___x_6168_ == 0)
{
lean_dec_ref_known(v___x_6166_, 1);
v_x_6154_ = v_tail_6157_;
goto _start;
}
else
{
lean_dec(v_day_6151_);
lean_dec(v_month_6150_);
return v___x_6166_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_findSome_x3f___at___00__private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_ofWeekYearMonthDay_spec__0___boxed(lean_object* v_month_6180_, lean_object* v_day_6181_, lean_object* v_dateformat_6182_, lean_object* v_year_6183_, lean_object* v_x_6184_){
_start:
{
lean_object* v_res_6185_; 
v_res_6185_ = l_List_findSome_x3f___at___00__private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_ofWeekYearMonthDay_spec__0(v_month_6180_, v_day_6181_, v_dateformat_6182_, v_year_6183_, v_x_6184_);
lean_dec(v_x_6184_);
lean_dec(v_year_6183_);
lean_dec_ref(v_dateformat_6182_);
return v_res_6185_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_ofWeekYearMonthDay(lean_object* v_dateformat_6186_, lean_object* v_year_6187_, lean_object* v_month_6188_, lean_object* v_day_6189_){
_start:
{
lean_object* v___x_6190_; lean_object* v___x_6191_; lean_object* v___x_6192_; lean_object* v___x_6193_; lean_object* v___x_6194_; lean_object* v___x_6195_; lean_object* v___x_6196_; lean_object* v___x_6197_; 
v___x_6190_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_6191_ = lean_int_sub(v_year_6187_, v___x_6190_);
v___x_6192_ = lean_int_add(v_year_6187_, v___x_6190_);
v___x_6193_ = lean_box(0);
v___x_6194_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6194_, 0, v___x_6192_);
lean_ctor_set(v___x_6194_, 1, v___x_6193_);
v___x_6195_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6195_, 0, v___x_6191_);
lean_ctor_set(v___x_6195_, 1, v___x_6194_);
lean_inc(v_year_6187_);
v___x_6196_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6196_, 0, v_year_6187_);
lean_ctor_set(v___x_6196_, 1, v___x_6195_);
v___x_6197_ = l_List_findSome_x3f___at___00__private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_ofWeekYearMonthDay_spec__0(v_month_6188_, v_day_6189_, v_dateformat_6186_, v_year_6187_, v___x_6196_);
lean_dec_ref_known(v___x_6196_, 2);
lean_dec(v_year_6187_);
return v___x_6197_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_ofWeekYearMonthDay___boxed(lean_object* v_dateformat_6198_, lean_object* v_year_6199_, lean_object* v_month_6200_, lean_object* v_day_6201_){
_start:
{
lean_object* v_res_6202_; 
v_res_6202_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_ofWeekYearMonthDay(v_dateformat_6198_, v_year_6199_, v_month_6200_, v_day_6201_);
lean_dec_ref(v_dateformat_6198_);
return v_res_6202_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__0(void){
_start:
{
lean_object* v___x_6203_; lean_object* v___x_6204_; 
v___x_6203_ = lean_unsigned_to_nat(11u);
v___x_6204_ = lean_nat_to_int(v___x_6203_);
return v___x_6204_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__1(void){
_start:
{
lean_object* v___x_6205_; lean_object* v___x_6206_; lean_object* v___x_6207_; 
v___x_6205_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__0);
v___x_6206_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_6207_ = lean_int_add(v___x_6206_, v___x_6205_);
return v___x_6207_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__2(void){
_start:
{
lean_object* v___x_6208_; lean_object* v___x_6209_; lean_object* v___x_6210_; 
v___x_6208_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_6209_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__1, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__1_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__1);
v___x_6210_ = lean_int_sub(v___x_6209_, v___x_6208_);
return v___x_6210_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__3(void){
_start:
{
lean_object* v___x_6211_; lean_object* v___x_6212_; lean_object* v_range_6213_; 
v___x_6211_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_6212_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__2, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__2_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__2);
v_range_6213_ = lean_int_add(v___x_6212_, v___x_6211_);
return v_range_6213_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__4(void){
_start:
{
lean_object* v___x_6214_; lean_object* v___x_6215_; 
v___x_6214_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_6215_ = lean_int_sub(v___x_6214_, v___x_6214_);
return v___x_6215_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__5(void){
_start:
{
lean_object* v_range_6216_; lean_object* v___x_6217_; lean_object* v___x_6218_; 
v_range_6216_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__3, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__3_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__3);
v___x_6217_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__4, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__4_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__4);
v___x_6218_ = lean_int_emod(v___x_6217_, v_range_6216_);
return v___x_6218_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__6(void){
_start:
{
lean_object* v_range_6219_; lean_object* v___x_6220_; lean_object* v___x_6221_; 
v_range_6219_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__3, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__3_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__3);
v___x_6220_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__5, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__5_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__5);
v___x_6221_ = lean_int_add(v___x_6220_, v_range_6219_);
return v___x_6221_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__7(void){
_start:
{
lean_object* v_range_6222_; lean_object* v___x_6223_; lean_object* v___x_6224_; 
v_range_6222_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__3, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__3_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__3);
v___x_6223_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__6, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__6_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__6);
v___x_6224_ = lean_int_emod(v___x_6223_, v_range_6222_);
return v___x_6224_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__8(void){
_start:
{
lean_object* v___x_6225_; lean_object* v___x_6226_; lean_object* v___x_6227_; 
v___x_6225_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_6226_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__7, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__7_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__7);
v___x_6227_ = lean_int_add(v___x_6226_, v___x_6225_);
return v___x_6227_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__9(void){
_start:
{
lean_object* v___x_6228_; lean_object* v___x_6229_; 
v___x_6228_ = lean_unsigned_to_nat(30u);
v___x_6229_ = lean_nat_to_int(v___x_6228_);
return v___x_6229_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__10(void){
_start:
{
lean_object* v___x_6230_; lean_object* v___x_6231_; lean_object* v___x_6232_; 
v___x_6230_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__9, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__9_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__9);
v___x_6231_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_6232_ = lean_int_add(v___x_6231_, v___x_6230_);
return v___x_6232_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__11(void){
_start:
{
lean_object* v___x_6233_; lean_object* v___x_6234_; lean_object* v___x_6235_; 
v___x_6233_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_6234_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__10, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__10_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__10);
v___x_6235_ = lean_int_sub(v___x_6234_, v___x_6233_);
return v___x_6235_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__12(void){
_start:
{
lean_object* v___x_6236_; lean_object* v___x_6237_; lean_object* v_range_6238_; 
v___x_6236_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_6237_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__11, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__11_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__11);
v_range_6238_ = lean_int_add(v___x_6237_, v___x_6236_);
return v_range_6238_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__13(void){
_start:
{
lean_object* v_range_6239_; lean_object* v___x_6240_; lean_object* v___x_6241_; 
v_range_6239_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__12, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__12_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__12);
v___x_6240_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__4, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__4_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__4);
v___x_6241_ = lean_int_emod(v___x_6240_, v_range_6239_);
return v___x_6241_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__14(void){
_start:
{
lean_object* v_range_6242_; lean_object* v___x_6243_; lean_object* v___x_6244_; 
v_range_6242_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__12, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__12_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__12);
v___x_6243_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__13, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__13_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__13);
v___x_6244_ = lean_int_add(v___x_6243_, v_range_6242_);
return v___x_6244_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__15(void){
_start:
{
lean_object* v_range_6245_; lean_object* v___x_6246_; lean_object* v___x_6247_; 
v_range_6245_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__12, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__12_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__12);
v___x_6246_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__14, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__14_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__14);
v___x_6247_ = lean_int_emod(v___x_6246_, v_range_6245_);
return v___x_6247_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__16(void){
_start:
{
lean_object* v___x_6248_; lean_object* v___x_6249_; lean_object* v___x_6250_; 
v___x_6248_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_6249_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__15, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__15_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__15);
v___x_6250_ = lean_int_add(v___x_6249_, v___x_6248_);
return v___x_6250_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0(lean_object* v_year_x3f_6251_, lean_object* v_x_6252_){
_start:
{
lean_object* v___y_6254_; lean_object* v___y_6255_; lean_object* v___y_6256_; uint8_t v___y_6257_; lean_object* v___y_6264_; 
if (lean_obj_tag(v_year_x3f_6251_) == 0)
{
lean_object* v___x_6277_; 
v___x_6277_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___y_6264_ = v___x_6277_;
goto v___jp_6263_;
}
else
{
lean_object* v_val_6278_; 
v_val_6278_ = lean_ctor_get(v_year_x3f_6251_, 0);
lean_inc(v_val_6278_);
lean_dec_ref_known(v_year_x3f_6251_, 1);
v___y_6264_ = v_val_6278_;
goto v___jp_6263_;
}
v___jp_6253_:
{
lean_object* v___x_6258_; uint8_t v___x_6259_; 
v___x_6258_ = l_Std_Time_Month_Ordinal_days(v___y_6257_, v___y_6254_);
v___x_6259_ = lean_int_dec_le(v___y_6256_, v___x_6258_);
lean_dec(v___x_6258_);
if (v___x_6259_ == 0)
{
lean_object* v___x_6260_; 
lean_dec(v___y_6255_);
v___x_6260_ = lean_box(0);
return v___x_6260_;
}
else
{
lean_object* v___x_6261_; lean_object* v___x_6262_; 
lean_inc(v___y_6256_);
lean_inc(v___y_6254_);
v___x_6261_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6261_, 0, v___y_6255_);
lean_ctor_set(v___x_6261_, 1, v___y_6254_);
lean_ctor_set(v___x_6261_, 2, v___y_6256_);
v___x_6262_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6262_, 0, v___x_6261_);
return v___x_6262_;
}
}
v___jp_6263_:
{
lean_object* v___x_6265_; lean_object* v___x_6266_; lean_object* v___x_6267_; lean_object* v___x_6268_; lean_object* v___x_6269_; uint8_t v___x_6270_; 
v___x_6265_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__8, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__8_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__8);
v___x_6266_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__16, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__16_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__16);
v___x_6267_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__0);
v___x_6268_ = lean_int_mod(v___y_6264_, v___x_6267_);
v___x_6269_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___x_6270_ = lean_int_dec_eq(v___x_6268_, v___x_6269_);
lean_dec(v___x_6268_);
if (v___x_6270_ == 0)
{
v___y_6254_ = v___x_6265_;
v___y_6255_ = v___y_6264_;
v___y_6256_ = v___x_6266_;
v___y_6257_ = v___x_6270_;
goto v___jp_6253_;
}
else
{
lean_object* v___x_6271_; lean_object* v___x_6272_; uint8_t v___x_6273_; 
v___x_6271_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0);
v___x_6272_ = lean_int_mod(v___y_6264_, v___x_6271_);
v___x_6273_ = lean_int_dec_eq(v___x_6272_, v___x_6269_);
lean_dec(v___x_6272_);
if (v___x_6273_ == 0)
{
v___y_6254_ = v___x_6265_;
v___y_6255_ = v___y_6264_;
v___y_6256_ = v___x_6266_;
v___y_6257_ = v___x_6270_;
goto v___jp_6253_;
}
else
{
lean_object* v___x_6274_; lean_object* v___x_6275_; uint8_t v___x_6276_; 
v___x_6274_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__1, &l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__1_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__1);
v___x_6275_ = lean_int_mod(v___y_6264_, v___x_6274_);
v___x_6276_ = lean_int_dec_eq(v___x_6275_, v___x_6269_);
lean_dec(v___x_6275_);
v___y_6254_ = v___x_6265_;
v___y_6255_ = v___y_6264_;
v___y_6256_ = v___x_6266_;
v___y_6257_ = v___x_6276_;
goto v___jp_6253_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___boxed(lean_object* v_year_x3f_6279_, lean_object* v_x_6280_){
_start:
{
lean_object* v_res_6281_; 
v_res_6281_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0(v_year_x3f_6279_, v_x_6280_);
lean_dec(v_x_6280_);
return v_res_6281_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__1(lean_object* v_val_6282_, lean_object* v_x_6283_){
_start:
{
lean_inc_ref(v_val_6282_);
return v_val_6282_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__1___boxed(lean_object* v_val_6284_, lean_object* v_x_6285_){
_start:
{
lean_object* v_res_6286_; 
v_res_6286_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__1(v_val_6284_, v_x_6285_);
lean_dec_ref(v_val_6284_);
return v_res_6286_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__2(lean_object* v_h_6287_, lean_object* v_K_6288_, uint8_t v_marker_6289_){
_start:
{
if (lean_obj_tag(v_h_6287_) == 0)
{
if (lean_obj_tag(v_K_6288_) == 0)
{
return v_K_6288_;
}
else
{
if (v_marker_6289_ == 0)
{
lean_object* v_val_6290_; lean_object* v___x_6292_; uint8_t v_isShared_6293_; uint8_t v_isSharedCheck_6297_; 
v_val_6290_ = lean_ctor_get(v_K_6288_, 0);
v_isSharedCheck_6297_ = !lean_is_exclusive(v_K_6288_);
if (v_isSharedCheck_6297_ == 0)
{
v___x_6292_ = v_K_6288_;
v_isShared_6293_ = v_isSharedCheck_6297_;
goto v_resetjp_6291_;
}
else
{
lean_inc(v_val_6290_);
lean_dec(v_K_6288_);
v___x_6292_ = lean_box(0);
v_isShared_6293_ = v_isSharedCheck_6297_;
goto v_resetjp_6291_;
}
v_resetjp_6291_:
{
lean_object* v___x_6295_; 
if (v_isShared_6293_ == 0)
{
v___x_6295_ = v___x_6292_;
goto v_reusejp_6294_;
}
else
{
lean_object* v_reuseFailAlloc_6296_; 
v_reuseFailAlloc_6296_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6296_, 0, v_val_6290_);
v___x_6295_ = v_reuseFailAlloc_6296_;
goto v_reusejp_6294_;
}
v_reusejp_6294_:
{
return v___x_6295_;
}
}
}
else
{
lean_object* v_val_6298_; lean_object* v___x_6300_; uint8_t v_isShared_6301_; uint8_t v_isSharedCheck_6307_; 
v_val_6298_ = lean_ctor_get(v_K_6288_, 0);
v_isSharedCheck_6307_ = !lean_is_exclusive(v_K_6288_);
if (v_isSharedCheck_6307_ == 0)
{
v___x_6300_ = v_K_6288_;
v_isShared_6301_ = v_isSharedCheck_6307_;
goto v_resetjp_6299_;
}
else
{
lean_inc(v_val_6298_);
lean_dec(v_K_6288_);
v___x_6300_ = lean_box(0);
v_isShared_6301_ = v_isSharedCheck_6307_;
goto v_resetjp_6299_;
}
v_resetjp_6299_:
{
lean_object* v___x_6302_; lean_object* v___x_6303_; lean_object* v___x_6305_; 
v___x_6302_ = lean_obj_once(&l_Std_Time_classifyDayPeriod___closed__0, &l_Std_Time_classifyDayPeriod___closed__0_once, _init_l_Std_Time_classifyDayPeriod___closed__0);
v___x_6303_ = lean_int_add(v_val_6298_, v___x_6302_);
lean_dec(v_val_6298_);
if (v_isShared_6301_ == 0)
{
lean_ctor_set(v___x_6300_, 0, v___x_6303_);
v___x_6305_ = v___x_6300_;
goto v_reusejp_6304_;
}
else
{
lean_object* v_reuseFailAlloc_6306_; 
v_reuseFailAlloc_6306_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6306_, 0, v___x_6303_);
v___x_6305_ = v_reuseFailAlloc_6306_;
goto v_reusejp_6304_;
}
v_reusejp_6304_:
{
return v___x_6305_;
}
}
}
}
}
else
{
lean_object* v_val_6308_; lean_object* v___x_6310_; uint8_t v_isShared_6311_; uint8_t v_isSharedCheck_6316_; 
lean_dec(v_K_6288_);
v_val_6308_ = lean_ctor_get(v_h_6287_, 0);
v_isSharedCheck_6316_ = !lean_is_exclusive(v_h_6287_);
if (v_isSharedCheck_6316_ == 0)
{
v___x_6310_ = v_h_6287_;
v_isShared_6311_ = v_isSharedCheck_6316_;
goto v_resetjp_6309_;
}
else
{
lean_inc(v_val_6308_);
lean_dec(v_h_6287_);
v___x_6310_ = lean_box(0);
v_isShared_6311_ = v_isSharedCheck_6316_;
goto v_resetjp_6309_;
}
v_resetjp_6309_:
{
lean_object* v___x_6312_; lean_object* v___x_6314_; 
v___x_6312_ = l_Std_Time_HourMarker_toAbsolute(v_marker_6289_, v_val_6308_);
lean_dec(v_val_6308_);
if (v_isShared_6311_ == 0)
{
lean_ctor_set(v___x_6310_, 0, v___x_6312_);
v___x_6314_ = v___x_6310_;
goto v_reusejp_6313_;
}
else
{
lean_object* v_reuseFailAlloc_6315_; 
v_reuseFailAlloc_6315_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6315_, 0, v___x_6312_);
v___x_6314_ = v_reuseFailAlloc_6315_;
goto v_reusejp_6313_;
}
v_reusejp_6313_:
{
return v___x_6314_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__2___boxed(lean_object* v_h_6317_, lean_object* v_K_6318_, lean_object* v_marker_6319_){
_start:
{
uint8_t v_marker_boxed_6320_; lean_object* v_res_6321_; 
v_marker_boxed_6320_ = lean_unbox(v_marker_6319_);
v_res_6321_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__2(v_h_6317_, v_K_6318_, v_marker_boxed_6320_);
return v_res_6321_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__3(lean_object* v___y_6322_, lean_object* v_00___6323_){
_start:
{
uint8_t v___x_6324_; lean_object* v___x_6325_; 
v___x_6324_ = 1;
v___x_6325_ = l_Std_Time_TimeZone_Offset_toIsoString(v___y_6322_, v___x_6324_);
return v___x_6325_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__1(void){
_start:
{
lean_object* v___x_6328_; lean_object* v___x_6329_; 
v___x_6328_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___x_6329_ = lean_int_neg(v___x_6328_);
return v___x_6329_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__2(void){
_start:
{
lean_object* v___x_6330_; lean_object* v___x_6331_; 
v___x_6330_ = lean_unsigned_to_nat(1000000u);
v___x_6331_ = lean_nat_to_int(v___x_6330_);
return v___x_6331_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__3(void){
_start:
{
lean_object* v___x_6332_; lean_object* v___x_6333_; lean_object* v___x_6334_; 
v___x_6332_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__5, &l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__5_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___closed__5);
v___x_6333_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___x_6334_ = lean_int_add(v___x_6333_, v___x_6332_);
return v___x_6334_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__4(void){
_start:
{
lean_object* v___x_6335_; lean_object* v___x_6336_; lean_object* v___x_6337_; 
v___x_6335_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___x_6336_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__3, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__3_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__3);
v___x_6337_ = lean_int_sub(v___x_6336_, v___x_6335_);
return v___x_6337_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__5(void){
_start:
{
lean_object* v___x_6338_; lean_object* v___x_6339_; lean_object* v_range_6340_; 
v___x_6338_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_6339_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__4, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__4_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__4);
v_range_6340_ = lean_int_add(v___x_6339_, v___x_6338_);
return v_range_6340_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__6(void){
_start:
{
lean_object* v___x_6341_; lean_object* v___x_6342_; 
v___x_6341_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___x_6342_ = lean_int_sub(v___x_6341_, v___x_6341_);
return v___x_6342_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__7(void){
_start:
{
lean_object* v_range_6343_; lean_object* v___x_6344_; lean_object* v___x_6345_; 
v_range_6343_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__5, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__5_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__5);
v___x_6344_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__6, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__6_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__6);
v___x_6345_ = lean_int_emod(v___x_6344_, v_range_6343_);
return v___x_6345_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__8(void){
_start:
{
lean_object* v_range_6346_; lean_object* v___x_6347_; lean_object* v___x_6348_; 
v_range_6346_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__5, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__5_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__5);
v___x_6347_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__7, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__7_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__7);
v___x_6348_ = lean_int_add(v___x_6347_, v_range_6346_);
return v___x_6348_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__9(void){
_start:
{
lean_object* v_range_6349_; lean_object* v___x_6350_; lean_object* v___x_6351_; 
v_range_6349_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__5, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__5_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__5);
v___x_6350_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__8, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__8_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__8);
v___x_6351_ = lean_int_emod(v___x_6350_, v_range_6349_);
return v___x_6351_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__10(void){
_start:
{
lean_object* v___x_6352_; lean_object* v___x_6353_; lean_object* v___x_6354_; 
v___x_6352_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___x_6353_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__9, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__9_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__9);
v___x_6354_ = lean_int_add(v___x_6353_, v___x_6352_);
return v___x_6354_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__11(void){
_start:
{
lean_object* v___x_6355_; lean_object* v___x_6356_; 
v___x_6355_ = lean_unsigned_to_nat(24u);
v___x_6356_ = lean_nat_to_int(v___x_6355_);
return v___x_6356_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__12(void){
_start:
{
lean_object* v___x_6357_; lean_object* v___x_6358_; 
v___x_6357_ = lean_unsigned_to_nat(52u);
v___x_6358_ = lean_nat_to_int(v___x_6357_);
return v___x_6358_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__13(void){
_start:
{
lean_object* v___x_6359_; lean_object* v___x_6360_; lean_object* v___x_6361_; 
v___x_6359_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__12, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__12_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__12);
v___x_6360_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_6361_ = lean_int_add(v___x_6360_, v___x_6359_);
return v___x_6361_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__14(void){
_start:
{
lean_object* v___x_6362_; lean_object* v___x_6363_; lean_object* v___x_6364_; 
v___x_6362_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_6363_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__13, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__13_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__13);
v___x_6364_ = lean_int_sub(v___x_6363_, v___x_6362_);
return v___x_6364_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__15(void){
_start:
{
lean_object* v___x_6365_; lean_object* v___x_6366_; lean_object* v_range_6367_; 
v___x_6365_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_6366_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__14, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__14_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__14);
v_range_6367_ = lean_int_add(v___x_6366_, v___x_6365_);
return v_range_6367_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__16(void){
_start:
{
lean_object* v_range_6368_; lean_object* v___x_6369_; lean_object* v___x_6370_; 
v_range_6368_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__15, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__15_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__15);
v___x_6369_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__4, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__4_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__4);
v___x_6370_ = lean_int_emod(v___x_6369_, v_range_6368_);
return v___x_6370_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__17(void){
_start:
{
lean_object* v_range_6371_; lean_object* v___x_6372_; lean_object* v___x_6373_; 
v_range_6371_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__15, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__15_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__15);
v___x_6372_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__16, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__16_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__16);
v___x_6373_ = lean_int_add(v___x_6372_, v_range_6371_);
return v___x_6373_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__18(void){
_start:
{
lean_object* v_range_6374_; lean_object* v___x_6375_; lean_object* v___x_6376_; 
v_range_6374_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__15, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__15_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__15);
v___x_6375_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__17, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__17_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__17);
v___x_6376_ = lean_int_emod(v___x_6375_, v_range_6374_);
return v___x_6376_;
}
}
static lean_object* _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__19(void){
_start:
{
lean_object* v___x_6377_; lean_object* v___x_6378_; lean_object* v___x_6379_; 
v___x_6377_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_6378_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__18, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__18_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__18);
v___x_6379_ = lean_int_add(v___x_6378_, v___x_6377_);
return v___x_6379_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build(lean_object* v_builder_6380_, lean_object* v_aw_6381_, lean_object* v_dateformat_6382_){
_start:
{
lean_object* v___y_6384_; lean_object* v___y_6385_; lean_object* v___y_6424_; lean_object* v___y_6425_; lean_object* v___y_6428_; lean_object* v___y_6429_; lean_object* v___y_6430_; lean_object* v_G_6441_; lean_object* v_y_6442_; lean_object* v_u_6443_; lean_object* v_Y_6444_; lean_object* v_D_6445_; lean_object* v_M_6446_; lean_object* v_L_6447_; lean_object* v_d_6448_; lean_object* v_w_6449_; lean_object* v_E_6450_; lean_object* v_e_6451_; lean_object* v_c_6452_; lean_object* v_a_6453_; lean_object* v_b_6454_; lean_object* v_B_6455_; lean_object* v_h_6456_; lean_object* v_K_6457_; lean_object* v_k_6458_; lean_object* v_H_6459_; lean_object* v_m_6460_; lean_object* v_s_6461_; lean_object* v_S_6462_; lean_object* v_A_6463_; lean_object* v_n_6464_; lean_object* v_N_6465_; lean_object* v_V_6466_; lean_object* v_z_6467_; lean_object* v_zabbrev_6468_; lean_object* v_v_6469_; lean_object* v_O_6470_; lean_object* v_X_6471_; lean_object* v_x_6472_; lean_object* v_Z_6473_; lean_object* v___y_6475_; lean_object* v___y_6476_; lean_object* v___y_6477_; lean_object* v___y_6478_; lean_object* v___y_6479_; lean_object* v___y_6480_; lean_object* v___y_6489_; lean_object* v___y_6490_; lean_object* v___y_6491_; lean_object* v___y_6492_; lean_object* v___y_6493_; uint8_t v___y_6498_; lean_object* v___y_6499_; lean_object* v___y_6500_; lean_object* v___y_6501_; lean_object* v___y_6502_; uint8_t v___y_6507_; lean_object* v___y_6508_; lean_object* v___y_6509_; lean_object* v___y_6510_; uint8_t v___y_6514_; lean_object* v___y_6515_; lean_object* v___y_6516_; lean_object* v___y_6517_; lean_object* v___y_6518_; uint8_t v___y_6526_; lean_object* v___y_6527_; lean_object* v___y_6528_; lean_object* v___y_6529_; lean_object* v___y_6530_; lean_object* v___y_6531_; uint8_t v___y_6536_; lean_object* v___y_6537_; lean_object* v___y_6538_; lean_object* v___y_6539_; lean_object* v___y_6540_; lean_object* v___y_6541_; lean_object* v___y_6542_; lean_object* v___y_6544_; uint8_t v___y_6545_; lean_object* v___y_6546_; lean_object* v___y_6547_; lean_object* v___y_6548_; lean_object* v___y_6549_; lean_object* v___y_6550_; uint8_t v___y_6562_; lean_object* v___y_6563_; lean_object* v___y_6564_; lean_object* v___y_6565_; lean_object* v___y_6566_; lean_object* v___y_6567_; lean_object* v___y_6568_; lean_object* v___y_6569_; lean_object* v___y_6570_; lean_object* v___y_6583_; uint8_t v___y_6584_; lean_object* v___y_6585_; lean_object* v___y_6586_; lean_object* v___y_6587_; lean_object* v___y_6588_; lean_object* v___y_6589_; lean_object* v___y_6590_; lean_object* v___y_6591_; lean_object* v___y_6592_; uint8_t v___y_6607_; lean_object* v___y_6608_; lean_object* v___y_6609_; uint8_t v___y_6631_; lean_object* v___y_6632_; lean_object* v___y_6633_; lean_object* v___y_6634_; uint8_t v___y_6635_; uint8_t v___y_6642_; lean_object* v___y_6643_; lean_object* v___y_6644_; lean_object* v___y_6645_; lean_object* v___y_6646_; lean_object* v___y_6647_; uint8_t v___y_6664_; lean_object* v___y_6665_; lean_object* v___y_6666_; lean_object* v___y_6667_; lean_object* v___y_6668_; uint8_t v___y_6671_; lean_object* v___y_6672_; lean_object* v___y_6673_; lean_object* v___y_6674_; lean_object* v___y_6675_; uint8_t v___y_6678_; lean_object* v___y_6679_; lean_object* v___y_6680_; lean_object* v___y_6681_; uint8_t v___y_6694_; lean_object* v___y_6695_; lean_object* v___y_6696_; lean_object* v___y_6697_; uint8_t v___y_6698_; lean_object* v___y_6704_; uint8_t v___y_6705_; lean_object* v___y_6706_; lean_object* v___y_6707_; lean_object* v___y_6708_; uint8_t v___y_6709_; lean_object* v___y_6716_; uint8_t v___y_6717_; lean_object* v___y_6718_; lean_object* v___y_6719_; lean_object* v___y_6720_; uint8_t v___y_6732_; lean_object* v___y_6733_; lean_object* v___y_6734_; lean_object* v___y_6735_; lean_object* v___y_6736_; uint8_t v___y_6742_; lean_object* v___y_6743_; lean_object* v___y_6744_; lean_object* v___y_6745_; uint8_t v___y_6749_; lean_object* v___y_6750_; lean_object* v___y_6751_; lean_object* v___y_6754_; lean_object* v_val_6755_; lean_object* v___y_6756_; lean_object* v___y_6759_; uint8_t v___y_6760_; lean_object* v___y_6761_; lean_object* v___y_6784_; lean_object* v___y_6785_; lean_object* v___y_6786_; lean_object* v___y_6811_; lean_object* v___y_6812_; lean_object* v___y_6813_; lean_object* v___y_6818_; lean_object* v_val_6828_; 
v_G_6441_ = lean_ctor_get(v_builder_6380_, 0);
lean_inc(v_G_6441_);
v_y_6442_ = lean_ctor_get(v_builder_6380_, 1);
lean_inc(v_y_6442_);
v_u_6443_ = lean_ctor_get(v_builder_6380_, 2);
lean_inc(v_u_6443_);
v_Y_6444_ = lean_ctor_get(v_builder_6380_, 3);
lean_inc(v_Y_6444_);
v_D_6445_ = lean_ctor_get(v_builder_6380_, 4);
lean_inc(v_D_6445_);
v_M_6446_ = lean_ctor_get(v_builder_6380_, 5);
lean_inc(v_M_6446_);
v_L_6447_ = lean_ctor_get(v_builder_6380_, 6);
lean_inc(v_L_6447_);
v_d_6448_ = lean_ctor_get(v_builder_6380_, 7);
lean_inc(v_d_6448_);
v_w_6449_ = lean_ctor_get(v_builder_6380_, 10);
lean_inc(v_w_6449_);
v_E_6450_ = lean_ctor_get(v_builder_6380_, 12);
lean_inc(v_E_6450_);
v_e_6451_ = lean_ctor_get(v_builder_6380_, 13);
lean_inc(v_e_6451_);
v_c_6452_ = lean_ctor_get(v_builder_6380_, 14);
lean_inc(v_c_6452_);
v_a_6453_ = lean_ctor_get(v_builder_6380_, 16);
lean_inc(v_a_6453_);
v_b_6454_ = lean_ctor_get(v_builder_6380_, 17);
lean_inc(v_b_6454_);
v_B_6455_ = lean_ctor_get(v_builder_6380_, 18);
lean_inc(v_B_6455_);
v_h_6456_ = lean_ctor_get(v_builder_6380_, 19);
lean_inc(v_h_6456_);
v_K_6457_ = lean_ctor_get(v_builder_6380_, 20);
lean_inc(v_K_6457_);
v_k_6458_ = lean_ctor_get(v_builder_6380_, 21);
lean_inc(v_k_6458_);
v_H_6459_ = lean_ctor_get(v_builder_6380_, 22);
lean_inc(v_H_6459_);
v_m_6460_ = lean_ctor_get(v_builder_6380_, 23);
lean_inc(v_m_6460_);
v_s_6461_ = lean_ctor_get(v_builder_6380_, 24);
lean_inc(v_s_6461_);
v_S_6462_ = lean_ctor_get(v_builder_6380_, 25);
lean_inc(v_S_6462_);
v_A_6463_ = lean_ctor_get(v_builder_6380_, 26);
lean_inc(v_A_6463_);
v_n_6464_ = lean_ctor_get(v_builder_6380_, 27);
lean_inc(v_n_6464_);
v_N_6465_ = lean_ctor_get(v_builder_6380_, 28);
lean_inc(v_N_6465_);
v_V_6466_ = lean_ctor_get(v_builder_6380_, 29);
lean_inc(v_V_6466_);
v_z_6467_ = lean_ctor_get(v_builder_6380_, 30);
lean_inc(v_z_6467_);
v_zabbrev_6468_ = lean_ctor_get(v_builder_6380_, 31);
lean_inc(v_zabbrev_6468_);
v_v_6469_ = lean_ctor_get(v_builder_6380_, 32);
lean_inc(v_v_6469_);
v_O_6470_ = lean_ctor_get(v_builder_6380_, 33);
lean_inc(v_O_6470_);
v_X_6471_ = lean_ctor_get(v_builder_6380_, 34);
lean_inc(v_X_6471_);
v_x_6472_ = lean_ctor_get(v_builder_6380_, 35);
lean_inc(v_x_6472_);
v_Z_6473_ = lean_ctor_get(v_builder_6380_, 36);
lean_inc(v_Z_6473_);
lean_dec_ref(v_builder_6380_);
if (lean_obj_tag(v_O_6470_) == 0)
{
if (lean_obj_tag(v_X_6471_) == 0)
{
if (lean_obj_tag(v_x_6472_) == 0)
{
if (lean_obj_tag(v_Z_6473_) == 0)
{
if (lean_obj_tag(v_V_6466_) == 0)
{
if (lean_obj_tag(v_v_6469_) == 0)
{
if (lean_obj_tag(v_z_6467_) == 0)
{
if (lean_obj_tag(v_zabbrev_6468_) == 0)
{
goto v___jp_6825_;
}
else
{
lean_object* v_val_6831_; 
v_val_6831_ = lean_ctor_get(v_zabbrev_6468_, 0);
lean_inc(v_val_6831_);
v_val_6828_ = v_val_6831_;
goto v___jp_6827_;
}
}
else
{
lean_object* v_val_6832_; 
v_val_6832_ = lean_ctor_get(v_z_6467_, 0);
lean_inc(v_val_6832_);
v_val_6828_ = v_val_6832_;
goto v___jp_6827_;
}
}
else
{
lean_object* v_val_6833_; 
v_val_6833_ = lean_ctor_get(v_v_6469_, 0);
lean_inc(v_val_6833_);
v_val_6828_ = v_val_6833_;
goto v___jp_6827_;
}
}
else
{
lean_object* v_val_6834_; 
v_val_6834_ = lean_ctor_get(v_V_6466_, 0);
lean_inc(v_val_6834_);
v_val_6828_ = v_val_6834_;
goto v___jp_6827_;
}
}
else
{
lean_object* v_val_6835_; 
v_val_6835_ = lean_ctor_get(v_Z_6473_, 0);
lean_inc(v_val_6835_);
lean_dec_ref_known(v_Z_6473_, 1);
v___y_6818_ = v_val_6835_;
goto v___jp_6817_;
}
}
else
{
lean_object* v_val_6836_; 
lean_dec(v_Z_6473_);
v_val_6836_ = lean_ctor_get(v_x_6472_, 0);
lean_inc(v_val_6836_);
lean_dec_ref_known(v_x_6472_, 1);
v___y_6818_ = v_val_6836_;
goto v___jp_6817_;
}
}
else
{
lean_object* v_val_6837_; 
lean_dec(v_Z_6473_);
lean_dec(v_x_6472_);
v_val_6837_ = lean_ctor_get(v_X_6471_, 0);
lean_inc(v_val_6837_);
lean_dec_ref_known(v_X_6471_, 1);
v___y_6818_ = v_val_6837_;
goto v___jp_6817_;
}
}
else
{
lean_object* v_val_6838_; 
lean_dec(v_Z_6473_);
lean_dec(v_x_6472_);
lean_dec(v_X_6471_);
v_val_6838_ = lean_ctor_get(v_O_6470_, 0);
lean_inc(v_val_6838_);
lean_dec_ref_known(v_O_6470_, 1);
v___y_6818_ = v_val_6838_;
goto v___jp_6817_;
}
v___jp_6383_:
{
if (lean_obj_tag(v___y_6384_) == 0)
{
lean_object* v___x_6386_; 
lean_dec_ref(v___y_6385_);
v___x_6386_ = lean_box(0);
return v___x_6386_;
}
else
{
lean_object* v_val_6387_; lean_object* v___x_6389_; uint8_t v_isShared_6390_; uint8_t v_isSharedCheck_6422_; 
v_val_6387_ = lean_ctor_get(v___y_6384_, 0);
v_isSharedCheck_6422_ = !lean_is_exclusive(v___y_6384_);
if (v_isSharedCheck_6422_ == 0)
{
v___x_6389_ = v___y_6384_;
v_isShared_6390_ = v_isSharedCheck_6422_;
goto v_resetjp_6388_;
}
else
{
lean_inc(v_val_6387_);
lean_dec(v___y_6384_);
v___x_6389_ = lean_box(0);
v_isShared_6390_ = v_isSharedCheck_6422_;
goto v_resetjp_6388_;
}
v_resetjp_6388_:
{
lean_object* v_offset_6391_; lean_object* v_name_6392_; lean_object* v_abbreviation_6393_; uint8_t v_isDST_6394_; uint8_t v___x_6395_; uint8_t v___x_6396_; lean_object* v_ltt_6397_; lean_object* v___x_6398_; lean_object* v___x_6399_; lean_object* v___x_6400_; lean_object* v_wt_6401_; lean_object* v_ltt_6402_; lean_object* v_tz_6403_; lean_object* v_offset_6404_; lean_object* v_second_6405_; lean_object* v_nano_6406_; lean_object* v___f_6407_; lean_object* v___x_6408_; lean_object* v___x_6409_; lean_object* v___x_6410_; lean_object* v___x_6411_; lean_object* v___x_6412_; lean_object* v_nanos_6413_; lean_object* v___x_6414_; lean_object* v_nanos_6415_; lean_object* v___x_6416_; lean_object* v___x_6417_; lean_object* v___x_6418_; lean_object* v___x_6420_; 
v_offset_6391_ = lean_ctor_get(v___y_6385_, 0);
lean_inc(v_offset_6391_);
v_name_6392_ = lean_ctor_get(v___y_6385_, 1);
lean_inc_ref(v_name_6392_);
v_abbreviation_6393_ = lean_ctor_get(v___y_6385_, 2);
lean_inc_ref(v_abbreviation_6393_);
v_isDST_6394_ = lean_ctor_get_uint8(v___y_6385_, sizeof(void*)*3);
lean_dec_ref(v___y_6385_);
v___x_6395_ = 0;
v___x_6396_ = 1;
v_ltt_6397_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_ltt_6397_, 0, v_offset_6391_);
lean_ctor_set(v_ltt_6397_, 1, v_abbreviation_6393_);
lean_ctor_set(v_ltt_6397_, 2, v_name_6392_);
lean_ctor_set_uint8(v_ltt_6397_, sizeof(void*)*3, v_isDST_6394_);
lean_ctor_set_uint8(v_ltt_6397_, sizeof(void*)*3 + 1, v___x_6395_);
lean_ctor_set_uint8(v_ltt_6397_, sizeof(void*)*3 + 2, v___x_6396_);
v___x_6398_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__0));
v___x_6399_ = lean_box(0);
v___x_6400_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6400_, 0, v_ltt_6397_);
lean_ctor_set(v___x_6400_, 1, v___x_6398_);
lean_ctor_set(v___x_6400_, 2, v___x_6399_);
lean_inc(v_val_6387_);
v_wt_6401_ = l_Std_Time_PlainDateTime_toWallTime(v_val_6387_);
lean_inc_ref(v___x_6400_);
v_ltt_6402_ = l_Std_Time_TimeZone_ZoneRules_findLocalTimeTypeForWallTime(v___x_6400_, v_wt_6401_);
v_tz_6403_ = l_Std_Time_TimeZone_LocalTimeType_getTimeZone(v_ltt_6402_);
lean_dec_ref(v_ltt_6402_);
v_offset_6404_ = lean_ctor_get(v_tz_6403_, 0);
v_second_6405_ = lean_ctor_get(v_wt_6401_, 0);
lean_inc(v_second_6405_);
v_nano_6406_ = lean_ctor_get(v_wt_6401_, 1);
lean_inc(v_nano_6406_);
lean_dec_ref(v_wt_6401_);
v___f_6407_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__1___boxed), 2, 1);
lean_closure_set(v___f_6407_, 0, v_val_6387_);
v___x_6408_ = lean_mk_thunk(v___f_6407_);
v___x_6409_ = lean_int_neg(v_offset_6404_);
v___x_6410_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__1, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__1_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__1);
v___x_6411_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__3, &l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__3_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__3);
v___x_6412_ = lean_int_mul(v_second_6405_, v___x_6411_);
lean_dec(v_second_6405_);
v_nanos_6413_ = lean_int_add(v___x_6412_, v_nano_6406_);
lean_dec(v_nano_6406_);
lean_dec(v___x_6412_);
v___x_6414_ = lean_int_mul(v___x_6409_, v___x_6411_);
lean_dec(v___x_6409_);
v_nanos_6415_ = lean_int_add(v___x_6414_, v___x_6410_);
lean_dec(v___x_6414_);
v___x_6416_ = lean_int_add(v_nanos_6413_, v_nanos_6415_);
lean_dec(v_nanos_6415_);
lean_dec(v_nanos_6413_);
v___x_6417_ = l_Std_Time_Duration_ofNanoseconds(v___x_6416_);
lean_dec(v___x_6416_);
v___x_6418_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_6418_, 0, v___x_6408_);
lean_ctor_set(v___x_6418_, 1, v___x_6417_);
lean_ctor_set(v___x_6418_, 2, v___x_6400_);
lean_ctor_set(v___x_6418_, 3, v_tz_6403_);
if (v_isShared_6390_ == 0)
{
lean_ctor_set(v___x_6389_, 0, v___x_6418_);
v___x_6420_ = v___x_6389_;
goto v_reusejp_6419_;
}
else
{
lean_object* v_reuseFailAlloc_6421_; 
v_reuseFailAlloc_6421_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6421_, 0, v___x_6418_);
v___x_6420_ = v_reuseFailAlloc_6421_;
goto v_reusejp_6419_;
}
v_reusejp_6419_:
{
return v___x_6420_;
}
}
}
}
v___jp_6423_:
{
if (lean_obj_tag(v_aw_6381_) == 0)
{
lean_object* v_a_6426_; 
lean_dec_ref(v___y_6424_);
v_a_6426_ = lean_ctor_get(v_aw_6381_, 0);
lean_inc_ref(v_a_6426_);
lean_dec_ref_known(v_aw_6381_, 1);
v___y_6384_ = v___y_6425_;
v___y_6385_ = v_a_6426_;
goto v___jp_6383_;
}
else
{
v___y_6384_ = v___y_6425_;
v___y_6385_ = v___y_6424_;
goto v___jp_6383_;
}
}
v___jp_6427_:
{
if (lean_obj_tag(v___y_6429_) == 0)
{
lean_object* v___x_6431_; 
lean_dec_ref(v___y_6430_);
v___x_6431_ = lean_box(0);
v___y_6424_ = v___y_6428_;
v___y_6425_ = v___x_6431_;
goto v___jp_6423_;
}
else
{
lean_object* v_val_6432_; lean_object* v___x_6434_; uint8_t v_isShared_6435_; uint8_t v_isSharedCheck_6440_; 
v_val_6432_ = lean_ctor_get(v___y_6429_, 0);
v_isSharedCheck_6440_ = !lean_is_exclusive(v___y_6429_);
if (v_isSharedCheck_6440_ == 0)
{
v___x_6434_ = v___y_6429_;
v_isShared_6435_ = v_isSharedCheck_6440_;
goto v_resetjp_6433_;
}
else
{
lean_inc(v_val_6432_);
lean_dec(v___y_6429_);
v___x_6434_ = lean_box(0);
v_isShared_6435_ = v_isSharedCheck_6440_;
goto v_resetjp_6433_;
}
v_resetjp_6433_:
{
lean_object* v___x_6436_; lean_object* v___x_6438_; 
v___x_6436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6436_, 0, v_val_6432_);
lean_ctor_set(v___x_6436_, 1, v___y_6430_);
if (v_isShared_6435_ == 0)
{
lean_ctor_set(v___x_6434_, 0, v___x_6436_);
v___x_6438_ = v___x_6434_;
goto v_reusejp_6437_;
}
else
{
lean_object* v_reuseFailAlloc_6439_; 
v_reuseFailAlloc_6439_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6439_, 0, v___x_6436_);
v___x_6438_ = v_reuseFailAlloc_6439_;
goto v_reusejp_6437_;
}
v_reusejp_6437_:
{
v___y_6424_ = v___y_6428_;
v___y_6425_ = v___x_6438_;
goto v___jp_6423_;
}
}
}
}
v___jp_6474_:
{
if (lean_obj_tag(v_N_6465_) == 0)
{
if (lean_obj_tag(v_A_6463_) == 0)
{
lean_object* v___x_6481_; 
v___x_6481_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_6481_, 0, v___y_6476_);
lean_ctor_set(v___x_6481_, 1, v___y_6475_);
lean_ctor_set(v___x_6481_, 2, v___y_6477_);
lean_ctor_set(v___x_6481_, 3, v___y_6480_);
v___y_6428_ = v___y_6479_;
v___y_6429_ = v___y_6478_;
v___y_6430_ = v___x_6481_;
goto v___jp_6427_;
}
else
{
lean_object* v_val_6482_; lean_object* v___x_6483_; lean_object* v___x_6484_; lean_object* v___x_6485_; 
lean_dec(v___y_6480_);
lean_dec(v___y_6477_);
lean_dec(v___y_6476_);
lean_dec(v___y_6475_);
v_val_6482_ = lean_ctor_get(v_A_6463_, 0);
lean_inc(v_val_6482_);
lean_dec_ref_known(v_A_6463_, 1);
v___x_6483_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__2, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__2_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__2);
v___x_6484_ = lean_int_mul(v_val_6482_, v___x_6483_);
lean_dec(v_val_6482_);
v___x_6485_ = l_Std_Time_PlainTime_ofNanoseconds(v___x_6484_);
lean_dec(v___x_6484_);
v___y_6428_ = v___y_6479_;
v___y_6429_ = v___y_6478_;
v___y_6430_ = v___x_6485_;
goto v___jp_6427_;
}
}
else
{
lean_object* v_val_6486_; lean_object* v___x_6487_; 
lean_dec(v___y_6480_);
lean_dec(v___y_6477_);
lean_dec(v___y_6476_);
lean_dec(v___y_6475_);
lean_dec(v_A_6463_);
v_val_6486_ = lean_ctor_get(v_N_6465_, 0);
lean_inc(v_val_6486_);
lean_dec_ref_known(v_N_6465_, 1);
v___x_6487_ = l_Std_Time_PlainTime_ofNanoseconds(v_val_6486_);
lean_dec(v_val_6486_);
v___y_6428_ = v___y_6479_;
v___y_6429_ = v___y_6478_;
v___y_6430_ = v___x_6487_;
goto v___jp_6427_;
}
}
v___jp_6488_:
{
if (lean_obj_tag(v_n_6464_) == 0)
{
if (lean_obj_tag(v_S_6462_) == 0)
{
lean_object* v___x_6494_; 
v___x_6494_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___y_6475_ = v___y_6489_;
v___y_6476_ = v___y_6490_;
v___y_6477_ = v___y_6493_;
v___y_6478_ = v___y_6492_;
v___y_6479_ = v___y_6491_;
v___y_6480_ = v___x_6494_;
goto v___jp_6474_;
}
else
{
lean_object* v_val_6495_; 
v_val_6495_ = lean_ctor_get(v_S_6462_, 0);
lean_inc(v_val_6495_);
lean_dec_ref_known(v_S_6462_, 1);
v___y_6475_ = v___y_6489_;
v___y_6476_ = v___y_6490_;
v___y_6477_ = v___y_6493_;
v___y_6478_ = v___y_6492_;
v___y_6479_ = v___y_6491_;
v___y_6480_ = v_val_6495_;
goto v___jp_6474_;
}
}
else
{
lean_object* v_val_6496_; 
lean_dec(v_S_6462_);
v_val_6496_ = lean_ctor_get(v_n_6464_, 0);
lean_inc(v_val_6496_);
lean_dec_ref_known(v_n_6464_, 1);
v___y_6475_ = v___y_6489_;
v___y_6476_ = v___y_6490_;
v___y_6477_ = v___y_6493_;
v___y_6478_ = v___y_6492_;
v___y_6479_ = v___y_6491_;
v___y_6480_ = v_val_6496_;
goto v___jp_6474_;
}
}
v___jp_6497_:
{
if (lean_obj_tag(v_s_6461_) == 0)
{
lean_object* v___x_6503_; lean_object* v___x_6504_; 
v___x_6503_ = lean_unsigned_to_nat(0u);
v___x_6504_ = l_Std_Time_Second_instOfNatOrdinal(v___y_6498_, v___x_6503_);
v___y_6489_ = v___y_6502_;
v___y_6490_ = v___y_6499_;
v___y_6491_ = v___y_6501_;
v___y_6492_ = v___y_6500_;
v___y_6493_ = v___x_6504_;
goto v___jp_6488_;
}
else
{
lean_object* v_val_6505_; 
v_val_6505_ = lean_ctor_get(v_s_6461_, 0);
lean_inc(v_val_6505_);
lean_dec_ref_known(v_s_6461_, 1);
v___y_6489_ = v___y_6502_;
v___y_6490_ = v___y_6499_;
v___y_6491_ = v___y_6501_;
v___y_6492_ = v___y_6500_;
v___y_6493_ = v_val_6505_;
goto v___jp_6488_;
}
}
v___jp_6506_:
{
if (lean_obj_tag(v_m_6460_) == 0)
{
lean_object* v___x_6511_; 
v___x_6511_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__10, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__10_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__10);
v___y_6498_ = v___y_6507_;
v___y_6499_ = v___y_6510_;
v___y_6500_ = v___y_6509_;
v___y_6501_ = v___y_6508_;
v___y_6502_ = v___x_6511_;
goto v___jp_6497_;
}
else
{
lean_object* v_val_6512_; 
v_val_6512_ = lean_ctor_get(v_m_6460_, 0);
lean_inc(v_val_6512_);
lean_dec_ref_known(v_m_6460_, 1);
v___y_6498_ = v___y_6507_;
v___y_6499_ = v___y_6510_;
v___y_6500_ = v___y_6509_;
v___y_6501_ = v___y_6508_;
v___y_6502_ = v_val_6512_;
goto v___jp_6497_;
}
}
v___jp_6513_:
{
if (lean_obj_tag(v___y_6518_) == 0)
{
uint8_t v___x_6519_; lean_object* v___x_6520_; lean_object* v___x_6521_; 
v___x_6519_ = 0;
v___x_6520_ = lean_box(v___x_6519_);
v___x_6521_ = lean_apply_1(v___y_6515_, v___x_6520_);
if (lean_obj_tag(v___x_6521_) == 0)
{
lean_object* v___x_6522_; 
v___x_6522_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___y_6507_ = v___y_6514_;
v___y_6508_ = v___y_6517_;
v___y_6509_ = v___y_6516_;
v___y_6510_ = v___x_6522_;
goto v___jp_6506_;
}
else
{
lean_object* v_val_6523_; 
v_val_6523_ = lean_ctor_get(v___x_6521_, 0);
lean_inc(v_val_6523_);
lean_dec_ref_known(v___x_6521_, 1);
v___y_6507_ = v___y_6514_;
v___y_6508_ = v___y_6517_;
v___y_6509_ = v___y_6516_;
v___y_6510_ = v_val_6523_;
goto v___jp_6506_;
}
}
else
{
lean_object* v_val_6524_; 
lean_dec_ref(v___y_6515_);
v_val_6524_ = lean_ctor_get(v___y_6518_, 0);
lean_inc(v_val_6524_);
lean_dec_ref_known(v___y_6518_, 1);
v___y_6507_ = v___y_6514_;
v___y_6508_ = v___y_6517_;
v___y_6509_ = v___y_6516_;
v___y_6510_ = v_val_6524_;
goto v___jp_6506_;
}
}
v___jp_6525_:
{
if (lean_obj_tag(v___y_6530_) == 0)
{
v___y_6514_ = v___y_6526_;
v___y_6515_ = v___y_6527_;
v___y_6516_ = v___y_6529_;
v___y_6517_ = v___y_6528_;
v___y_6518_ = v___y_6531_;
goto v___jp_6513_;
}
else
{
lean_object* v_val_6532_; lean_object* v___x_6533_; 
v_val_6532_ = lean_ctor_get(v___y_6530_, 0);
lean_inc(v_val_6532_);
lean_dec_ref_known(v___y_6530_, 1);
lean_inc_ref(v___y_6527_);
v___x_6533_ = lean_apply_1(v___y_6527_, v_val_6532_);
if (lean_obj_tag(v___x_6533_) == 0)
{
v___y_6514_ = v___y_6526_;
v___y_6515_ = v___y_6527_;
v___y_6516_ = v___y_6529_;
v___y_6517_ = v___y_6528_;
v___y_6518_ = v___y_6531_;
goto v___jp_6513_;
}
else
{
lean_object* v_val_6534_; 
lean_dec(v___y_6531_);
lean_dec_ref(v___y_6527_);
v_val_6534_ = lean_ctor_get(v___x_6533_, 0);
lean_inc(v_val_6534_);
lean_dec_ref_known(v___x_6533_, 1);
v___y_6507_ = v___y_6526_;
v___y_6508_ = v___y_6528_;
v___y_6509_ = v___y_6529_;
v___y_6510_ = v_val_6534_;
goto v___jp_6506_;
}
}
}
v___jp_6535_:
{
if (lean_obj_tag(v___y_6540_) == 0)
{
v___y_6526_ = v___y_6536_;
v___y_6527_ = v___y_6537_;
v___y_6528_ = v___y_6539_;
v___y_6529_ = v___y_6538_;
v___y_6530_ = v___y_6541_;
v___y_6531_ = v___y_6542_;
goto v___jp_6525_;
}
else
{
lean_dec(v___y_6542_);
v___y_6526_ = v___y_6536_;
v___y_6527_ = v___y_6537_;
v___y_6528_ = v___y_6539_;
v___y_6529_ = v___y_6538_;
v___y_6530_ = v___y_6541_;
v___y_6531_ = v___y_6540_;
goto v___jp_6525_;
}
}
v___jp_6543_:
{
if (lean_obj_tag(v___y_6544_) == 0)
{
v___y_6536_ = v___y_6545_;
v___y_6537_ = v___y_6546_;
v___y_6538_ = v___y_6547_;
v___y_6539_ = v___y_6548_;
v___y_6540_ = v___y_6549_;
v___y_6541_ = v___y_6550_;
v___y_6542_ = v___y_6544_;
goto v___jp_6535_;
}
else
{
lean_object* v_val_6551_; lean_object* v___x_6553_; uint8_t v_isShared_6554_; uint8_t v_isSharedCheck_6560_; 
v_val_6551_ = lean_ctor_get(v___y_6544_, 0);
v_isSharedCheck_6560_ = !lean_is_exclusive(v___y_6544_);
if (v_isSharedCheck_6560_ == 0)
{
v___x_6553_ = v___y_6544_;
v_isShared_6554_ = v_isSharedCheck_6560_;
goto v_resetjp_6552_;
}
else
{
lean_inc(v_val_6551_);
lean_dec(v___y_6544_);
v___x_6553_ = lean_box(0);
v_isShared_6554_ = v_isSharedCheck_6560_;
goto v_resetjp_6552_;
}
v_resetjp_6552_:
{
lean_object* v___x_6555_; lean_object* v___x_6556_; lean_object* v___x_6558_; 
v___x_6555_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__11, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__11_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__11);
v___x_6556_ = lean_int_emod(v_val_6551_, v___x_6555_);
lean_dec(v_val_6551_);
if (v_isShared_6554_ == 0)
{
lean_ctor_set(v___x_6553_, 0, v___x_6556_);
v___x_6558_ = v___x_6553_;
goto v_reusejp_6557_;
}
else
{
lean_object* v_reuseFailAlloc_6559_; 
v_reuseFailAlloc_6559_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6559_, 0, v___x_6556_);
v___x_6558_ = v_reuseFailAlloc_6559_;
goto v_reusejp_6557_;
}
v_reusejp_6557_:
{
v___y_6536_ = v___y_6545_;
v___y_6537_ = v___y_6546_;
v___y_6538_ = v___y_6547_;
v___y_6539_ = v___y_6548_;
v___y_6540_ = v___y_6549_;
v___y_6541_ = v___y_6550_;
v___y_6542_ = v___x_6558_;
goto v___jp_6535_;
}
}
}
}
v___jp_6561_:
{
if (lean_obj_tag(v___y_6564_) == 0)
{
lean_dec(v___y_6570_);
v___y_6544_ = v___y_6563_;
v___y_6545_ = v___y_6562_;
v___y_6546_ = v___y_6566_;
v___y_6547_ = v___y_6568_;
v___y_6548_ = v___y_6567_;
v___y_6549_ = v___y_6569_;
v___y_6550_ = v___y_6565_;
goto v___jp_6543_;
}
else
{
lean_object* v_val_6571_; lean_object* v___x_6573_; uint8_t v_isShared_6574_; uint8_t v_isSharedCheck_6581_; 
lean_dec(v___y_6565_);
v_val_6571_ = lean_ctor_get(v___y_6564_, 0);
v_isSharedCheck_6581_ = !lean_is_exclusive(v___y_6564_);
if (v_isSharedCheck_6581_ == 0)
{
v___x_6573_ = v___y_6564_;
v_isShared_6574_ = v_isSharedCheck_6581_;
goto v_resetjp_6572_;
}
else
{
lean_inc(v_val_6571_);
lean_dec(v___y_6564_);
v___x_6573_ = lean_box(0);
v_isShared_6574_ = v_isSharedCheck_6581_;
goto v_resetjp_6572_;
}
v_resetjp_6572_:
{
uint8_t v___x_6575_; uint8_t v___x_6576_; lean_object* v___x_6577_; lean_object* v___x_6579_; 
v___x_6575_ = lean_unbox(v_val_6571_);
lean_dec(v_val_6571_);
v___x_6576_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_markerOfExtendedDayPeriod(v___y_6570_, v___x_6575_);
lean_dec(v___y_6570_);
v___x_6577_ = lean_box(v___x_6576_);
if (v_isShared_6574_ == 0)
{
lean_ctor_set(v___x_6573_, 0, v___x_6577_);
v___x_6579_ = v___x_6573_;
goto v_reusejp_6578_;
}
else
{
lean_object* v_reuseFailAlloc_6580_; 
v_reuseFailAlloc_6580_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6580_, 0, v___x_6577_);
v___x_6579_ = v_reuseFailAlloc_6580_;
goto v_reusejp_6578_;
}
v_reusejp_6578_:
{
v___y_6544_ = v___y_6563_;
v___y_6545_ = v___y_6562_;
v___y_6546_ = v___y_6566_;
v___y_6547_ = v___y_6568_;
v___y_6548_ = v___y_6567_;
v___y_6549_ = v___y_6569_;
v___y_6550_ = v___x_6579_;
goto v___jp_6543_;
}
}
}
}
v___jp_6582_:
{
if (lean_obj_tag(v___y_6587_) == 0)
{
if (lean_obj_tag(v___y_6585_) == 0)
{
if (lean_obj_tag(v___y_6592_) == 0)
{
lean_object* v___x_6593_; 
v___x_6593_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___y_6562_ = v___y_6584_;
v___y_6563_ = v___y_6583_;
v___y_6564_ = v___y_6586_;
v___y_6565_ = v___y_6587_;
v___y_6566_ = v___y_6588_;
v___y_6567_ = v___y_6590_;
v___y_6568_ = v___y_6589_;
v___y_6569_ = v___y_6591_;
v___y_6570_ = v___x_6593_;
goto v___jp_6561_;
}
else
{
lean_object* v_val_6594_; 
v_val_6594_ = lean_ctor_get(v___y_6592_, 0);
lean_inc(v_val_6594_);
lean_dec_ref_known(v___y_6592_, 1);
v___y_6562_ = v___y_6584_;
v___y_6563_ = v___y_6583_;
v___y_6564_ = v___y_6586_;
v___y_6565_ = v___y_6587_;
v___y_6566_ = v___y_6588_;
v___y_6567_ = v___y_6590_;
v___y_6568_ = v___y_6589_;
v___y_6569_ = v___y_6591_;
v___y_6570_ = v_val_6594_;
goto v___jp_6561_;
}
}
else
{
lean_object* v_val_6595_; lean_object* v___x_6597_; uint8_t v_isShared_6598_; uint8_t v_isSharedCheck_6605_; 
lean_dec(v___y_6592_);
lean_dec(v___y_6586_);
v_val_6595_ = lean_ctor_get(v___y_6585_, 0);
v_isSharedCheck_6605_ = !lean_is_exclusive(v___y_6585_);
if (v_isSharedCheck_6605_ == 0)
{
v___x_6597_ = v___y_6585_;
v_isShared_6598_ = v_isSharedCheck_6605_;
goto v_resetjp_6596_;
}
else
{
lean_inc(v_val_6595_);
lean_dec(v___y_6585_);
v___x_6597_ = lean_box(0);
v_isShared_6598_ = v_isSharedCheck_6605_;
goto v_resetjp_6596_;
}
v_resetjp_6596_:
{
uint8_t v___x_6599_; uint8_t v___x_6600_; lean_object* v___x_6601_; lean_object* v___x_6603_; 
v___x_6599_ = lean_unbox(v_val_6595_);
lean_dec(v_val_6595_);
v___x_6600_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_markerOfDayPeriod(v___x_6599_);
v___x_6601_ = lean_box(v___x_6600_);
if (v_isShared_6598_ == 0)
{
lean_ctor_set(v___x_6597_, 0, v___x_6601_);
v___x_6603_ = v___x_6597_;
goto v_reusejp_6602_;
}
else
{
lean_object* v_reuseFailAlloc_6604_; 
v_reuseFailAlloc_6604_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6604_, 0, v___x_6601_);
v___x_6603_ = v_reuseFailAlloc_6604_;
goto v_reusejp_6602_;
}
v_reusejp_6602_:
{
v___y_6544_ = v___y_6583_;
v___y_6545_ = v___y_6584_;
v___y_6546_ = v___y_6588_;
v___y_6547_ = v___y_6589_;
v___y_6548_ = v___y_6590_;
v___y_6549_ = v___y_6591_;
v___y_6550_ = v___x_6603_;
goto v___jp_6543_;
}
}
}
}
else
{
lean_dec(v___y_6592_);
lean_dec(v___y_6586_);
lean_dec(v___y_6585_);
v___y_6544_ = v___y_6583_;
v___y_6545_ = v___y_6584_;
v___y_6546_ = v___y_6588_;
v___y_6547_ = v___y_6589_;
v___y_6548_ = v___y_6590_;
v___y_6549_ = v___y_6591_;
v___y_6550_ = v___y_6587_;
goto v___jp_6543_;
}
}
v___jp_6606_:
{
lean_object* v_ofHalfDay_6610_; 
lean_inc(v_K_6457_);
lean_inc(v_h_6456_);
v_ofHalfDay_6610_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__2___boxed), 3, 2);
lean_closure_set(v_ofHalfDay_6610_, 0, v_h_6456_);
lean_closure_set(v_ofHalfDay_6610_, 1, v_K_6457_);
if (lean_obj_tag(v_h_6456_) == 0)
{
if (lean_obj_tag(v_K_6457_) == 0)
{
lean_object* v___x_6611_; 
v___x_6611_ = lean_box(0);
v___y_6583_ = v_k_6458_;
v___y_6584_ = v___y_6607_;
v___y_6585_ = v_b_6454_;
v___y_6586_ = v_B_6455_;
v___y_6587_ = v_a_6453_;
v___y_6588_ = v_ofHalfDay_6610_;
v___y_6589_ = v___y_6609_;
v___y_6590_ = v___y_6608_;
v___y_6591_ = v_H_6459_;
v___y_6592_ = v___x_6611_;
goto v___jp_6582_;
}
else
{
lean_object* v_val_6612_; lean_object* v___x_6614_; uint8_t v_isShared_6615_; uint8_t v_isSharedCheck_6619_; 
v_val_6612_ = lean_ctor_get(v_K_6457_, 0);
v_isSharedCheck_6619_ = !lean_is_exclusive(v_K_6457_);
if (v_isSharedCheck_6619_ == 0)
{
v___x_6614_ = v_K_6457_;
v_isShared_6615_ = v_isSharedCheck_6619_;
goto v_resetjp_6613_;
}
else
{
lean_inc(v_val_6612_);
lean_dec(v_K_6457_);
v___x_6614_ = lean_box(0);
v_isShared_6615_ = v_isSharedCheck_6619_;
goto v_resetjp_6613_;
}
v_resetjp_6613_:
{
lean_object* v___x_6617_; 
if (v_isShared_6615_ == 0)
{
v___x_6617_ = v___x_6614_;
goto v_reusejp_6616_;
}
else
{
lean_object* v_reuseFailAlloc_6618_; 
v_reuseFailAlloc_6618_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6618_, 0, v_val_6612_);
v___x_6617_ = v_reuseFailAlloc_6618_;
goto v_reusejp_6616_;
}
v_reusejp_6616_:
{
v___y_6583_ = v_k_6458_;
v___y_6584_ = v___y_6607_;
v___y_6585_ = v_b_6454_;
v___y_6586_ = v_B_6455_;
v___y_6587_ = v_a_6453_;
v___y_6588_ = v_ofHalfDay_6610_;
v___y_6589_ = v___y_6609_;
v___y_6590_ = v___y_6608_;
v___y_6591_ = v_H_6459_;
v___y_6592_ = v___x_6617_;
goto v___jp_6582_;
}
}
}
}
else
{
lean_object* v_val_6620_; lean_object* v___x_6622_; uint8_t v_isShared_6623_; uint8_t v_isSharedCheck_6629_; 
lean_dec(v_K_6457_);
v_val_6620_ = lean_ctor_get(v_h_6456_, 0);
v_isSharedCheck_6629_ = !lean_is_exclusive(v_h_6456_);
if (v_isSharedCheck_6629_ == 0)
{
v___x_6622_ = v_h_6456_;
v_isShared_6623_ = v_isSharedCheck_6629_;
goto v_resetjp_6621_;
}
else
{
lean_inc(v_val_6620_);
lean_dec(v_h_6456_);
v___x_6622_ = lean_box(0);
v_isShared_6623_ = v_isSharedCheck_6629_;
goto v_resetjp_6621_;
}
v_resetjp_6621_:
{
lean_object* v___x_6624_; lean_object* v___x_6625_; lean_object* v___x_6627_; 
v___x_6624_ = lean_obj_once(&l_Std_Time_classifyDayPeriod___closed__0, &l_Std_Time_classifyDayPeriod___closed__0_once, _init_l_Std_Time_classifyDayPeriod___closed__0);
v___x_6625_ = lean_int_emod(v_val_6620_, v___x_6624_);
lean_dec(v_val_6620_);
if (v_isShared_6623_ == 0)
{
lean_ctor_set(v___x_6622_, 0, v___x_6625_);
v___x_6627_ = v___x_6622_;
goto v_reusejp_6626_;
}
else
{
lean_object* v_reuseFailAlloc_6628_; 
v_reuseFailAlloc_6628_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6628_, 0, v___x_6625_);
v___x_6627_ = v_reuseFailAlloc_6628_;
goto v_reusejp_6626_;
}
v_reusejp_6626_:
{
v___y_6583_ = v_k_6458_;
v___y_6584_ = v___y_6607_;
v___y_6585_ = v_b_6454_;
v___y_6586_ = v_B_6455_;
v___y_6587_ = v_a_6453_;
v___y_6588_ = v_ofHalfDay_6610_;
v___y_6589_ = v___y_6609_;
v___y_6590_ = v___y_6608_;
v___y_6591_ = v_H_6459_;
v___y_6592_ = v___x_6627_;
goto v___jp_6582_;
}
}
}
}
v___jp_6630_:
{
lean_object* v_val_6636_; lean_object* v_fst_6637_; lean_object* v_snd_6638_; lean_object* v___x_6639_; lean_object* v___x_6640_; 
v_val_6636_ = l_Std_Time_ValidDate_ofOrdinal(v___y_6635_, v___y_6632_);
lean_dec(v___y_6632_);
v_fst_6637_ = lean_ctor_get(v_val_6636_, 0);
lean_inc(v_fst_6637_);
v_snd_6638_ = lean_ctor_get(v_val_6636_, 1);
lean_inc(v_snd_6638_);
lean_dec_ref(v_val_6636_);
v___x_6639_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6639_, 0, v___y_6634_);
lean_ctor_set(v___x_6639_, 1, v_fst_6637_);
lean_ctor_set(v___x_6639_, 2, v_snd_6638_);
v___x_6640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6640_, 0, v___x_6639_);
v___y_6607_ = v___y_6631_;
v___y_6608_ = v___y_6633_;
v___y_6609_ = v___x_6640_;
goto v___jp_6606_;
}
v___jp_6641_:
{
uint8_t v___x_6648_; 
v___x_6648_ = lean_int_dec_le(v___y_6644_, v___y_6643_);
if (v___x_6648_ == 0)
{
lean_object* v___x_6649_; 
lean_dec(v___y_6647_);
lean_dec(v___y_6646_);
lean_dec(v___y_6643_);
v___x_6649_ = lean_box(0);
v___y_6607_ = v___y_6642_;
v___y_6608_ = v___y_6645_;
v___y_6609_ = v___x_6649_;
goto v___jp_6606_;
}
else
{
lean_object* v___x_6650_; uint8_t v___x_6651_; 
v___x_6650_ = lean_nat_to_int(v___y_6647_);
v___x_6651_ = lean_int_dec_le(v___y_6643_, v___x_6650_);
lean_dec(v___x_6650_);
if (v___x_6651_ == 0)
{
lean_object* v___x_6652_; 
lean_dec(v___y_6646_);
lean_dec(v___y_6643_);
v___x_6652_ = lean_box(0);
v___y_6607_ = v___y_6642_;
v___y_6608_ = v___y_6645_;
v___y_6609_ = v___x_6652_;
goto v___jp_6606_;
}
else
{
lean_object* v___x_6653_; lean_object* v___x_6654_; lean_object* v___x_6655_; uint8_t v___x_6656_; 
v___x_6653_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__0);
v___x_6654_ = lean_int_mod(v___y_6646_, v___x_6653_);
v___x_6655_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___x_6656_ = lean_int_dec_eq(v___x_6654_, v___x_6655_);
lean_dec(v___x_6654_);
if (v___x_6656_ == 0)
{
v___y_6631_ = v___y_6642_;
v___y_6632_ = v___y_6643_;
v___y_6633_ = v___y_6645_;
v___y_6634_ = v___y_6646_;
v___y_6635_ = v___x_6656_;
goto v___jp_6630_;
}
else
{
lean_object* v___x_6657_; lean_object* v___x_6658_; uint8_t v___x_6659_; 
v___x_6657_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0);
v___x_6658_ = lean_int_mod(v___y_6646_, v___x_6657_);
v___x_6659_ = lean_int_dec_eq(v___x_6658_, v___x_6655_);
lean_dec(v___x_6658_);
if (v___x_6659_ == 0)
{
v___y_6631_ = v___y_6642_;
v___y_6632_ = v___y_6643_;
v___y_6633_ = v___y_6645_;
v___y_6634_ = v___y_6646_;
v___y_6635_ = v___x_6656_;
goto v___jp_6630_;
}
else
{
lean_object* v___x_6660_; lean_object* v___x_6661_; uint8_t v___x_6662_; 
v___x_6660_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__1, &l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__1_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__1);
v___x_6661_ = lean_int_mod(v___y_6646_, v___x_6660_);
v___x_6662_ = lean_int_dec_eq(v___x_6661_, v___x_6655_);
lean_dec(v___x_6661_);
v___y_6631_ = v___y_6642_;
v___y_6632_ = v___y_6643_;
v___y_6633_ = v___y_6645_;
v___y_6634_ = v___y_6646_;
v___y_6635_ = v___x_6662_;
goto v___jp_6630_;
}
}
}
}
}
v___jp_6663_:
{
lean_object* v___x_6669_; 
v___x_6669_ = lean_unsigned_to_nat(366u);
v___y_6642_ = v___y_6664_;
v___y_6643_ = v___y_6666_;
v___y_6644_ = v___y_6665_;
v___y_6645_ = v___y_6667_;
v___y_6646_ = v___y_6668_;
v___y_6647_ = v___x_6669_;
goto v___jp_6641_;
}
v___jp_6670_:
{
lean_object* v___x_6676_; 
v___x_6676_ = lean_unsigned_to_nat(365u);
v___y_6642_ = v___y_6671_;
v___y_6643_ = v___y_6673_;
v___y_6644_ = v___y_6672_;
v___y_6645_ = v___y_6674_;
v___y_6646_ = v___y_6675_;
v___y_6647_ = v___x_6676_;
goto v___jp_6641_;
}
v___jp_6677_:
{
lean_object* v___x_6682_; lean_object* v___x_6683_; lean_object* v___x_6684_; lean_object* v___x_6685_; uint8_t v___x_6686_; 
v___x_6682_ = lean_obj_once(&l_Std_Time_instReprFormatPart_repr___closed__4, &l_Std_Time_instReprFormatPart_repr___closed__4_once, _init_l_Std_Time_instReprFormatPart_repr___closed__4);
v___x_6683_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__0);
v___x_6684_ = lean_int_mod(v___y_6681_, v___x_6683_);
v___x_6685_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___x_6686_ = lean_int_dec_eq(v___x_6684_, v___x_6685_);
lean_dec(v___x_6684_);
if (v___x_6686_ == 0)
{
v___y_6671_ = v___y_6678_;
v___y_6672_ = v___x_6682_;
v___y_6673_ = v___y_6679_;
v___y_6674_ = v___y_6680_;
v___y_6675_ = v___y_6681_;
goto v___jp_6670_;
}
else
{
lean_object* v___x_6687_; lean_object* v___x_6688_; uint8_t v___x_6689_; 
v___x_6687_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0);
v___x_6688_ = lean_int_mod(v___y_6681_, v___x_6687_);
v___x_6689_ = lean_int_dec_eq(v___x_6688_, v___x_6685_);
lean_dec(v___x_6688_);
if (v___x_6689_ == 0)
{
v___y_6664_ = v___y_6678_;
v___y_6665_ = v___x_6682_;
v___y_6666_ = v___y_6679_;
v___y_6667_ = v___y_6680_;
v___y_6668_ = v___y_6681_;
goto v___jp_6663_;
}
else
{
lean_object* v___x_6690_; lean_object* v___x_6691_; uint8_t v___x_6692_; 
v___x_6690_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__1, &l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__1_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__1);
v___x_6691_ = lean_int_mod(v___y_6681_, v___x_6690_);
v___x_6692_ = lean_int_dec_eq(v___x_6691_, v___x_6685_);
lean_dec(v___x_6691_);
if (v___x_6692_ == 0)
{
v___y_6671_ = v___y_6678_;
v___y_6672_ = v___x_6682_;
v___y_6673_ = v___y_6679_;
v___y_6674_ = v___y_6680_;
v___y_6675_ = v___y_6681_;
goto v___jp_6670_;
}
else
{
v___y_6664_ = v___y_6678_;
v___y_6665_ = v___x_6682_;
v___y_6666_ = v___y_6679_;
v___y_6667_ = v___y_6680_;
v___y_6668_ = v___y_6681_;
goto v___jp_6663_;
}
}
}
}
v___jp_6693_:
{
if (lean_obj_tag(v___y_6696_) == 0)
{
lean_object* v___x_6699_; lean_object* v___x_6700_; 
v___x_6699_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__19, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__19_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__19);
v___x_6700_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_ofWeekDate(v_dateformat_6382_, v___y_6695_, v___x_6699_, v___y_6698_);
v___y_6607_ = v___y_6694_;
v___y_6608_ = v___y_6697_;
v___y_6609_ = v___x_6700_;
goto v___jp_6606_;
}
else
{
lean_object* v_val_6701_; lean_object* v___x_6702_; 
v_val_6701_ = lean_ctor_get(v___y_6696_, 0);
lean_inc(v_val_6701_);
lean_dec_ref_known(v___y_6696_, 1);
v___x_6702_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_ofWeekDate(v_dateformat_6382_, v___y_6695_, v_val_6701_, v___y_6698_);
lean_dec(v_val_6701_);
v___y_6607_ = v___y_6694_;
v___y_6608_ = v___y_6697_;
v___y_6609_ = v___x_6702_;
goto v___jp_6606_;
}
}
v___jp_6703_:
{
lean_object* v___x_6710_; uint8_t v___x_6711_; 
v___x_6710_ = l_Std_Time_Month_Ordinal_days(v___y_6709_, v___y_6706_);
v___x_6711_ = lean_int_dec_le(v___y_6704_, v___x_6710_);
lean_dec(v___x_6710_);
if (v___x_6711_ == 0)
{
lean_object* v___x_6712_; 
lean_dec(v___y_6708_);
lean_dec(v___y_6706_);
lean_dec(v___y_6704_);
v___x_6712_ = lean_box(0);
v___y_6607_ = v___y_6705_;
v___y_6608_ = v___y_6707_;
v___y_6609_ = v___x_6712_;
goto v___jp_6606_;
}
else
{
lean_object* v___x_6713_; lean_object* v___x_6714_; 
v___x_6713_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6713_, 0, v___y_6708_);
lean_ctor_set(v___x_6713_, 1, v___y_6706_);
lean_ctor_set(v___x_6713_, 2, v___y_6704_);
v___x_6714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6714_, 0, v___x_6713_);
v___y_6607_ = v___y_6705_;
v___y_6608_ = v___y_6707_;
v___y_6609_ = v___x_6714_;
goto v___jp_6606_;
}
}
v___jp_6715_:
{
lean_object* v___x_6721_; lean_object* v___x_6722_; lean_object* v___x_6723_; uint8_t v___x_6724_; 
v___x_6721_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__0);
v___x_6722_ = lean_int_mod(v___y_6720_, v___x_6721_);
v___x_6723_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___x_6724_ = lean_int_dec_eq(v___x_6722_, v___x_6723_);
lean_dec(v___x_6722_);
if (v___x_6724_ == 0)
{
v___y_6704_ = v___y_6716_;
v___y_6705_ = v___y_6717_;
v___y_6706_ = v___y_6718_;
v___y_6707_ = v___y_6719_;
v___y_6708_ = v___y_6720_;
v___y_6709_ = v___x_6724_;
goto v___jp_6703_;
}
else
{
lean_object* v___x_6725_; lean_object* v___x_6726_; uint8_t v___x_6727_; 
v___x_6725_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__0);
v___x_6726_ = lean_int_mod(v___y_6720_, v___x_6725_);
v___x_6727_ = lean_int_dec_eq(v___x_6726_, v___x_6723_);
lean_dec(v___x_6726_);
if (v___x_6727_ == 0)
{
v___y_6704_ = v___y_6716_;
v___y_6705_ = v___y_6717_;
v___y_6706_ = v___y_6718_;
v___y_6707_ = v___y_6719_;
v___y_6708_ = v___y_6720_;
v___y_6709_ = v___x_6724_;
goto v___jp_6703_;
}
else
{
lean_object* v___x_6728_; lean_object* v___x_6729_; uint8_t v___x_6730_; 
v___x_6728_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__1, &l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__1_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___closed__1);
v___x_6729_ = lean_int_mod(v___y_6720_, v___x_6728_);
v___x_6730_ = lean_int_dec_eq(v___x_6729_, v___x_6723_);
lean_dec(v___x_6729_);
v___y_6704_ = v___y_6716_;
v___y_6705_ = v___y_6717_;
v___y_6706_ = v___y_6718_;
v___y_6707_ = v___y_6719_;
v___y_6708_ = v___y_6720_;
v___y_6709_ = v___x_6730_;
goto v___jp_6703_;
}
}
}
v___jp_6731_:
{
if (lean_obj_tag(v___y_6733_) == 0)
{
if (lean_obj_tag(v_Y_6444_) == 0)
{
lean_object* v___x_6737_; 
v___x_6737_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___y_6716_ = v___y_6736_;
v___y_6717_ = v___y_6732_;
v___y_6718_ = v___y_6734_;
v___y_6719_ = v___y_6735_;
v___y_6720_ = v___x_6737_;
goto v___jp_6715_;
}
else
{
lean_object* v_val_6738_; lean_object* v___x_6739_; 
v_val_6738_ = lean_ctor_get(v_Y_6444_, 0);
lean_inc(v_val_6738_);
lean_dec_ref_known(v_Y_6444_, 1);
v___x_6739_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_ofWeekYearMonthDay(v_dateformat_6382_, v_val_6738_, v___y_6734_, v___y_6736_);
v___y_6607_ = v___y_6732_;
v___y_6608_ = v___y_6735_;
v___y_6609_ = v___x_6739_;
goto v___jp_6606_;
}
}
else
{
lean_object* v_val_6740_; 
lean_dec(v_Y_6444_);
v_val_6740_ = lean_ctor_get(v___y_6733_, 0);
lean_inc(v_val_6740_);
lean_dec_ref_known(v___y_6733_, 1);
v___y_6716_ = v___y_6736_;
v___y_6717_ = v___y_6732_;
v___y_6718_ = v___y_6734_;
v___y_6719_ = v___y_6735_;
v___y_6720_ = v_val_6740_;
goto v___jp_6715_;
}
}
v___jp_6741_:
{
if (lean_obj_tag(v_d_6448_) == 0)
{
lean_object* v___x_6746_; 
v___x_6746_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__16, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__16_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__16);
v___y_6732_ = v___y_6742_;
v___y_6733_ = v___y_6743_;
v___y_6734_ = v___y_6745_;
v___y_6735_ = v___y_6744_;
v___y_6736_ = v___x_6746_;
goto v___jp_6731_;
}
else
{
lean_object* v_val_6747_; 
v_val_6747_ = lean_ctor_get(v_d_6448_, 0);
lean_inc(v_val_6747_);
lean_dec_ref_known(v_d_6448_, 1);
v___y_6732_ = v___y_6742_;
v___y_6733_ = v___y_6743_;
v___y_6734_ = v___y_6745_;
v___y_6735_ = v___y_6744_;
v___y_6736_ = v_val_6747_;
goto v___jp_6731_;
}
}
v___jp_6748_:
{
lean_object* v___x_6752_; 
v___x_6752_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__8, &l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__8_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0___closed__8);
v___y_6742_ = v___y_6749_;
v___y_6743_ = v___y_6750_;
v___y_6744_ = v___y_6751_;
v___y_6745_ = v___x_6752_;
goto v___jp_6741_;
}
v___jp_6753_:
{
uint8_t v___x_6757_; 
v___x_6757_ = 1;
v___y_6742_ = v___x_6757_;
v___y_6743_ = v___y_6754_;
v___y_6744_ = v___y_6756_;
v___y_6745_ = v_val_6755_;
goto v___jp_6741_;
}
v___jp_6758_:
{
if (lean_obj_tag(v_M_6446_) == 0)
{
if (lean_obj_tag(v_L_6447_) == 0)
{
uint8_t v___x_6762_; 
v___x_6762_ = 1;
if (lean_obj_tag(v_d_6448_) == 0)
{
if (lean_obj_tag(v_D_6445_) == 0)
{
if (lean_obj_tag(v___y_6761_) == 0)
{
if (lean_obj_tag(v_Y_6444_) == 0)
{
lean_object* v___x_6763_; 
lean_dec(v_c_6452_);
lean_dec(v_e_6451_);
lean_dec(v_E_6450_);
lean_dec(v_w_6449_);
v___x_6763_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0(v_Y_6444_, v_Y_6444_);
v___y_6607_ = v___x_6762_;
v___y_6608_ = v___y_6759_;
v___y_6609_ = v___x_6763_;
goto v___jp_6606_;
}
else
{
if (lean_obj_tag(v_e_6451_) == 0)
{
if (lean_obj_tag(v_c_6452_) == 0)
{
if (lean_obj_tag(v_E_6450_) == 0)
{
lean_object* v_val_6764_; uint8_t v_firstDayOfWeek_6765_; 
v_val_6764_ = lean_ctor_get(v_Y_6444_, 0);
lean_inc(v_val_6764_);
lean_dec_ref_known(v_Y_6444_, 1);
v_firstDayOfWeek_6765_ = lean_ctor_get_uint8(v_dateformat_6382_, sizeof(void*)*2);
v___y_6694_ = v___x_6762_;
v___y_6695_ = v_val_6764_;
v___y_6696_ = v_w_6449_;
v___y_6697_ = v___y_6759_;
v___y_6698_ = v_firstDayOfWeek_6765_;
goto v___jp_6693_;
}
else
{
lean_object* v_val_6766_; lean_object* v_val_6767_; uint8_t v___x_6768_; 
v_val_6766_ = lean_ctor_get(v_Y_6444_, 0);
lean_inc(v_val_6766_);
lean_dec_ref_known(v_Y_6444_, 1);
v_val_6767_ = lean_ctor_get(v_E_6450_, 0);
lean_inc(v_val_6767_);
lean_dec_ref_known(v_E_6450_, 1);
v___x_6768_ = lean_unbox(v_val_6767_);
lean_dec(v_val_6767_);
v___y_6694_ = v___x_6762_;
v___y_6695_ = v_val_6766_;
v___y_6696_ = v_w_6449_;
v___y_6697_ = v___y_6759_;
v___y_6698_ = v___x_6768_;
goto v___jp_6693_;
}
}
else
{
lean_object* v_val_6769_; lean_object* v_val_6770_; uint8_t v___x_6771_; 
lean_dec(v_E_6450_);
v_val_6769_ = lean_ctor_get(v_Y_6444_, 0);
lean_inc(v_val_6769_);
lean_dec_ref_known(v_Y_6444_, 1);
v_val_6770_ = lean_ctor_get(v_c_6452_, 0);
lean_inc(v_val_6770_);
lean_dec_ref_known(v_c_6452_, 1);
v___x_6771_ = lean_unbox(v_val_6770_);
lean_dec(v_val_6770_);
v___y_6694_ = v___x_6762_;
v___y_6695_ = v_val_6769_;
v___y_6696_ = v_w_6449_;
v___y_6697_ = v___y_6759_;
v___y_6698_ = v___x_6771_;
goto v___jp_6693_;
}
}
else
{
lean_object* v_val_6772_; lean_object* v_val_6773_; uint8_t v___x_6774_; 
lean_dec(v_c_6452_);
lean_dec(v_E_6450_);
v_val_6772_ = lean_ctor_get(v_Y_6444_, 0);
lean_inc(v_val_6772_);
lean_dec_ref_known(v_Y_6444_, 1);
v_val_6773_ = lean_ctor_get(v_e_6451_, 0);
lean_inc(v_val_6773_);
lean_dec_ref_known(v_e_6451_, 1);
v___x_6774_ = lean_unbox(v_val_6773_);
lean_dec(v_val_6773_);
v___y_6694_ = v___x_6762_;
v___y_6695_ = v_val_6772_;
v___y_6696_ = v_w_6449_;
v___y_6697_ = v___y_6759_;
v___y_6698_ = v___x_6774_;
goto v___jp_6693_;
}
}
}
else
{
lean_object* v___x_6775_; 
lean_dec(v_c_6452_);
lean_dec(v_e_6451_);
lean_dec(v_E_6450_);
lean_dec(v_w_6449_);
v___x_6775_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__0(v___y_6761_, v_Y_6444_);
lean_dec(v_Y_6444_);
v___y_6607_ = v___x_6762_;
v___y_6608_ = v___y_6759_;
v___y_6609_ = v___x_6775_;
goto v___jp_6606_;
}
}
else
{
lean_object* v_val_6776_; 
lean_dec(v_c_6452_);
lean_dec(v_e_6451_);
lean_dec(v_E_6450_);
lean_dec(v_w_6449_);
lean_dec(v_Y_6444_);
v_val_6776_ = lean_ctor_get(v_D_6445_, 0);
lean_inc(v_val_6776_);
lean_dec_ref_known(v_D_6445_, 1);
if (lean_obj_tag(v___y_6761_) == 0)
{
lean_object* v_snd_6777_; lean_object* v___x_6778_; 
v_snd_6777_ = lean_ctor_get(v_val_6776_, 1);
lean_inc(v_snd_6777_);
lean_dec(v_val_6776_);
v___x_6778_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0, &l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_pad___closed__0);
v___y_6678_ = v___x_6762_;
v___y_6679_ = v_snd_6777_;
v___y_6680_ = v___y_6759_;
v___y_6681_ = v___x_6778_;
goto v___jp_6677_;
}
else
{
lean_object* v_snd_6779_; lean_object* v_val_6780_; 
v_snd_6779_ = lean_ctor_get(v_val_6776_, 1);
lean_inc(v_snd_6779_);
lean_dec(v_val_6776_);
v_val_6780_ = lean_ctor_get(v___y_6761_, 0);
lean_inc(v_val_6780_);
lean_dec_ref_known(v___y_6761_, 1);
v___y_6678_ = v___x_6762_;
v___y_6679_ = v_snd_6779_;
v___y_6680_ = v___y_6759_;
v___y_6681_ = v_val_6780_;
goto v___jp_6677_;
}
}
}
else
{
lean_dec(v_c_6452_);
lean_dec(v_e_6451_);
lean_dec(v_E_6450_);
lean_dec(v_w_6449_);
lean_dec(v_D_6445_);
v___y_6749_ = v___x_6762_;
v___y_6750_ = v___y_6761_;
v___y_6751_ = v___y_6759_;
goto v___jp_6748_;
}
}
else
{
lean_object* v_val_6781_; 
lean_dec(v_c_6452_);
lean_dec(v_e_6451_);
lean_dec(v_E_6450_);
lean_dec(v_w_6449_);
lean_dec(v_D_6445_);
v_val_6781_ = lean_ctor_get(v_L_6447_, 0);
lean_inc(v_val_6781_);
lean_dec_ref_known(v_L_6447_, 1);
v___y_6754_ = v___y_6761_;
v_val_6755_ = v_val_6781_;
v___y_6756_ = v___y_6759_;
goto v___jp_6753_;
}
}
else
{
lean_object* v_val_6782_; 
lean_dec(v_c_6452_);
lean_dec(v_e_6451_);
lean_dec(v_E_6450_);
lean_dec(v_w_6449_);
lean_dec(v_L_6447_);
lean_dec(v_D_6445_);
v_val_6782_ = lean_ctor_get(v_M_6446_, 0);
lean_inc(v_val_6782_);
lean_dec_ref_known(v_M_6446_, 1);
v___y_6754_ = v___y_6761_;
v_val_6755_ = v_val_6782_;
v___y_6756_ = v___y_6759_;
goto v___jp_6753_;
}
}
v___jp_6783_:
{
uint8_t v___x_6787_; lean_object* v_tz_6788_; 
v___x_6787_ = 0;
v_tz_6788_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_tz_6788_, 0, v___y_6785_);
lean_ctor_set(v_tz_6788_, 1, v___y_6784_);
lean_ctor_set(v_tz_6788_, 2, v___y_6786_);
lean_ctor_set_uint8(v_tz_6788_, sizeof(void*)*3, v___x_6787_);
if (lean_obj_tag(v_u_6443_) == 0)
{
if (lean_obj_tag(v_y_6442_) == 0)
{
lean_dec(v_G_6441_);
v___y_6759_ = v_tz_6788_;
v___y_6760_ = v___x_6787_;
v___y_6761_ = v_y_6442_;
goto v___jp_6758_;
}
else
{
if (lean_obj_tag(v_G_6441_) == 0)
{
lean_object* v_val_6789_; lean_object* v___x_6791_; uint8_t v_isShared_6792_; uint8_t v_isSharedCheck_6798_; 
v_val_6789_ = lean_ctor_get(v_y_6442_, 0);
v_isSharedCheck_6798_ = !lean_is_exclusive(v_y_6442_);
if (v_isSharedCheck_6798_ == 0)
{
v___x_6791_ = v_y_6442_;
v_isShared_6792_ = v_isSharedCheck_6798_;
goto v_resetjp_6790_;
}
else
{
lean_inc(v_val_6789_);
lean_dec(v_y_6442_);
v___x_6791_ = lean_box(0);
v_isShared_6792_ = v_isSharedCheck_6798_;
goto v_resetjp_6790_;
}
v_resetjp_6790_:
{
uint8_t v___x_6793_; lean_object* v___x_6794_; lean_object* v___x_6796_; 
v___x_6793_ = 1;
v___x_6794_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_convertYearAndEra(v_val_6789_, v___x_6793_);
lean_dec(v_val_6789_);
if (v_isShared_6792_ == 0)
{
lean_ctor_set(v___x_6791_, 0, v___x_6794_);
v___x_6796_ = v___x_6791_;
goto v_reusejp_6795_;
}
else
{
lean_object* v_reuseFailAlloc_6797_; 
v_reuseFailAlloc_6797_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6797_, 0, v___x_6794_);
v___x_6796_ = v_reuseFailAlloc_6797_;
goto v_reusejp_6795_;
}
v_reusejp_6795_:
{
v___y_6759_ = v_tz_6788_;
v___y_6760_ = v___x_6787_;
v___y_6761_ = v___x_6796_;
goto v___jp_6758_;
}
}
}
else
{
lean_object* v_val_6799_; lean_object* v_val_6800_; lean_object* v___x_6802_; uint8_t v_isShared_6803_; uint8_t v_isSharedCheck_6809_; 
v_val_6799_ = lean_ctor_get(v_y_6442_, 0);
lean_inc(v_val_6799_);
lean_dec_ref_known(v_y_6442_, 1);
v_val_6800_ = lean_ctor_get(v_G_6441_, 0);
v_isSharedCheck_6809_ = !lean_is_exclusive(v_G_6441_);
if (v_isSharedCheck_6809_ == 0)
{
v___x_6802_ = v_G_6441_;
v_isShared_6803_ = v_isSharedCheck_6809_;
goto v_resetjp_6801_;
}
else
{
lean_inc(v_val_6800_);
lean_dec(v_G_6441_);
v___x_6802_ = lean_box(0);
v_isShared_6803_ = v_isSharedCheck_6809_;
goto v_resetjp_6801_;
}
v_resetjp_6801_:
{
uint8_t v___x_6804_; lean_object* v___x_6805_; lean_object* v___x_6807_; 
v___x_6804_ = lean_unbox(v_val_6800_);
lean_dec(v_val_6800_);
v___x_6805_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_convertYearAndEra(v_val_6799_, v___x_6804_);
lean_dec(v_val_6799_);
if (v_isShared_6803_ == 0)
{
lean_ctor_set(v___x_6802_, 0, v___x_6805_);
v___x_6807_ = v___x_6802_;
goto v_reusejp_6806_;
}
else
{
lean_object* v_reuseFailAlloc_6808_; 
v_reuseFailAlloc_6808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6808_, 0, v___x_6805_);
v___x_6807_ = v_reuseFailAlloc_6808_;
goto v_reusejp_6806_;
}
v_reusejp_6806_:
{
v___y_6759_ = v_tz_6788_;
v___y_6760_ = v___x_6787_;
v___y_6761_ = v___x_6807_;
goto v___jp_6758_;
}
}
}
}
}
else
{
lean_dec(v_y_6442_);
lean_dec(v_G_6441_);
v___y_6759_ = v_tz_6788_;
v___y_6760_ = v___x_6787_;
v___y_6761_ = v_u_6443_;
goto v___jp_6758_;
}
}
v___jp_6810_:
{
if (lean_obj_tag(v_zabbrev_6468_) == 0)
{
lean_object* v___x_6814_; lean_object* v___x_6815_; 
v___x_6814_ = lean_box(0);
v___x_6815_ = lean_apply_1(v___y_6811_, v___x_6814_);
v___y_6784_ = v___y_6813_;
v___y_6785_ = v___y_6812_;
v___y_6786_ = v___x_6815_;
goto v___jp_6783_;
}
else
{
lean_object* v_val_6816_; 
lean_dec_ref(v___y_6811_);
v_val_6816_ = lean_ctor_get(v_zabbrev_6468_, 0);
lean_inc(v_val_6816_);
lean_dec_ref_known(v_zabbrev_6468_, 1);
v___y_6784_ = v___y_6813_;
v___y_6785_ = v___y_6812_;
v___y_6786_ = v_val_6816_;
goto v___jp_6783_;
}
}
v___jp_6817_:
{
lean_object* v___f_6819_; 
lean_inc(v___y_6818_);
v___f_6819_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__3), 2, 1);
lean_closure_set(v___f_6819_, 0, v___y_6818_);
if (lean_obj_tag(v_V_6466_) == 0)
{
if (lean_obj_tag(v_v_6469_) == 0)
{
if (lean_obj_tag(v_z_6467_) == 0)
{
lean_object* v___x_6820_; lean_object* v___x_6821_; 
v___x_6820_ = lean_box(0);
lean_inc(v___y_6818_);
v___x_6821_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___lam__3(v___y_6818_, v___x_6820_);
v___y_6811_ = v___f_6819_;
v___y_6812_ = v___y_6818_;
v___y_6813_ = v___x_6821_;
goto v___jp_6810_;
}
else
{
lean_object* v_val_6822_; 
v_val_6822_ = lean_ctor_get(v_z_6467_, 0);
lean_inc(v_val_6822_);
lean_dec_ref_known(v_z_6467_, 1);
v___y_6811_ = v___f_6819_;
v___y_6812_ = v___y_6818_;
v___y_6813_ = v_val_6822_;
goto v___jp_6810_;
}
}
else
{
lean_object* v_val_6823_; 
lean_dec(v_z_6467_);
v_val_6823_ = lean_ctor_get(v_v_6469_, 0);
lean_inc(v_val_6823_);
lean_dec_ref_known(v_v_6469_, 1);
v___y_6811_ = v___f_6819_;
v___y_6812_ = v___y_6818_;
v___y_6813_ = v_val_6823_;
goto v___jp_6810_;
}
}
else
{
lean_object* v_val_6824_; 
lean_dec(v_v_6469_);
lean_dec(v_z_6467_);
v_val_6824_ = lean_ctor_get(v_V_6466_, 0);
lean_inc(v_val_6824_);
lean_dec_ref_known(v_V_6466_, 1);
v___y_6811_ = v___f_6819_;
v___y_6812_ = v___y_6818_;
v___y_6813_ = v_val_6824_;
goto v___jp_6810_;
}
}
v___jp_6825_:
{
lean_object* v___x_6826_; 
v___x_6826_ = l_Std_Time_TimeZone_Offset_zero;
v___y_6818_ = v___x_6826_;
goto v___jp_6817_;
}
v___jp_6827_:
{
lean_object* v___x_6829_; 
v___x_6829_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_offsetOfZoneId_x3f(v_val_6828_);
if (lean_obj_tag(v___x_6829_) == 0)
{
goto v___jp_6825_;
}
else
{
lean_object* v_val_6830_; 
v_val_6830_ = lean_ctor_get(v___x_6829_, 0);
lean_inc(v_val_6830_);
lean_dec_ref_known(v___x_6829_, 1);
v___y_6818_ = v_val_6830_;
goto v___jp_6817_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___boxed(lean_object* v_builder_6839_, lean_object* v_aw_6840_, lean_object* v_dateformat_6841_){
_start:
{
lean_object* v_res_6842_; 
v_res_6842_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build(v_builder_6839_, v_aw_6840_, v_dateformat_6841_);
lean_dec_ref(v_dateformat_6841_);
return v_res_6842_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_parseWithDate(lean_object* v_date_6843_, lean_object* v_config_6844_, lean_object* v_mod_6845_, lean_object* v_rest_6846_, lean_object* v_a_6847_){
_start:
{
if (lean_obj_tag(v_mod_6845_) == 0)
{
lean_object* v_val_6848_; lean_object* v___x_6849_; 
lean_dec(v_rest_6846_);
lean_dec_ref(v_config_6844_);
v_val_6848_ = lean_ctor_get(v_mod_6845_, 0);
lean_inc_ref(v_val_6848_);
lean_dec_ref_known(v_mod_6845_, 1);
v___x_6849_ = l_Std_Internal_Parsec_String_pstring(v_val_6848_, v_a_6847_);
if (lean_obj_tag(v___x_6849_) == 0)
{
lean_object* v_pos_6850_; lean_object* v___x_6852_; uint8_t v_isShared_6853_; uint8_t v_isSharedCheck_6857_; 
v_pos_6850_ = lean_ctor_get(v___x_6849_, 0);
v_isSharedCheck_6857_ = !lean_is_exclusive(v___x_6849_);
if (v_isSharedCheck_6857_ == 0)
{
lean_object* v_unused_6858_; 
v_unused_6858_ = lean_ctor_get(v___x_6849_, 1);
lean_dec(v_unused_6858_);
v___x_6852_ = v___x_6849_;
v_isShared_6853_ = v_isSharedCheck_6857_;
goto v_resetjp_6851_;
}
else
{
lean_inc(v_pos_6850_);
lean_dec(v___x_6849_);
v___x_6852_ = lean_box(0);
v_isShared_6853_ = v_isSharedCheck_6857_;
goto v_resetjp_6851_;
}
v_resetjp_6851_:
{
lean_object* v___x_6855_; 
if (v_isShared_6853_ == 0)
{
lean_ctor_set(v___x_6852_, 1, v_date_6843_);
v___x_6855_ = v___x_6852_;
goto v_reusejp_6854_;
}
else
{
lean_object* v_reuseFailAlloc_6856_; 
v_reuseFailAlloc_6856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6856_, 0, v_pos_6850_);
lean_ctor_set(v_reuseFailAlloc_6856_, 1, v_date_6843_);
v___x_6855_ = v_reuseFailAlloc_6856_;
goto v_reusejp_6854_;
}
v_reusejp_6854_:
{
return v___x_6855_;
}
}
}
else
{
lean_object* v_pos_6859_; lean_object* v_err_6860_; lean_object* v___x_6862_; uint8_t v_isShared_6863_; uint8_t v_isSharedCheck_6867_; 
lean_dec_ref(v_date_6843_);
v_pos_6859_ = lean_ctor_get(v___x_6849_, 0);
v_err_6860_ = lean_ctor_get(v___x_6849_, 1);
v_isSharedCheck_6867_ = !lean_is_exclusive(v___x_6849_);
if (v_isSharedCheck_6867_ == 0)
{
v___x_6862_ = v___x_6849_;
v_isShared_6863_ = v_isSharedCheck_6867_;
goto v_resetjp_6861_;
}
else
{
lean_inc(v_err_6860_);
lean_inc(v_pos_6859_);
lean_dec(v___x_6849_);
v___x_6862_ = lean_box(0);
v_isShared_6863_ = v_isSharedCheck_6867_;
goto v_resetjp_6861_;
}
v_resetjp_6861_:
{
lean_object* v___x_6865_; 
if (v_isShared_6863_ == 0)
{
v___x_6865_ = v___x_6862_;
goto v_reusejp_6864_;
}
else
{
lean_object* v_reuseFailAlloc_6866_; 
v_reuseFailAlloc_6866_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6866_, 0, v_pos_6859_);
lean_ctor_set(v_reuseFailAlloc_6866_, 1, v_err_6860_);
v___x_6865_ = v_reuseFailAlloc_6866_;
goto v_reusejp_6864_;
}
v_reusejp_6864_:
{
return v___x_6865_;
}
}
}
}
else
{
lean_object* v_modifier_6868_; lean_object* v___x_6869_; lean_object* v___x_6870_; 
v_modifier_6868_ = lean_ctor_get(v_mod_6845_, 0);
lean_inc_ref_n(v_modifier_6868_, 2);
lean_dec_ref_known(v_mod_6845_, 1);
v___x_6869_ = l___private_Std_Time_Format_Basic_0__Std_Time_reservedDigits(v_rest_6846_);
v___x_6870_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseWith(v_config_6844_, v___x_6869_, v_modifier_6868_, v_a_6847_);
if (lean_obj_tag(v___x_6870_) == 0)
{
lean_object* v_pos_6871_; lean_object* v_res_6872_; lean_object* v___x_6874_; uint8_t v_isShared_6875_; uint8_t v_isSharedCheck_6880_; 
v_pos_6871_ = lean_ctor_get(v___x_6870_, 0);
v_res_6872_ = lean_ctor_get(v___x_6870_, 1);
v_isSharedCheck_6880_ = !lean_is_exclusive(v___x_6870_);
if (v_isSharedCheck_6880_ == 0)
{
v___x_6874_ = v___x_6870_;
v_isShared_6875_ = v_isSharedCheck_6880_;
goto v_resetjp_6873_;
}
else
{
lean_inc(v_res_6872_);
lean_inc(v_pos_6871_);
lean_dec(v___x_6870_);
v___x_6874_ = lean_box(0);
v_isShared_6875_ = v_isSharedCheck_6880_;
goto v_resetjp_6873_;
}
v_resetjp_6873_:
{
lean_object* v___x_6876_; lean_object* v___x_6878_; 
v___x_6876_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_insert(v_date_6843_, v_modifier_6868_, v_res_6872_);
if (v_isShared_6875_ == 0)
{
lean_ctor_set(v___x_6874_, 1, v___x_6876_);
v___x_6878_ = v___x_6874_;
goto v_reusejp_6877_;
}
else
{
lean_object* v_reuseFailAlloc_6879_; 
v_reuseFailAlloc_6879_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6879_, 0, v_pos_6871_);
lean_ctor_set(v_reuseFailAlloc_6879_, 1, v___x_6876_);
v___x_6878_ = v_reuseFailAlloc_6879_;
goto v_reusejp_6877_;
}
v_reusejp_6877_:
{
return v___x_6878_;
}
}
}
else
{
lean_object* v_pos_6881_; lean_object* v_err_6882_; lean_object* v___x_6884_; uint8_t v_isShared_6885_; uint8_t v_isSharedCheck_6889_; 
lean_dec_ref(v_modifier_6868_);
lean_dec_ref(v_date_6843_);
v_pos_6881_ = lean_ctor_get(v___x_6870_, 0);
v_err_6882_ = lean_ctor_get(v___x_6870_, 1);
v_isSharedCheck_6889_ = !lean_is_exclusive(v___x_6870_);
if (v_isSharedCheck_6889_ == 0)
{
v___x_6884_ = v___x_6870_;
v_isShared_6885_ = v_isSharedCheck_6889_;
goto v_resetjp_6883_;
}
else
{
lean_inc(v_err_6882_);
lean_inc(v_pos_6881_);
lean_dec(v___x_6870_);
v___x_6884_ = lean_box(0);
v_isShared_6885_ = v_isSharedCheck_6889_;
goto v_resetjp_6883_;
}
v_resetjp_6883_:
{
lean_object* v___x_6887_; 
if (v_isShared_6885_ == 0)
{
v___x_6887_ = v___x_6884_;
goto v_reusejp_6886_;
}
else
{
lean_object* v_reuseFailAlloc_6888_; 
v_reuseFailAlloc_6888_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6888_, 0, v_pos_6881_);
lean_ctor_set(v_reuseFailAlloc_6888_, 1, v_err_6882_);
v___x_6887_ = v_reuseFailAlloc_6888_;
goto v_reusejp_6886_;
}
v_reusejp_6886_:
{
return v___x_6887_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_spec___redArg(lean_object* v_input_6890_, lean_object* v_config_6891_){
_start:
{
lean_object* v___x_6892_; lean_object* v___x_6893_; 
v___x_6892_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_specParser), 1, 0);
v___x_6893_ = l_Std_Internal_Parsec_String_Parser_run___redArg(v___x_6892_, v_input_6890_);
if (lean_obj_tag(v___x_6893_) == 0)
{
lean_object* v_a_6894_; lean_object* v___x_6896_; uint8_t v_isShared_6897_; uint8_t v_isSharedCheck_6901_; 
lean_dec_ref(v_config_6891_);
v_a_6894_ = lean_ctor_get(v___x_6893_, 0);
v_isSharedCheck_6901_ = !lean_is_exclusive(v___x_6893_);
if (v_isSharedCheck_6901_ == 0)
{
v___x_6896_ = v___x_6893_;
v_isShared_6897_ = v_isSharedCheck_6901_;
goto v_resetjp_6895_;
}
else
{
lean_inc(v_a_6894_);
lean_dec(v___x_6893_);
v___x_6896_ = lean_box(0);
v_isShared_6897_ = v_isSharedCheck_6901_;
goto v_resetjp_6895_;
}
v_resetjp_6895_:
{
lean_object* v___x_6899_; 
if (v_isShared_6897_ == 0)
{
v___x_6899_ = v___x_6896_;
goto v_reusejp_6898_;
}
else
{
lean_object* v_reuseFailAlloc_6900_; 
v_reuseFailAlloc_6900_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6900_, 0, v_a_6894_);
v___x_6899_ = v_reuseFailAlloc_6900_;
goto v_reusejp_6898_;
}
v_reusejp_6898_:
{
return v___x_6899_;
}
}
}
else
{
lean_object* v_a_6902_; lean_object* v___x_6904_; uint8_t v_isShared_6905_; uint8_t v_isSharedCheck_6910_; 
v_a_6902_ = lean_ctor_get(v___x_6893_, 0);
v_isSharedCheck_6910_ = !lean_is_exclusive(v___x_6893_);
if (v_isSharedCheck_6910_ == 0)
{
v___x_6904_ = v___x_6893_;
v_isShared_6905_ = v_isSharedCheck_6910_;
goto v_resetjp_6903_;
}
else
{
lean_inc(v_a_6902_);
lean_dec(v___x_6893_);
v___x_6904_ = lean_box(0);
v_isShared_6905_ = v_isSharedCheck_6910_;
goto v_resetjp_6903_;
}
v_resetjp_6903_:
{
lean_object* v___x_6906_; lean_object* v___x_6908_; 
v___x_6906_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6906_, 0, v_config_6891_);
lean_ctor_set(v___x_6906_, 1, v_a_6902_);
if (v_isShared_6905_ == 0)
{
lean_ctor_set(v___x_6904_, 0, v___x_6906_);
v___x_6908_ = v___x_6904_;
goto v_reusejp_6907_;
}
else
{
lean_object* v_reuseFailAlloc_6909_; 
v_reuseFailAlloc_6909_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6909_, 0, v___x_6906_);
v___x_6908_ = v_reuseFailAlloc_6909_;
goto v_reusejp_6907_;
}
v_reusejp_6907_:
{
return v___x_6908_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_spec(lean_object* v_tz_6911_, lean_object* v_input_6912_, lean_object* v_config_6913_){
_start:
{
lean_object* v___x_6914_; 
v___x_6914_ = l_Std_Time_GenericFormat_spec___redArg(v_input_6912_, v_config_6913_);
return v___x_6914_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_spec___boxed(lean_object* v_tz_6915_, lean_object* v_input_6916_, lean_object* v_config_6917_){
_start:
{
lean_object* v_res_6918_; 
v_res_6918_ = l_Std_Time_GenericFormat_spec(v_tz_6915_, v_input_6916_, v_config_6917_);
lean_dec(v_tz_6915_);
return v_res_6918_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_Time_GenericFormat_spec_x21_spec__0___redArg(lean_object* v_msg_6919_){
_start:
{
lean_object* v___x_6920_; lean_object* v___x_6921_; 
v___x_6920_ = lean_obj_once(&l_Std_Time_instInhabitedGenericFormat_default___closed__0, &l_Std_Time_instInhabitedGenericFormat_default___closed__0_once, _init_l_Std_Time_instInhabitedGenericFormat_default___closed__0);
v___x_6921_ = lean_panic_fn_borrowed(v___x_6920_, v_msg_6919_);
return v___x_6921_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_Time_GenericFormat_spec_x21_spec__0(lean_object* v_tz_6922_, lean_object* v_msg_6923_){
_start:
{
lean_object* v___x_6924_; 
v___x_6924_ = l_panic___at___00Std_Time_GenericFormat_spec_x21_spec__0___redArg(v_msg_6923_);
return v___x_6924_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_Time_GenericFormat_spec_x21_spec__0___boxed(lean_object* v_tz_6925_, lean_object* v_msg_6926_){
_start:
{
lean_object* v_res_6927_; 
v_res_6927_ = l_panic___at___00Std_Time_GenericFormat_spec_x21_spec__0(v_tz_6925_, v_msg_6926_);
lean_dec(v_tz_6925_);
return v_res_6927_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_spec_x21(lean_object* v_tz_6930_, lean_object* v_input_6931_, lean_object* v_config_6932_){
_start:
{
lean_object* v___x_6933_; lean_object* v___x_6934_; 
v___x_6933_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_specParser), 1, 0);
v___x_6934_ = l_Std_Internal_Parsec_String_Parser_run___redArg(v___x_6933_, v_input_6931_);
if (lean_obj_tag(v___x_6934_) == 0)
{
lean_object* v_a_6935_; lean_object* v___x_6936_; lean_object* v___x_6937_; lean_object* v___x_6938_; lean_object* v___x_6939_; lean_object* v___x_6940_; lean_object* v___x_6941_; 
lean_dec_ref(v_config_6932_);
v_a_6935_ = lean_ctor_get(v___x_6934_, 0);
lean_inc(v_a_6935_);
lean_dec_ref_known(v___x_6934_, 1);
v___x_6936_ = ((lean_object*)(l_Std_Time_GenericFormat_spec_x21___closed__0));
v___x_6937_ = ((lean_object*)(l_Std_Time_GenericFormat_spec_x21___closed__1));
v___x_6938_ = lean_unsigned_to_nat(935u);
v___x_6939_ = lean_unsigned_to_nat(18u);
v___x_6940_ = l_mkPanicMessageWithDecl(v___x_6936_, v___x_6937_, v___x_6938_, v___x_6939_, v_a_6935_);
lean_dec(v_a_6935_);
v___x_6941_ = l_panic___at___00Std_Time_GenericFormat_spec_x21_spec__0___redArg(v___x_6940_);
return v___x_6941_;
}
else
{
lean_object* v_a_6942_; lean_object* v___x_6943_; 
v_a_6942_ = lean_ctor_get(v___x_6934_, 0);
lean_inc(v_a_6942_);
lean_dec_ref_known(v___x_6934_, 1);
v___x_6943_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6943_, 0, v_config_6932_);
lean_ctor_set(v___x_6943_, 1, v_a_6942_);
return v___x_6943_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_spec_x21___boxed(lean_object* v_tz_6944_, lean_object* v_input_6945_, lean_object* v_config_6946_){
_start:
{
lean_object* v_res_6947_; 
v_res_6947_ = l_Std_Time_GenericFormat_spec_x21(v_tz_6944_, v_input_6945_, v_config_6946_);
lean_dec(v_tz_6944_);
return v_res_6947_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_parser_go(lean_object* v_config_6951_, lean_object* v_aw_6952_, lean_object* v_builder_6953_, lean_object* v_x_6954_, lean_object* v_a_6955_){
_start:
{
if (lean_obj_tag(v_x_6954_) == 0)
{
lean_object* v_dateformat_6956_; lean_object* v___x_6957_; 
v_dateformat_6956_ = lean_ctor_get(v_config_6951_, 0);
lean_inc_ref(v_dateformat_6956_);
lean_dec_ref(v_config_6951_);
v___x_6957_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build(v_builder_6953_, v_aw_6952_, v_dateformat_6956_);
lean_dec_ref(v_dateformat_6956_);
if (lean_obj_tag(v___x_6957_) == 0)
{
lean_object* v___x_6958_; lean_object* v___x_6959_; 
v___x_6958_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_parser_go___closed__1));
v___x_6959_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6959_, 0, v_a_6955_);
lean_ctor_set(v___x_6959_, 1, v___x_6958_);
return v___x_6959_;
}
else
{
lean_object* v_val_6960_; lean_object* v___x_6961_; 
v_val_6960_ = lean_ctor_get(v___x_6957_, 0);
lean_inc(v_val_6960_);
lean_dec_ref_known(v___x_6957_, 1);
v___x_6961_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6961_, 0, v_a_6955_);
lean_ctor_set(v___x_6961_, 1, v_val_6960_);
return v___x_6961_;
}
}
else
{
lean_object* v_head_6962_; lean_object* v_tail_6963_; lean_object* v___x_6964_; 
v_head_6962_ = lean_ctor_get(v_x_6954_, 0);
lean_inc(v_head_6962_);
v_tail_6963_ = lean_ctor_get(v_x_6954_, 1);
lean_inc_n(v_tail_6963_, 2);
lean_dec_ref_known(v_x_6954_, 2);
lean_inc_ref(v_config_6951_);
v___x_6964_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_parseWithDate(v_builder_6953_, v_config_6951_, v_head_6962_, v_tail_6963_, v_a_6955_);
if (lean_obj_tag(v___x_6964_) == 0)
{
lean_object* v_pos_6965_; lean_object* v_res_6966_; 
v_pos_6965_ = lean_ctor_get(v___x_6964_, 0);
lean_inc(v_pos_6965_);
v_res_6966_ = lean_ctor_get(v___x_6964_, 1);
lean_inc(v_res_6966_);
lean_dec_ref_known(v___x_6964_, 2);
v_builder_6953_ = v_res_6966_;
v_x_6954_ = v_tail_6963_;
v_a_6955_ = v_pos_6965_;
goto _start;
}
else
{
lean_object* v_pos_6968_; lean_object* v_err_6969_; lean_object* v___x_6971_; uint8_t v_isShared_6972_; uint8_t v_isSharedCheck_6976_; 
lean_dec(v_tail_6963_);
lean_dec(v_aw_6952_);
lean_dec_ref(v_config_6951_);
v_pos_6968_ = lean_ctor_get(v___x_6964_, 0);
v_err_6969_ = lean_ctor_get(v___x_6964_, 1);
v_isSharedCheck_6976_ = !lean_is_exclusive(v___x_6964_);
if (v_isSharedCheck_6976_ == 0)
{
v___x_6971_ = v___x_6964_;
v_isShared_6972_ = v_isSharedCheck_6976_;
goto v_resetjp_6970_;
}
else
{
lean_inc(v_err_6969_);
lean_inc(v_pos_6968_);
lean_dec(v___x_6964_);
v___x_6971_ = lean_box(0);
v_isShared_6972_ = v_isSharedCheck_6976_;
goto v_resetjp_6970_;
}
v_resetjp_6970_:
{
lean_object* v___x_6974_; 
if (v_isShared_6972_ == 0)
{
v___x_6974_ = v___x_6971_;
goto v_reusejp_6973_;
}
else
{
lean_object* v_reuseFailAlloc_6975_; 
v_reuseFailAlloc_6975_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6975_, 0, v_pos_6968_);
lean_ctor_set(v_reuseFailAlloc_6975_, 1, v_err_6969_);
v___x_6974_ = v_reuseFailAlloc_6975_;
goto v_reusejp_6973_;
}
v_reusejp_6973_:
{
return v___x_6974_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_parser(lean_object* v_format_6979_, lean_object* v_config_6980_, lean_object* v_aw_6981_, lean_object* v_a_6982_){
_start:
{
lean_object* v___x_6983_; lean_object* v___x_6984_; 
v___x_6983_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_parser___closed__0));
v___x_6984_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_parser_go(v_config_6980_, v_aw_6981_, v___x_6983_, v_format_6979_, v_a_6982_);
return v___x_6984_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_builderParser_go___redArg(lean_object* v_config_6988_, lean_object* v_format_6989_, lean_object* v_func_6990_, lean_object* v_a_6991_){
_start:
{
if (lean_obj_tag(v_format_6989_) == 0)
{
lean_dec_ref(v_config_6988_);
if (lean_obj_tag(v_func_6990_) == 0)
{
lean_object* v___x_6992_; lean_object* v___x_6993_; 
v___x_6992_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_builderParser_go___redArg___closed__1));
v___x_6993_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6993_, 0, v_a_6991_);
lean_ctor_set(v___x_6993_, 1, v___x_6992_);
return v___x_6993_;
}
else
{
lean_object* v_val_6994_; lean_object* v_fst_6995_; lean_object* v_snd_6996_; lean_object* v___x_6997_; uint8_t v_decide_6998_; 
v_val_6994_ = lean_ctor_get(v_func_6990_, 0);
lean_inc(v_val_6994_);
lean_dec_ref_known(v_func_6990_, 1);
v_fst_6995_ = lean_ctor_get(v_a_6991_, 0);
v_snd_6996_ = lean_ctor_get(v_a_6991_, 1);
v___x_6997_ = lean_string_utf8_byte_size(v_fst_6995_);
v_decide_6998_ = lean_nat_dec_eq(v_snd_6996_, v___x_6997_);
if (v_decide_6998_ == 0)
{
lean_object* v___x_6999_; lean_object* v___x_7000_; 
lean_dec(v_val_6994_);
v___x_6999_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_specParser___closed__2));
v___x_7000_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_7000_, 0, v_a_6991_);
lean_ctor_set(v___x_7000_, 1, v___x_6999_);
return v___x_7000_;
}
else
{
lean_object* v___x_7001_; 
v___x_7001_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7001_, 0, v_a_6991_);
lean_ctor_set(v___x_7001_, 1, v_val_6994_);
return v___x_7001_;
}
}
}
else
{
lean_object* v_head_7002_; 
v_head_7002_ = lean_ctor_get(v_format_6989_, 0);
lean_inc(v_head_7002_);
if (lean_obj_tag(v_head_7002_) == 0)
{
lean_object* v_tail_7003_; lean_object* v_val_7004_; lean_object* v___x_7005_; 
v_tail_7003_ = lean_ctor_get(v_format_6989_, 1);
lean_inc(v_tail_7003_);
lean_dec_ref_known(v_format_6989_, 2);
v_val_7004_ = lean_ctor_get(v_head_7002_, 0);
lean_inc_ref(v_val_7004_);
lean_dec_ref_known(v_head_7002_, 1);
v___x_7005_ = l_Std_Internal_Parsec_String_pstring(v_val_7004_, v_a_6991_);
if (lean_obj_tag(v___x_7005_) == 0)
{
lean_object* v_pos_7006_; 
v_pos_7006_ = lean_ctor_get(v___x_7005_, 0);
lean_inc(v_pos_7006_);
lean_dec_ref_known(v___x_7005_, 2);
v_format_6989_ = v_tail_7003_;
v_a_6991_ = v_pos_7006_;
goto _start;
}
else
{
lean_object* v_pos_7008_; lean_object* v_err_7009_; lean_object* v___x_7011_; uint8_t v_isShared_7012_; uint8_t v_isSharedCheck_7016_; 
lean_dec(v_tail_7003_);
lean_dec(v_func_6990_);
lean_dec_ref(v_config_6988_);
v_pos_7008_ = lean_ctor_get(v___x_7005_, 0);
v_err_7009_ = lean_ctor_get(v___x_7005_, 1);
v_isSharedCheck_7016_ = !lean_is_exclusive(v___x_7005_);
if (v_isSharedCheck_7016_ == 0)
{
v___x_7011_ = v___x_7005_;
v_isShared_7012_ = v_isSharedCheck_7016_;
goto v_resetjp_7010_;
}
else
{
lean_inc(v_err_7009_);
lean_inc(v_pos_7008_);
lean_dec(v___x_7005_);
v___x_7011_ = lean_box(0);
v_isShared_7012_ = v_isSharedCheck_7016_;
goto v_resetjp_7010_;
}
v_resetjp_7010_:
{
lean_object* v___x_7014_; 
if (v_isShared_7012_ == 0)
{
v___x_7014_ = v___x_7011_;
goto v_reusejp_7013_;
}
else
{
lean_object* v_reuseFailAlloc_7015_; 
v_reuseFailAlloc_7015_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7015_, 0, v_pos_7008_);
lean_ctor_set(v_reuseFailAlloc_7015_, 1, v_err_7009_);
v___x_7014_ = v_reuseFailAlloc_7015_;
goto v_reusejp_7013_;
}
v_reusejp_7013_:
{
return v___x_7014_;
}
}
}
}
else
{
lean_object* v_tail_7017_; lean_object* v_modifier_7018_; lean_object* v___x_7019_; lean_object* v___x_7020_; 
v_tail_7017_ = lean_ctor_get(v_format_6989_, 1);
lean_inc_n(v_tail_7017_, 2);
lean_dec_ref_known(v_format_6989_, 2);
v_modifier_7018_ = lean_ctor_get(v_head_7002_, 0);
lean_inc_ref(v_modifier_7018_);
lean_dec_ref_known(v_head_7002_, 1);
v___x_7019_ = l___private_Std_Time_Format_Basic_0__Std_Time_reservedDigits(v_tail_7017_);
lean_inc_ref(v_config_6988_);
v___x_7020_ = l___private_Std_Time_Format_Basic_0__Std_Time_parseWith(v_config_6988_, v___x_7019_, v_modifier_7018_, v_a_6991_);
if (lean_obj_tag(v___x_7020_) == 0)
{
lean_object* v_pos_7021_; lean_object* v_res_7022_; lean_object* v___x_7023_; 
v_pos_7021_ = lean_ctor_get(v___x_7020_, 0);
lean_inc(v_pos_7021_);
v_res_7022_ = lean_ctor_get(v___x_7020_, 1);
lean_inc(v_res_7022_);
lean_dec_ref_known(v___x_7020_, 2);
v___x_7023_ = lean_apply_1(v_func_6990_, v_res_7022_);
v_format_6989_ = v_tail_7017_;
v_func_6990_ = v___x_7023_;
v_a_6991_ = v_pos_7021_;
goto _start;
}
else
{
lean_object* v_pos_7025_; lean_object* v_err_7026_; lean_object* v___x_7028_; uint8_t v_isShared_7029_; uint8_t v_isSharedCheck_7033_; 
lean_dec(v_tail_7017_);
lean_dec(v_func_6990_);
lean_dec_ref(v_config_6988_);
v_pos_7025_ = lean_ctor_get(v___x_7020_, 0);
v_err_7026_ = lean_ctor_get(v___x_7020_, 1);
v_isSharedCheck_7033_ = !lean_is_exclusive(v___x_7020_);
if (v_isSharedCheck_7033_ == 0)
{
v___x_7028_ = v___x_7020_;
v_isShared_7029_ = v_isSharedCheck_7033_;
goto v_resetjp_7027_;
}
else
{
lean_inc(v_err_7026_);
lean_inc(v_pos_7025_);
lean_dec(v___x_7020_);
v___x_7028_ = lean_box(0);
v_isShared_7029_ = v_isSharedCheck_7033_;
goto v_resetjp_7027_;
}
v_resetjp_7027_:
{
lean_object* v___x_7031_; 
if (v_isShared_7029_ == 0)
{
v___x_7031_ = v___x_7028_;
goto v_reusejp_7030_;
}
else
{
lean_object* v_reuseFailAlloc_7032_; 
v_reuseFailAlloc_7032_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7032_, 0, v_pos_7025_);
lean_ctor_set(v_reuseFailAlloc_7032_, 1, v_err_7026_);
v___x_7031_ = v_reuseFailAlloc_7032_;
goto v_reusejp_7030_;
}
v_reusejp_7030_:
{
return v___x_7031_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_builderParser_go(lean_object* v_00_u03b1_7034_, lean_object* v_config_7035_, lean_object* v_format_7036_, lean_object* v_func_7037_, lean_object* v_a_7038_){
_start:
{
lean_object* v___x_7039_; 
v___x_7039_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_builderParser_go___redArg(v_config_7035_, v_format_7036_, v_func_7037_, v_a_7038_);
return v___x_7039_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_builderParser___redArg(lean_object* v_format_7040_, lean_object* v_config_7041_, lean_object* v_func_7042_, lean_object* v_a_7043_){
_start:
{
lean_object* v___x_7044_; 
v___x_7044_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_builderParser_go___redArg(v_config_7041_, v_format_7040_, v_func_7042_, v_a_7043_);
return v___x_7044_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_builderParser(lean_object* v_00_u03b1_7045_, lean_object* v_format_7046_, lean_object* v_config_7047_, lean_object* v_func_7048_, lean_object* v_a_7049_){
_start:
{
lean_object* v___x_7050_; 
v___x_7050_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_builderParser_go___redArg(v_config_7047_, v_format_7046_, v_func_7048_, v_a_7049_);
return v___x_7050_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_parse___lam__0(lean_object* v_string_7051_, lean_object* v_config_7052_, lean_object* v_aw_7053_, lean_object* v___y_7054_){
_start:
{
lean_object* v___x_7055_; 
v___x_7055_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_parser(v_string_7051_, v_config_7052_, v_aw_7053_, v___y_7054_);
if (lean_obj_tag(v___x_7055_) == 0)
{
lean_object* v_pos_7056_; lean_object* v_fst_7057_; lean_object* v_snd_7058_; lean_object* v___x_7059_; uint8_t v_decide_7060_; 
v_pos_7056_ = lean_ctor_get(v___x_7055_, 0);
v_fst_7057_ = lean_ctor_get(v_pos_7056_, 0);
v_snd_7058_ = lean_ctor_get(v_pos_7056_, 1);
v___x_7059_ = lean_string_utf8_byte_size(v_fst_7057_);
v_decide_7060_ = lean_nat_dec_eq(v_snd_7058_, v___x_7059_);
if (v_decide_7060_ == 0)
{
lean_object* v___x_7062_; uint8_t v_isShared_7063_; uint8_t v_isSharedCheck_7068_; 
lean_inc(v_pos_7056_);
v_isSharedCheck_7068_ = !lean_is_exclusive(v___x_7055_);
if (v_isSharedCheck_7068_ == 0)
{
lean_object* v_unused_7069_; lean_object* v_unused_7070_; 
v_unused_7069_ = lean_ctor_get(v___x_7055_, 1);
lean_dec(v_unused_7069_);
v_unused_7070_ = lean_ctor_get(v___x_7055_, 0);
lean_dec(v_unused_7070_);
v___x_7062_ = v___x_7055_;
v_isShared_7063_ = v_isSharedCheck_7068_;
goto v_resetjp_7061_;
}
else
{
lean_dec(v___x_7055_);
v___x_7062_ = lean_box(0);
v_isShared_7063_ = v_isSharedCheck_7068_;
goto v_resetjp_7061_;
}
v_resetjp_7061_:
{
lean_object* v___x_7064_; lean_object* v___x_7066_; 
v___x_7064_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_specParser___closed__2));
if (v_isShared_7063_ == 0)
{
lean_ctor_set_tag(v___x_7062_, 1);
lean_ctor_set(v___x_7062_, 1, v___x_7064_);
v___x_7066_ = v___x_7062_;
goto v_reusejp_7065_;
}
else
{
lean_object* v_reuseFailAlloc_7067_; 
v_reuseFailAlloc_7067_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7067_, 0, v_pos_7056_);
lean_ctor_set(v_reuseFailAlloc_7067_, 1, v___x_7064_);
v___x_7066_ = v_reuseFailAlloc_7067_;
goto v_reusejp_7065_;
}
v_reusejp_7065_:
{
return v___x_7066_;
}
}
}
else
{
return v___x_7055_;
}
}
else
{
return v___x_7055_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_parse(lean_object* v_aw_7071_, lean_object* v_format_7072_, lean_object* v_input_7073_){
_start:
{
lean_object* v_config_7074_; lean_object* v_string_7075_; lean_object* v___f_7076_; lean_object* v___x_7077_; 
v_config_7074_ = lean_ctor_get(v_format_7072_, 0);
lean_inc_ref(v_config_7074_);
v_string_7075_ = lean_ctor_get(v_format_7072_, 1);
lean_inc(v_string_7075_);
lean_dec_ref(v_format_7072_);
v___f_7076_ = lean_alloc_closure((void*)(l_Std_Time_GenericFormat_parse___lam__0), 4, 3);
lean_closure_set(v___f_7076_, 0, v_string_7075_);
lean_closure_set(v___f_7076_, 1, v_config_7074_);
lean_closure_set(v___f_7076_, 2, v_aw_7071_);
v___x_7077_ = l_Std_Internal_Parsec_String_Parser_run___redArg(v___f_7076_, v_input_7073_);
return v___x_7077_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_Time_GenericFormat_parse_x21_spec__0(lean_object* v_msg_7078_){
_start:
{
lean_object* v___x_7079_; lean_object* v___x_7080_; 
v___x_7079_ = l_Std_Time_instInhabitedDateTime;
v___x_7080_ = lean_panic_fn_borrowed(v___x_7079_, v_msg_7078_);
return v___x_7080_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_parse_x21(lean_object* v_aw_7082_, lean_object* v_format_7083_, lean_object* v_input_7084_){
_start:
{
lean_object* v___x_7085_; 
v___x_7085_ = l_Std_Time_GenericFormat_parse(v_aw_7082_, v_format_7083_, v_input_7084_);
if (lean_obj_tag(v___x_7085_) == 0)
{
lean_object* v_a_7086_; lean_object* v___x_7087_; lean_object* v___x_7088_; lean_object* v___x_7089_; lean_object* v___x_7090_; lean_object* v___x_7091_; lean_object* v___x_7092_; 
v_a_7086_ = lean_ctor_get(v___x_7085_, 0);
lean_inc(v_a_7086_);
lean_dec_ref_known(v___x_7085_, 1);
v___x_7087_ = ((lean_object*)(l_Std_Time_GenericFormat_spec_x21___closed__0));
v___x_7088_ = ((lean_object*)(l_Std_Time_GenericFormat_parse_x21___closed__0));
v___x_7089_ = lean_unsigned_to_nat(975u);
v___x_7090_ = lean_unsigned_to_nat(18u);
v___x_7091_ = l_mkPanicMessageWithDecl(v___x_7087_, v___x_7088_, v___x_7089_, v___x_7090_, v_a_7086_);
lean_dec(v_a_7086_);
v___x_7092_ = l_panic___at___00Std_Time_GenericFormat_parse_x21_spec__0(v___x_7091_);
return v___x_7092_;
}
else
{
lean_object* v_a_7093_; 
v_a_7093_ = lean_ctor_get(v___x_7085_, 0);
lean_inc(v_a_7093_);
lean_dec_ref_known(v___x_7085_, 1);
return v_a_7093_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_parseBuilder___redArg___lam__0(lean_object* v_config_7094_, lean_object* v_string_7095_, lean_object* v_builder_7096_, lean_object* v___y_7097_){
_start:
{
lean_object* v___x_7098_; 
v___x_7098_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_builderParser_go___redArg(v_config_7094_, v_string_7095_, v_builder_7096_, v___y_7097_);
return v___x_7098_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_parseBuilder___redArg(lean_object* v_format_7099_, lean_object* v_builder_7100_, lean_object* v_input_7101_){
_start:
{
lean_object* v_config_7102_; lean_object* v_string_7103_; lean_object* v___f_7104_; lean_object* v___x_7105_; 
v_config_7102_ = lean_ctor_get(v_format_7099_, 0);
lean_inc_ref(v_config_7102_);
v_string_7103_ = lean_ctor_get(v_format_7099_, 1);
lean_inc(v_string_7103_);
lean_dec_ref(v_format_7099_);
v___f_7104_ = lean_alloc_closure((void*)(l_Std_Time_GenericFormat_parseBuilder___redArg___lam__0), 4, 3);
lean_closure_set(v___f_7104_, 0, v_config_7102_);
lean_closure_set(v___f_7104_, 1, v_string_7103_);
lean_closure_set(v___f_7104_, 2, v_builder_7100_);
v___x_7105_ = l_Std_Internal_Parsec_String_Parser_run___redArg(v___f_7104_, v_input_7101_);
return v___x_7105_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_parseBuilder(lean_object* v_aw_7106_, lean_object* v_00_u03b1_7107_, lean_object* v_format_7108_, lean_object* v_builder_7109_, lean_object* v_input_7110_){
_start:
{
lean_object* v___x_7111_; 
v___x_7111_ = l_Std_Time_GenericFormat_parseBuilder___redArg(v_format_7108_, v_builder_7109_, v_input_7110_);
return v___x_7111_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_parseBuilder___boxed(lean_object* v_aw_7112_, lean_object* v_00_u03b1_7113_, lean_object* v_format_7114_, lean_object* v_builder_7115_, lean_object* v_input_7116_){
_start:
{
lean_object* v_res_7117_; 
v_res_7117_ = l_Std_Time_GenericFormat_parseBuilder(v_aw_7112_, v_00_u03b1_7113_, v_format_7114_, v_builder_7115_, v_input_7116_);
lean_dec(v_aw_7112_);
return v_res_7117_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_parseBuilder_x21___redArg(lean_object* v_inst_7119_, lean_object* v_format_7120_, lean_object* v_builder_7121_, lean_object* v_input_7122_){
_start:
{
lean_object* v___x_7123_; 
v___x_7123_ = l_Std_Time_GenericFormat_parseBuilder___redArg(v_format_7120_, v_builder_7121_, v_input_7122_);
if (lean_obj_tag(v___x_7123_) == 0)
{
lean_object* v_a_7124_; lean_object* v___x_7125_; lean_object* v___x_7126_; lean_object* v___x_7127_; lean_object* v___x_7128_; lean_object* v___x_7129_; lean_object* v___x_7130_; 
v_a_7124_ = lean_ctor_get(v___x_7123_, 0);
lean_inc(v_a_7124_);
lean_dec_ref_known(v___x_7123_, 1);
v___x_7125_ = ((lean_object*)(l_Std_Time_GenericFormat_spec_x21___closed__0));
v___x_7126_ = ((lean_object*)(l_Std_Time_GenericFormat_parseBuilder_x21___redArg___closed__0));
v___x_7127_ = lean_unsigned_to_nat(989u);
v___x_7128_ = lean_unsigned_to_nat(18u);
v___x_7129_ = l_mkPanicMessageWithDecl(v___x_7125_, v___x_7126_, v___x_7127_, v___x_7128_, v_a_7124_);
lean_dec(v_a_7124_);
v___x_7130_ = l_panic___redArg(v_inst_7119_, v___x_7129_);
return v___x_7130_;
}
else
{
lean_object* v_a_7131_; 
v_a_7131_ = lean_ctor_get(v___x_7123_, 0);
lean_inc(v_a_7131_);
lean_dec_ref_known(v___x_7123_, 1);
return v_a_7131_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_parseBuilder_x21___redArg___boxed(lean_object* v_inst_7132_, lean_object* v_format_7133_, lean_object* v_builder_7134_, lean_object* v_input_7135_){
_start:
{
lean_object* v_res_7136_; 
v_res_7136_ = l_Std_Time_GenericFormat_parseBuilder_x21___redArg(v_inst_7132_, v_format_7133_, v_builder_7134_, v_input_7135_);
lean_dec(v_inst_7132_);
return v_res_7136_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_parseBuilder_x21(lean_object* v_00_u03b1_7137_, lean_object* v_aw_7138_, lean_object* v_inst_7139_, lean_object* v_format_7140_, lean_object* v_builder_7141_, lean_object* v_input_7142_){
_start:
{
lean_object* v___x_7143_; 
v___x_7143_ = l_Std_Time_GenericFormat_parseBuilder_x21___redArg(v_inst_7139_, v_format_7140_, v_builder_7141_, v_input_7142_);
return v___x_7143_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_parseBuilder_x21___boxed(lean_object* v_00_u03b1_7144_, lean_object* v_aw_7145_, lean_object* v_inst_7146_, lean_object* v_format_7147_, lean_object* v_builder_7148_, lean_object* v_input_7149_){
_start:
{
lean_object* v_res_7150_; 
v_res_7150_ = l_Std_Time_GenericFormat_parseBuilder_x21(v_00_u03b1_7144_, v_aw_7145_, v_inst_7146_, v_format_7147_, v_builder_7148_, v_input_7149_);
lean_dec(v_inst_7146_);
lean_dec(v_aw_7145_);
return v_res_7150_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_formatGeneric_go(lean_object* v_getInfo_7151_, lean_object* v_dateformat_7152_, lean_object* v_data_7153_, lean_object* v_format_7154_){
_start:
{
if (lean_obj_tag(v_format_7154_) == 0)
{
lean_object* v___x_7155_; 
lean_dec_ref(v_dateformat_7152_);
lean_dec_ref(v_getInfo_7151_);
v___x_7155_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_7155_, 0, v_data_7153_);
return v___x_7155_;
}
else
{
lean_object* v_head_7156_; 
v_head_7156_ = lean_ctor_get(v_format_7154_, 0);
lean_inc(v_head_7156_);
if (lean_obj_tag(v_head_7156_) == 0)
{
lean_object* v_tail_7157_; lean_object* v_val_7158_; lean_object* v___x_7159_; 
v_tail_7157_ = lean_ctor_get(v_format_7154_, 1);
lean_inc(v_tail_7157_);
lean_dec_ref_known(v_format_7154_, 2);
v_val_7158_ = lean_ctor_get(v_head_7156_, 0);
lean_inc_ref(v_val_7158_);
lean_dec_ref_known(v_head_7156_, 1);
v___x_7159_ = lean_string_append(v_data_7153_, v_val_7158_);
lean_dec_ref(v_val_7158_);
v_data_7153_ = v___x_7159_;
v_format_7154_ = v_tail_7157_;
goto _start;
}
else
{
lean_object* v_tail_7161_; lean_object* v_modifier_7162_; lean_object* v___x_7163_; 
v_tail_7161_ = lean_ctor_get(v_format_7154_, 1);
lean_inc(v_tail_7161_);
lean_dec_ref_known(v_format_7154_, 2);
v_modifier_7162_ = lean_ctor_get(v_head_7156_, 0);
lean_inc_ref_n(v_modifier_7162_, 2);
lean_dec_ref_known(v_head_7156_, 1);
lean_inc_ref(v_getInfo_7151_);
v___x_7163_ = lean_apply_1(v_getInfo_7151_, v_modifier_7162_);
if (lean_obj_tag(v___x_7163_) == 0)
{
lean_object* v___x_7164_; 
lean_dec_ref(v_modifier_7162_);
lean_dec(v_tail_7161_);
lean_dec_ref(v_data_7153_);
lean_dec_ref(v_dateformat_7152_);
lean_dec_ref(v_getInfo_7151_);
v___x_7164_ = lean_box(0);
return v___x_7164_;
}
else
{
lean_object* v_val_7165_; lean_object* v___x_7166_; lean_object* v___x_7167_; 
v_val_7165_ = lean_ctor_get(v___x_7163_, 0);
lean_inc(v_val_7165_);
lean_dec_ref_known(v___x_7163_, 1);
lean_inc_ref(v_dateformat_7152_);
v___x_7166_ = l___private_Std_Time_Format_Basic_0__Std_Time_formatWith(v_dateformat_7152_, v_modifier_7162_, v_val_7165_);
v___x_7167_ = lean_string_append(v_data_7153_, v___x_7166_);
lean_dec_ref(v___x_7166_);
v_data_7153_ = v___x_7167_;
v_format_7154_ = v_tail_7161_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_formatGeneric___redArg(lean_object* v_format_7169_, lean_object* v_getInfo_7170_){
_start:
{
lean_object* v_config_7171_; lean_object* v_string_7172_; lean_object* v_dateformat_7173_; lean_object* v___x_7174_; lean_object* v___x_7175_; 
v_config_7171_ = lean_ctor_get(v_format_7169_, 0);
lean_inc_ref(v_config_7171_);
v_string_7172_ = lean_ctor_get(v_format_7169_, 1);
lean_inc(v_string_7172_);
lean_dec_ref(v_format_7169_);
v_dateformat_7173_ = lean_ctor_get(v_config_7171_, 0);
lean_inc_ref(v_dateformat_7173_);
lean_dec_ref(v_config_7171_);
v___x_7174_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___closed__2));
v___x_7175_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_formatGeneric_go(v_getInfo_7170_, v_dateformat_7173_, v___x_7174_, v_string_7172_);
return v___x_7175_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_formatGeneric(lean_object* v_aw_7176_, lean_object* v_format_7177_, lean_object* v_getInfo_7178_){
_start:
{
lean_object* v___x_7179_; 
v___x_7179_ = l_Std_Time_GenericFormat_formatGeneric___redArg(v_format_7177_, v_getInfo_7178_);
return v___x_7179_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_formatGeneric___boxed(lean_object* v_aw_7180_, lean_object* v_format_7181_, lean_object* v_getInfo_7182_){
_start:
{
lean_object* v_res_7183_; 
v_res_7183_ = l_Std_Time_GenericFormat_formatGeneric(v_aw_7180_, v_format_7181_, v_getInfo_7182_);
lean_dec(v_aw_7180_);
return v_res_7183_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_formatParts___redArg(lean_object* v_format_7184_, lean_object* v_date_7185_, lean_object* v_time_7186_, lean_object* v_zone_7187_){
_start:
{
lean_object* v_config_7188_; lean_object* v_dateformat_7189_; lean_object* v___x_7190_; lean_object* v___x_7191_; 
v_config_7188_ = lean_ctor_get(v_format_7184_, 0);
v_dateformat_7189_ = lean_ctor_get(v_config_7188_, 0);
lean_inc_ref(v_dateformat_7189_);
v___x_7190_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_fieldValue_x3f___boxed), 5, 4);
lean_closure_set(v___x_7190_, 0, v_dateformat_7189_);
lean_closure_set(v___x_7190_, 1, v_date_7185_);
lean_closure_set(v___x_7190_, 2, v_time_7186_);
lean_closure_set(v___x_7190_, 3, v_zone_7187_);
v___x_7191_ = l_Std_Time_GenericFormat_formatGeneric___redArg(v_format_7184_, v___x_7190_);
return v___x_7191_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_formatParts(lean_object* v_aw_7192_, lean_object* v_format_7193_, lean_object* v_date_7194_, lean_object* v_time_7195_, lean_object* v_zone_7196_){
_start:
{
lean_object* v___x_7197_; 
v___x_7197_ = l_Std_Time_GenericFormat_formatParts___redArg(v_format_7193_, v_date_7194_, v_time_7195_, v_zone_7196_);
return v___x_7197_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_formatParts___boxed(lean_object* v_aw_7198_, lean_object* v_format_7199_, lean_object* v_date_7200_, lean_object* v_time_7201_, lean_object* v_zone_7202_){
_start:
{
lean_object* v_res_7203_; 
v_res_7203_ = l_Std_Time_GenericFormat_formatParts(v_aw_7198_, v_format_7199_, v_date_7200_, v_time_7201_, v_zone_7202_);
lean_dec(v_aw_7198_);
return v_res_7203_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_format___lam__0(lean_object* v_tz_7204_, lean_object* v_timestamp_7205_, lean_object* v___x_7206_, lean_object* v_x_7207_){
_start:
{
lean_object* v_offset_7208_; lean_object* v_second_7209_; lean_object* v_nano_7210_; lean_object* v___x_7211_; lean_object* v___x_7212_; lean_object* v___x_7213_; lean_object* v_nanos_7214_; lean_object* v___x_7215_; lean_object* v_nanos_7216_; lean_object* v___x_7217_; lean_object* v___x_7218_; lean_object* v___x_7219_; 
v_offset_7208_ = lean_ctor_get(v_tz_7204_, 0);
v_second_7209_ = lean_ctor_get(v_timestamp_7205_, 0);
v_nano_7210_ = lean_ctor_get(v_timestamp_7205_, 1);
v___x_7211_ = lean_nat_to_int(v___x_7206_);
v___x_7212_ = lean_obj_once(&l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__3, &l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__3_once, _init_l___private_Std_Time_Format_Basic_0__Std_Time_formatWith___closed__3);
v___x_7213_ = lean_int_mul(v_second_7209_, v___x_7212_);
v_nanos_7214_ = lean_int_add(v___x_7213_, v_nano_7210_);
lean_dec(v___x_7213_);
v___x_7215_ = lean_int_mul(v_offset_7208_, v___x_7212_);
v_nanos_7216_ = lean_int_add(v___x_7215_, v___x_7211_);
lean_dec(v___x_7211_);
lean_dec(v___x_7215_);
v___x_7217_ = lean_int_add(v_nanos_7214_, v_nanos_7216_);
lean_dec(v_nanos_7216_);
lean_dec(v_nanos_7214_);
v___x_7218_ = l_Std_Time_Duration_ofNanoseconds(v___x_7217_);
lean_dec(v___x_7217_);
v___x_7219_ = l_Std_Time_PlainDateTime_ofWallTime(v___x_7218_);
return v___x_7219_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_format___lam__0___boxed(lean_object* v_tz_7220_, lean_object* v_timestamp_7221_, lean_object* v___x_7222_, lean_object* v_x_7223_){
_start:
{
lean_object* v_res_7224_; 
v_res_7224_ = l_Std_Time_GenericFormat_format___lam__0(v_tz_7220_, v_timestamp_7221_, v___x_7222_, v_x_7223_);
lean_dec_ref(v_timestamp_7221_);
lean_dec_ref(v_tz_7220_);
return v_res_7224_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_format(lean_object* v_aw_7225_, lean_object* v_format_7226_, lean_object* v_date_7227_){
_start:
{
lean_object* v_fst_7229_; lean_object* v_snd_7230_; 
if (lean_obj_tag(v_aw_7225_) == 0)
{
lean_object* v_timezone_7239_; lean_object* v_a_7240_; lean_object* v_date_7241_; lean_object* v_timestamp_7242_; lean_object* v_offset_7243_; lean_object* v_offset_7244_; lean_object* v_name_7245_; lean_object* v_abbreviation_7246_; uint8_t v_isDST_7247_; uint8_t v___x_7248_; 
v_timezone_7239_ = lean_ctor_get(v_date_7227_, 3);
lean_inc_ref(v_timezone_7239_);
v_a_7240_ = lean_ctor_get(v_aw_7225_, 0);
lean_inc_ref(v_a_7240_);
lean_dec_ref_known(v_aw_7225_, 1);
v_date_7241_ = lean_ctor_get(v_date_7227_, 0);
lean_inc_ref(v_date_7241_);
v_timestamp_7242_ = lean_ctor_get(v_date_7227_, 1);
lean_inc_ref(v_timestamp_7242_);
lean_dec_ref(v_date_7227_);
v_offset_7243_ = lean_ctor_get(v_timezone_7239_, 0);
lean_inc(v_offset_7243_);
lean_dec_ref(v_timezone_7239_);
v_offset_7244_ = lean_ctor_get(v_a_7240_, 0);
v_name_7245_ = lean_ctor_get(v_a_7240_, 1);
v_abbreviation_7246_ = lean_ctor_get(v_a_7240_, 2);
v_isDST_7247_ = lean_ctor_get_uint8(v_a_7240_, sizeof(void*)*3);
v___x_7248_ = lean_int_dec_eq(v_offset_7243_, v_offset_7244_);
lean_dec(v_offset_7243_);
if (v___x_7248_ == 0)
{
uint8_t v___x_7249_; uint8_t v___x_7250_; lean_object* v_ltt_7251_; lean_object* v___x_7252_; lean_object* v___x_7253_; lean_object* v___x_7254_; lean_object* v___x_7255_; lean_object* v_tz_7256_; lean_object* v___f_7257_; lean_object* v___x_7258_; lean_object* v___x_7259_; 
lean_inc_ref(v_abbreviation_7246_);
lean_inc_ref(v_name_7245_);
lean_inc(v_offset_7244_);
lean_dec_ref(v_date_7241_);
lean_dec_ref(v_a_7240_);
v___x_7249_ = 0;
v___x_7250_ = 1;
v_ltt_7251_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_ltt_7251_, 0, v_offset_7244_);
lean_ctor_set(v_ltt_7251_, 1, v_abbreviation_7246_);
lean_ctor_set(v_ltt_7251_, 2, v_name_7245_);
lean_ctor_set_uint8(v_ltt_7251_, sizeof(void*)*3, v_isDST_7247_);
lean_ctor_set_uint8(v_ltt_7251_, sizeof(void*)*3 + 1, v___x_7249_);
lean_ctor_set_uint8(v_ltt_7251_, sizeof(void*)*3 + 2, v___x_7250_);
v___x_7252_ = lean_unsigned_to_nat(0u);
v___x_7253_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_DateBuilder_build___closed__0));
v___x_7254_ = lean_box(0);
v___x_7255_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_7255_, 0, v_ltt_7251_);
lean_ctor_set(v___x_7255_, 1, v___x_7253_);
lean_ctor_set(v___x_7255_, 2, v___x_7254_);
v_tz_7256_ = l_Std_Time_TimeZone_ZoneRules_timezoneAt(v___x_7255_, v_timestamp_7242_);
lean_inc_ref(v_tz_7256_);
v___f_7257_ = lean_alloc_closure((void*)(l_Std_Time_GenericFormat_format___lam__0___boxed), 4, 3);
lean_closure_set(v___f_7257_, 0, v_tz_7256_);
lean_closure_set(v___f_7257_, 1, v_timestamp_7242_);
lean_closure_set(v___f_7257_, 2, v___x_7252_);
v___x_7258_ = lean_mk_thunk(v___f_7257_);
v___x_7259_ = lean_thunk_get_own(v___x_7258_);
lean_dec_ref(v___x_7258_);
v_fst_7229_ = v___x_7259_;
v_snd_7230_ = v_tz_7256_;
goto v___jp_7228_;
}
else
{
lean_object* v___x_7260_; 
lean_dec_ref(v_timestamp_7242_);
v___x_7260_ = lean_thunk_get_own(v_date_7241_);
lean_dec_ref(v_date_7241_);
v_fst_7229_ = v___x_7260_;
v_snd_7230_ = v_a_7240_;
goto v___jp_7228_;
}
}
else
{
lean_object* v_date_7261_; lean_object* v_timezone_7262_; lean_object* v___x_7263_; 
v_date_7261_ = lean_ctor_get(v_date_7227_, 0);
lean_inc_ref(v_date_7261_);
v_timezone_7262_ = lean_ctor_get(v_date_7227_, 3);
lean_inc_ref(v_timezone_7262_);
lean_dec_ref(v_date_7227_);
v___x_7263_ = lean_thunk_get_own(v_date_7261_);
lean_dec_ref(v_date_7261_);
v_fst_7229_ = v___x_7263_;
v_snd_7230_ = v_timezone_7262_;
goto v___jp_7228_;
}
v___jp_7228_:
{
lean_object* v_date_7231_; lean_object* v_time_7232_; lean_object* v___x_7233_; lean_object* v___x_7234_; lean_object* v___x_7235_; lean_object* v___x_7236_; 
v_date_7231_ = lean_ctor_get(v_fst_7229_, 0);
lean_inc_ref(v_date_7231_);
v_time_7232_ = lean_ctor_get(v_fst_7229_, 1);
lean_inc_ref(v_time_7232_);
lean_dec_ref(v_fst_7229_);
v___x_7233_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_7233_, 0, v_date_7231_);
v___x_7234_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_7234_, 0, v_time_7232_);
v___x_7235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_7235_, 0, v_snd_7230_);
v___x_7236_ = l_Std_Time_GenericFormat_formatParts___redArg(v_format_7226_, v___x_7233_, v___x_7234_, v___x_7235_);
if (lean_obj_tag(v___x_7236_) == 0)
{
lean_object* v___x_7237_; 
v___x_7237_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___closed__2));
return v___x_7237_;
}
else
{
lean_object* v_val_7238_; 
v_val_7238_ = lean_ctor_get(v___x_7236_, 0);
lean_inc(v_val_7238_);
lean_dec_ref_known(v___x_7236_, 1);
return v_val_7238_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_formatBuilder_go(lean_object* v_dateformat_7264_, lean_object* v_data_7265_, lean_object* v_format_7266_){
_start:
{
if (lean_obj_tag(v_format_7266_) == 0)
{
lean_dec_ref(v_dateformat_7264_);
return v_data_7265_;
}
else
{
lean_object* v_head_7267_; 
v_head_7267_ = lean_ctor_get(v_format_7266_, 0);
lean_inc(v_head_7267_);
if (lean_obj_tag(v_head_7267_) == 0)
{
lean_object* v_tail_7268_; lean_object* v_val_7269_; lean_object* v___x_7270_; 
v_tail_7268_ = lean_ctor_get(v_format_7266_, 1);
lean_inc(v_tail_7268_);
lean_dec_ref_known(v_format_7266_, 2);
v_val_7269_ = lean_ctor_get(v_head_7267_, 0);
lean_inc_ref(v_val_7269_);
lean_dec_ref_known(v_head_7267_, 1);
v___x_7270_ = lean_string_append(v_data_7265_, v_val_7269_);
lean_dec_ref(v_val_7269_);
v_data_7265_ = v___x_7270_;
v_format_7266_ = v_tail_7268_;
goto _start;
}
else
{
lean_object* v_tail_7272_; lean_object* v_modifier_7273_; lean_object* v___f_7274_; 
v_tail_7272_ = lean_ctor_get(v_format_7266_, 1);
lean_inc(v_tail_7272_);
lean_dec_ref_known(v_format_7266_, 2);
v_modifier_7273_ = lean_ctor_get(v_head_7267_, 0);
lean_inc_ref(v_modifier_7273_);
lean_dec_ref_known(v_head_7267_, 1);
v___f_7274_ = lean_alloc_closure((void*)(l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_formatBuilder_go___lam__0), 5, 4);
lean_closure_set(v___f_7274_, 0, v_dateformat_7264_);
lean_closure_set(v___f_7274_, 1, v_modifier_7273_);
lean_closure_set(v___f_7274_, 2, v_data_7265_);
lean_closure_set(v___f_7274_, 3, v_tail_7272_);
return v___f_7274_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_formatBuilder_go___lam__0(lean_object* v_dateformat_7275_, lean_object* v_modifier_7276_, lean_object* v_data_7277_, lean_object* v_tail_7278_, lean_object* v___y_7279_){
_start:
{
lean_object* v___x_7280_; lean_object* v___x_7281_; lean_object* v___x_7282_; 
lean_inc_ref(v_dateformat_7275_);
v___x_7280_ = l___private_Std_Time_Format_Basic_0__Std_Time_formatWith(v_dateformat_7275_, v_modifier_7276_, v___y_7279_);
v___x_7281_ = lean_string_append(v_data_7277_, v___x_7280_);
lean_dec_ref(v___x_7280_);
v___x_7282_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_formatBuilder_go(v_dateformat_7275_, v___x_7281_, v_tail_7278_);
return v___x_7282_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_formatBuilder___redArg(lean_object* v_format_7283_){
_start:
{
lean_object* v_config_7284_; lean_object* v_string_7285_; lean_object* v_dateformat_7286_; lean_object* v___x_7287_; lean_object* v___x_7288_; 
v_config_7284_ = lean_ctor_get(v_format_7283_, 0);
lean_inc_ref(v_config_7284_);
v_string_7285_ = lean_ctor_get(v_format_7283_, 1);
lean_inc(v_string_7285_);
lean_dec_ref(v_format_7283_);
v_dateformat_7286_ = lean_ctor_get(v_config_7284_, 0);
lean_inc_ref(v_dateformat_7286_);
lean_dec_ref(v_config_7284_);
v___x_7287_ = ((lean_object*)(l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___lam__1___closed__2));
v___x_7288_ = l___private_Std_Time_Format_Basic_0__Std_Time_GenericFormat_formatBuilder_go(v_dateformat_7286_, v___x_7287_, v_string_7285_);
return v___x_7288_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_formatBuilder(lean_object* v_aw_7289_, lean_object* v_format_7290_){
_start:
{
lean_object* v___x_7291_; 
v___x_7291_ = l_Std_Time_GenericFormat_formatBuilder___redArg(v_format_7290_);
return v___x_7291_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_GenericFormat_formatBuilder___boxed(lean_object* v_aw_7292_, lean_object* v_format_7293_){
_start:
{
lean_object* v_res_7294_; 
v_res_7294_ = l_Std_Time_GenericFormat_formatBuilder(v_aw_7292_, v_format_7293_);
lean_dec(v_aw_7292_);
return v_res_7294_;
}
}
lean_object* runtime_initialize_Std_Time_Zoned(uint8_t builtin);
lean_object* runtime_initialize_Std_Time_Format_Modifier(uint8_t builtin);
lean_object* runtime_initialize_Std_Time_Format_DateFormat(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Time_Format_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Time_Zoned(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Time_Format_Modifier(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Time_Format_DateFormat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Std_Time_instInhabitedFormatConfig_default = _init_l_Std_Time_instInhabitedFormatConfig_default();
lean_mark_persistent(l_Std_Time_instInhabitedFormatConfig_default);
l_Std_Time_instInhabitedFormatConfig = _init_l_Std_Time_instInhabitedFormatConfig();
lean_mark_persistent(l_Std_Time_instInhabitedFormatConfig);
l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__0___boxed__const__1 = _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__0___boxed__const__1();
lean_mark_persistent(l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__0___boxed__const__1);
l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__1___boxed__const__1 = _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__1___boxed__const__1();
lean_mark_persistent(l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__1___boxed__const__1);
l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__0___boxed__const__1 = _init_l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__0___boxed__const__1();
lean_mark_persistent(l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__0___boxed__const__1);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Time_Format_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Time_Zoned(uint8_t builtin);
lean_object* initialize_Std_Time_Format_Modifier(uint8_t builtin);
lean_object* initialize_Std_Time_Format_DateFormat(uint8_t builtin);
lean_object* initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Time_Format_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Time_Zoned(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Time_Format_Modifier(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Time_Format_DateFormat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Time_Format_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Time_Format_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Time_Format_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
