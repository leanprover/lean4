// Lean compiler output
// Module: Lean.Fmt.Formatters.Std.Time.Notation
// Imports: public import Lean.Fmt.FmtM.Basic public import Lean.Fmt.Formatters.Std.Time.Notation.Spec meta import Std.Time.Notation import Init.Data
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
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_metaApplication(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_fmtAttribute;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtZonedDateTime___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l_Lean_Fmt_fmtZonedDateTime___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtZonedDateTime___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtZonedDateTime___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Time"};
static const lean_object* l_Lean_Fmt_fmtZonedDateTime___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtZonedDateTime___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtZonedDateTime___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "termZoned(_)"};
static const lean_object* l_Lean_Fmt_fmtZonedDateTime___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtZonedDateTime___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtZonedDateTime___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtZonedDateTime___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Fmt_fmtZonedDateTime___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtZonedDateTime___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtZonedDateTime___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 230, 28, 41, 157, 98, 229, 68)}};
static const lean_ctor_object l_Lean_Fmt_fmtZonedDateTime___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtZonedDateTime___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtZonedDateTime___closed__2_value),LEAN_SCALAR_PTR_LITERAL(214, 93, 126, 244, 143, 80, 158, 136)}};
static const lean_object* l_Lean_Fmt_fmtZonedDateTime___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtZonedDateTime___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtZonedDateTime___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* l_Lean_Fmt_fmtZonedDateTime___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtZonedDateTime___closed__4_value;
static const lean_ctor_object l_Lean_Fmt_fmtZonedDateTime___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtZonedDateTime___closed__4_value),LEAN_SCALAR_PTR_LITERAL(255, 188, 142, 1, 190, 33, 34, 128)}};
static const lean_object* l_Lean_Fmt_fmtZonedDateTime___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtZonedDateTime___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtZonedDateTime(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtZonedDateTime___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtZonedDateTime"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(42, 114, 78, 158, 152, 252, 255, 190)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtZonedDateTimeWithTimeZone___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "termZoned(_,_)"};
static const lean_object* l_Lean_Fmt_fmtZonedDateTimeWithTimeZone___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtZonedDateTimeWithTimeZone___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtZonedDateTimeWithTimeZone___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtZonedDateTime___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Fmt_fmtZonedDateTimeWithTimeZone___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtZonedDateTimeWithTimeZone___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtZonedDateTime___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 230, 28, 41, 157, 98, 229, 68)}};
static const lean_ctor_object l_Lean_Fmt_fmtZonedDateTimeWithTimeZone___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtZonedDateTimeWithTimeZone___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtZonedDateTimeWithTimeZone___closed__0_value),LEAN_SCALAR_PTR_LITERAL(113, 198, 165, 221, 166, 80, 106, 244)}};
static const lean_object* l_Lean_Fmt_fmtZonedDateTimeWithTimeZone___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtZonedDateTimeWithTimeZone___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtZonedDateTimeWithTimeZone(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtZonedDateTimeWithTimeZone___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTimeWithTimeZone___regBuiltin_Lean_Fmt_fmtZonedDateTimeWithTimeZone__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "fmtZonedDateTimeWithTimeZone"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTimeWithTimeZone___regBuiltin_Lean_Fmt_fmtZonedDateTimeWithTimeZone__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTimeWithTimeZone___regBuiltin_Lean_Fmt_fmtZonedDateTimeWithTimeZone__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTimeWithTimeZone___regBuiltin_Lean_Fmt_fmtZonedDateTimeWithTimeZone__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTimeWithTimeZone___regBuiltin_Lean_Fmt_fmtZonedDateTimeWithTimeZone__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTimeWithTimeZone___regBuiltin_Lean_Fmt_fmtZonedDateTimeWithTimeZone__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTimeWithTimeZone___regBuiltin_Lean_Fmt_fmtZonedDateTimeWithTimeZone__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTimeWithTimeZone___regBuiltin_Lean_Fmt_fmtZonedDateTimeWithTimeZone__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTimeWithTimeZone___regBuiltin_Lean_Fmt_fmtZonedDateTimeWithTimeZone__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(18, 179, 68, 19, 173, 97, 124, 242)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTimeWithTimeZone___regBuiltin_Lean_Fmt_fmtZonedDateTimeWithTimeZone__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTimeWithTimeZone___regBuiltin_Lean_Fmt_fmtZonedDateTimeWithTimeZone__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTimeWithTimeZone___regBuiltin_Lean_Fmt_fmtZonedDateTimeWithTimeZone__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTimeWithTimeZone___regBuiltin_Lean_Fmt_fmtZonedDateTimeWithTimeZone__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtPlainDateTime___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "termDatetime(_)"};
static const lean_object* l_Lean_Fmt_fmtPlainDateTime___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtPlainDateTime___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtPlainDateTime___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtZonedDateTime___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Fmt_fmtPlainDateTime___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtPlainDateTime___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtZonedDateTime___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 230, 28, 41, 157, 98, 229, 68)}};
static const lean_ctor_object l_Lean_Fmt_fmtPlainDateTime___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtPlainDateTime___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtPlainDateTime___closed__0_value),LEAN_SCALAR_PTR_LITERAL(242, 97, 38, 153, 227, 76, 238, 149)}};
static const lean_object* l_Lean_Fmt_fmtPlainDateTime___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtPlainDateTime___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPlainDateTime(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPlainDateTime___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDateTime___regBuiltin_Lean_Fmt_fmtPlainDateTime__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtPlainDateTime"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDateTime___regBuiltin_Lean_Fmt_fmtPlainDateTime__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDateTime___regBuiltin_Lean_Fmt_fmtPlainDateTime__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDateTime___regBuiltin_Lean_Fmt_fmtPlainDateTime__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDateTime___regBuiltin_Lean_Fmt_fmtPlainDateTime__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDateTime___regBuiltin_Lean_Fmt_fmtPlainDateTime__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDateTime___regBuiltin_Lean_Fmt_fmtPlainDateTime__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDateTime___regBuiltin_Lean_Fmt_fmtPlainDateTime__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDateTime___regBuiltin_Lean_Fmt_fmtPlainDateTime__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(33, 116, 205, 174, 145, 193, 95, 20)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDateTime___regBuiltin_Lean_Fmt_fmtPlainDateTime__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDateTime___regBuiltin_Lean_Fmt_fmtPlainDateTime__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDateTime___regBuiltin_Lean_Fmt_fmtPlainDateTime__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDateTime___regBuiltin_Lean_Fmt_fmtPlainDateTime__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtPlainDate___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "termDate(_)"};
static const lean_object* l_Lean_Fmt_fmtPlainDate___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtPlainDate___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtPlainDate___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtZonedDateTime___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Fmt_fmtPlainDate___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtPlainDate___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtZonedDateTime___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 230, 28, 41, 157, 98, 229, 68)}};
static const lean_ctor_object l_Lean_Fmt_fmtPlainDate___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtPlainDate___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtPlainDate___closed__0_value),LEAN_SCALAR_PTR_LITERAL(158, 19, 6, 45, 102, 199, 247, 82)}};
static const lean_object* l_Lean_Fmt_fmtPlainDate___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtPlainDate___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPlainDate(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPlainDate___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDate___regBuiltin_Lean_Fmt_fmtPlainDate__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtPlainDate"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDate___regBuiltin_Lean_Fmt_fmtPlainDate__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDate___regBuiltin_Lean_Fmt_fmtPlainDate__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDate___regBuiltin_Lean_Fmt_fmtPlainDate__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDate___regBuiltin_Lean_Fmt_fmtPlainDate__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDate___regBuiltin_Lean_Fmt_fmtPlainDate__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDate___regBuiltin_Lean_Fmt_fmtPlainDate__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDate___regBuiltin_Lean_Fmt_fmtPlainDate__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDate___regBuiltin_Lean_Fmt_fmtPlainDate__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(44, 9, 81, 180, 54, 37, 206, 72)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDate___regBuiltin_Lean_Fmt_fmtPlainDate__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDate___regBuiltin_Lean_Fmt_fmtPlainDate__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDate___regBuiltin_Lean_Fmt_fmtPlainDate__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDate___regBuiltin_Lean_Fmt_fmtPlainDate__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtPlainTime___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "termTime(_)"};
static const lean_object* l_Lean_Fmt_fmtPlainTime___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtPlainTime___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtPlainTime___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtZonedDateTime___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Fmt_fmtPlainTime___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtPlainTime___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtZonedDateTime___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 230, 28, 41, 157, 98, 229, 68)}};
static const lean_ctor_object l_Lean_Fmt_fmtPlainTime___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtPlainTime___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtPlainTime___closed__0_value),LEAN_SCALAR_PTR_LITERAL(85, 133, 123, 15, 138, 216, 108, 236)}};
static const lean_object* l_Lean_Fmt_fmtPlainTime___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtPlainTime___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPlainTime(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPlainTime___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainTime___regBuiltin_Lean_Fmt_fmtPlainTime__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtPlainTime"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainTime___regBuiltin_Lean_Fmt_fmtPlainTime__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainTime___regBuiltin_Lean_Fmt_fmtPlainTime__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainTime___regBuiltin_Lean_Fmt_fmtPlainTime__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainTime___regBuiltin_Lean_Fmt_fmtPlainTime__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainTime___regBuiltin_Lean_Fmt_fmtPlainTime__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainTime___regBuiltin_Lean_Fmt_fmtPlainTime__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainTime___regBuiltin_Lean_Fmt_fmtPlainTime__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainTime___regBuiltin_Lean_Fmt_fmtPlainTime__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 121, 122, 82, 91, 44, 242, 148)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainTime___regBuiltin_Lean_Fmt_fmtPlainTime__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainTime___regBuiltin_Lean_Fmt_fmtPlainTime__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainTime___regBuiltin_Lean_Fmt_fmtPlainTime__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainTime___regBuiltin_Lean_Fmt_fmtPlainTime__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTimeZoneOffset___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "termOffset(_)"};
static const lean_object* l_Lean_Fmt_fmtTimeZoneOffset___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTimeZoneOffset___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTimeZoneOffset___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtZonedDateTime___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Fmt_fmtTimeZoneOffset___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTimeZoneOffset___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtZonedDateTime___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 230, 28, 41, 157, 98, 229, 68)}};
static const lean_ctor_object l_Lean_Fmt_fmtTimeZoneOffset___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTimeZoneOffset___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtTimeZoneOffset___closed__0_value),LEAN_SCALAR_PTR_LITERAL(11, 188, 135, 138, 129, 64, 205, 196)}};
static const lean_object* l_Lean_Fmt_fmtTimeZoneOffset___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTimeZoneOffset___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTimeZoneOffset(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTimeZoneOffset___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZoneOffset___regBuiltin_Lean_Fmt_fmtTimeZoneOffset__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtTimeZoneOffset"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZoneOffset___regBuiltin_Lean_Fmt_fmtTimeZoneOffset__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZoneOffset___regBuiltin_Lean_Fmt_fmtTimeZoneOffset__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZoneOffset___regBuiltin_Lean_Fmt_fmtTimeZoneOffset__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZoneOffset___regBuiltin_Lean_Fmt_fmtTimeZoneOffset__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZoneOffset___regBuiltin_Lean_Fmt_fmtTimeZoneOffset__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZoneOffset___regBuiltin_Lean_Fmt_fmtTimeZoneOffset__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZoneOffset___regBuiltin_Lean_Fmt_fmtTimeZoneOffset__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZoneOffset___regBuiltin_Lean_Fmt_fmtTimeZoneOffset__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(72, 244, 210, 207, 245, 238, 117, 107)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZoneOffset___regBuiltin_Lean_Fmt_fmtTimeZoneOffset__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZoneOffset___regBuiltin_Lean_Fmt_fmtTimeZoneOffset__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZoneOffset___regBuiltin_Lean_Fmt_fmtTimeZoneOffset__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZoneOffset___regBuiltin_Lean_Fmt_fmtTimeZoneOffset__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTimeZone___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "termTimezone(_)"};
static const lean_object* l_Lean_Fmt_fmtTimeZone___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTimeZone___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTimeZone___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtZonedDateTime___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Fmt_fmtTimeZone___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTimeZone___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtZonedDateTime___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 230, 28, 41, 157, 98, 229, 68)}};
static const lean_ctor_object l_Lean_Fmt_fmtTimeZone___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTimeZone___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtTimeZone___closed__0_value),LEAN_SCALAR_PTR_LITERAL(123, 93, 67, 49, 253, 69, 174, 185)}};
static const lean_object* l_Lean_Fmt_fmtTimeZone___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTimeZone___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTimeZone(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTimeZone___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZone___regBuiltin_Lean_Fmt_fmtTimeZone__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtTimeZone"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZone___regBuiltin_Lean_Fmt_fmtTimeZone__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZone___regBuiltin_Lean_Fmt_fmtTimeZone__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZone___regBuiltin_Lean_Fmt_fmtTimeZone__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZone___regBuiltin_Lean_Fmt_fmtTimeZone__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZone___regBuiltin_Lean_Fmt_fmtTimeZone__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZone___regBuiltin_Lean_Fmt_fmtTimeZone__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZone___regBuiltin_Lean_Fmt_fmtTimeZone__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZone___regBuiltin_Lean_Fmt_fmtTimeZone__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(58, 175, 228, 103, 10, 78, 196, 193)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZone___regBuiltin_Lean_Fmt_fmtTimeZone__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZone___regBuiltin_Lean_Fmt_fmtTimeZone__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZone___regBuiltin_Lean_Fmt_fmtTimeZone__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZone___regBuiltin_Lean_Fmt_fmtTimeZone__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtZonedDateTime(lean_object* v_x_11_, lean_object* v_a_12_, lean_object* v_a_13_){
_start:
{
lean_object* v___x_14_; uint8_t v___x_15_; 
v___x_14_ = ((lean_object*)(l_Lean_Fmt_fmtZonedDateTime___closed__3));
lean_inc(v_x_11_);
v___x_15_ = l_Lean_Syntax_isOfKind(v_x_11_, v___x_14_);
if (v___x_15_ == 0)
{
lean_object* v___x_16_; lean_object* v___x_17_; 
lean_dec(v_x_11_);
v___x_16_ = l_Lean_Fmt_Error_partialFormatter;
v___x_17_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_17_, 0, v___x_16_);
lean_ctor_set(v___x_17_, 1, v_a_13_);
return v___x_17_;
}
else
{
lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; uint8_t v___x_21_; 
v___x_18_ = lean_unsigned_to_nat(1u);
v___x_19_ = l_Lean_Syntax_getArg(v_x_11_, v___x_18_);
v___x_20_ = ((lean_object*)(l_Lean_Fmt_fmtZonedDateTime___closed__5));
lean_inc(v___x_19_);
v___x_21_ = l_Lean_Syntax_isOfKind(v___x_19_, v___x_20_);
if (v___x_21_ == 0)
{
lean_object* v___x_22_; lean_object* v___x_23_; 
lean_dec(v___x_19_);
lean_dec(v_x_11_);
v___x_22_ = l_Lean_Fmt_Error_partialFormatter;
v___x_23_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_23_, 0, v___x_22_);
lean_ctor_set(v___x_23_, 1, v_a_13_);
return v___x_23_;
}
else
{
lean_object* v___x_24_; lean_object* v_lbTk_25_; lean_object* v___x_26_; 
v___x_24_ = lean_unsigned_to_nat(0u);
v_lbTk_25_ = l_Lean_Syntax_getArg(v_x_11_, v___x_24_);
v___x_26_ = l_Lean_Fmt_fmt(v_lbTk_25_, v_a_12_, v_a_13_);
if (lean_ptr_tag(v___x_26_) == 0)
{
lean_object* v_a_27_; lean_object* v_a_28_; lean_object* v___x_29_; 
v_a_27_ = lean_ctor_get(v___x_26_, 0);
lean_inc(v_a_27_);
v_a_28_ = lean_ctor_get(v___x_26_, 1);
lean_inc(v_a_28_);
lean_dec_ref_known(v___x_26_, 2);
v___x_29_ = l_Lean_Fmt_fmt(v___x_19_, v_a_12_, v_a_28_);
if (lean_ptr_tag(v___x_29_) == 0)
{
lean_object* v_a_30_; lean_object* v_a_31_; lean_object* v___x_32_; lean_object* v_rbTk_33_; lean_object* v___x_34_; 
v_a_30_ = lean_ctor_get(v___x_29_, 0);
lean_inc(v_a_30_);
v_a_31_ = lean_ctor_get(v___x_29_, 1);
lean_inc(v_a_31_);
lean_dec_ref_known(v___x_29_, 2);
v___x_32_ = lean_unsigned_to_nat(2u);
v_rbTk_33_ = l_Lean_Syntax_getArg(v_x_11_, v___x_32_);
lean_dec(v_x_11_);
v___x_34_ = l_Lean_Fmt_fmt(v_rbTk_33_, v_a_12_, v_a_31_);
if (lean_ptr_tag(v___x_34_) == 0)
{
lean_object* v_a_35_; lean_object* v_a_36_; lean_object* v___x_38_; uint8_t v_isShared_39_; uint8_t v_isSharedCheck_48_; 
v_a_35_ = lean_ctor_get(v___x_34_, 0);
v_a_36_ = lean_ctor_get(v___x_34_, 1);
v_isSharedCheck_48_ = !lean_is_exclusive(v___x_34_);
if (v_isSharedCheck_48_ == 0)
{
v___x_38_ = v___x_34_;
v_isShared_39_ = v_isSharedCheck_48_;
goto v_resetjp_37_;
}
else
{
lean_inc(v_a_36_);
lean_inc(v_a_35_);
lean_dec(v___x_34_);
v___x_38_ = lean_box(0);
v_isShared_39_ = v_isSharedCheck_48_;
goto v_resetjp_37_;
}
v_resetjp_37_:
{
lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_46_; 
v___x_40_ = lean_mk_empty_array_with_capacity(v___x_18_);
lean_inc_ref(v___x_40_);
v___x_41_ = lean_array_push(v___x_40_, v_a_30_);
v___x_42_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_42_, 0, v___x_41_);
v___x_43_ = lean_array_push(v___x_40_, v___x_42_);
v___x_44_ = l_Lean_Fmt_Layouts_metaApplication(v_a_27_, v___x_43_, v_a_35_);
if (v_isShared_39_ == 0)
{
lean_ctor_set(v___x_38_, 0, v___x_44_);
v___x_46_ = v___x_38_;
goto v_reusejp_45_;
}
else
{
lean_object* v_reuseFailAlloc_47_; 
v_reuseFailAlloc_47_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_47_, 0, v___x_44_);
lean_ctor_set(v_reuseFailAlloc_47_, 1, v_a_36_);
v___x_46_ = v_reuseFailAlloc_47_;
goto v_reusejp_45_;
}
v_reusejp_45_:
{
return v___x_46_;
}
}
}
else
{
lean_dec(v_a_30_);
lean_dec(v_a_27_);
return v___x_34_;
}
}
else
{
lean_dec(v_a_27_);
lean_dec(v_x_11_);
return v___x_29_;
}
}
else
{
lean_dec(v___x_19_);
lean_dec(v_x_11_);
return v___x_26_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtZonedDateTime___boxed(lean_object* v_x_49_, lean_object* v_a_50_, lean_object* v_a_51_){
_start:
{
lean_object* v_res_52_; 
v_res_52_ = l_Lean_Fmt_fmtZonedDateTime(v_x_49_, v_a_50_, v_a_51_);
lean_dec_ref(v_a_50_);
return v_res_52_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1(){
_start:
{
lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; 
v___x_61_ = l_Lean_Fmt_fmtAttribute;
v___x_62_ = ((lean_object*)(l_Lean_Fmt_fmtZonedDateTime___closed__3));
v___x_63_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___closed__3));
v___x_64_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtZonedDateTime___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_61_, v___x_62_, v___x_63_, v___x_64_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___boxed(lean_object* v_a_67_){
_start:
{
lean_object* v_res_68_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1();
v_res_68_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_68_, 0, _res.v0);
}
return v_res_68_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtZonedDateTimeWithTimeZone(lean_object* v_x_74_, lean_object* v_a_75_, lean_object* v_a_76_){
_start:
{
lean_object* v___x_77_; uint8_t v___x_78_; 
v___x_77_ = ((lean_object*)(l_Lean_Fmt_fmtZonedDateTimeWithTimeZone___closed__1));
lean_inc(v_x_74_);
v___x_78_ = l_Lean_Syntax_isOfKind(v_x_74_, v___x_77_);
if (v___x_78_ == 0)
{
lean_object* v___x_79_; lean_object* v___x_80_; 
lean_dec(v_x_74_);
v___x_79_ = l_Lean_Fmt_Error_partialFormatter;
v___x_80_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_80_, 0, v___x_79_);
lean_ctor_set(v___x_80_, 1, v_a_76_);
return v___x_80_;
}
else
{
lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; uint8_t v___x_84_; 
v___x_81_ = lean_unsigned_to_nat(1u);
v___x_82_ = l_Lean_Syntax_getArg(v_x_74_, v___x_81_);
v___x_83_ = ((lean_object*)(l_Lean_Fmt_fmtZonedDateTime___closed__5));
lean_inc(v___x_82_);
v___x_84_ = l_Lean_Syntax_isOfKind(v___x_82_, v___x_83_);
if (v___x_84_ == 0)
{
lean_object* v___x_85_; lean_object* v___x_86_; 
lean_dec(v___x_82_);
lean_dec(v_x_74_);
v___x_85_ = l_Lean_Fmt_Error_partialFormatter;
v___x_86_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_86_, 0, v___x_85_);
lean_ctor_set(v___x_86_, 1, v_a_76_);
return v___x_86_;
}
else
{
lean_object* v___x_87_; lean_object* v_lbTk_88_; lean_object* v___x_89_; 
v___x_87_ = lean_unsigned_to_nat(0u);
v_lbTk_88_ = l_Lean_Syntax_getArg(v_x_74_, v___x_87_);
v___x_89_ = l_Lean_Fmt_fmt(v_lbTk_88_, v_a_75_, v_a_76_);
if (lean_ptr_tag(v___x_89_) == 0)
{
lean_object* v_a_90_; lean_object* v_a_91_; lean_object* v___x_92_; 
v_a_90_ = lean_ctor_get(v___x_89_, 0);
lean_inc(v_a_90_);
v_a_91_ = lean_ctor_get(v___x_89_, 1);
lean_inc(v_a_91_);
lean_dec_ref_known(v___x_89_, 2);
v___x_92_ = l_Lean_Fmt_fmt(v___x_82_, v_a_75_, v_a_91_);
if (lean_ptr_tag(v___x_92_) == 0)
{
lean_object* v_a_93_; lean_object* v_a_94_; lean_object* v___x_95_; lean_object* v_commaTk_96_; lean_object* v___x_97_; 
v_a_93_ = lean_ctor_get(v___x_92_, 0);
lean_inc(v_a_93_);
v_a_94_ = lean_ctor_get(v___x_92_, 1);
lean_inc(v_a_94_);
lean_dec_ref_known(v___x_92_, 2);
v___x_95_ = lean_unsigned_to_nat(2u);
v_commaTk_96_ = l_Lean_Syntax_getArg(v_x_74_, v___x_95_);
v___x_97_ = l_Lean_Fmt_fmt(v_commaTk_96_, v_a_75_, v_a_94_);
if (lean_ptr_tag(v___x_97_) == 0)
{
lean_object* v_a_98_; lean_object* v_a_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; 
v_a_98_ = lean_ctor_get(v___x_97_, 0);
lean_inc(v_a_98_);
v_a_99_ = lean_ctor_get(v___x_97_, 1);
lean_inc(v_a_99_);
lean_dec_ref_known(v___x_97_, 2);
v___x_100_ = lean_unsigned_to_nat(3u);
v___x_101_ = l_Lean_Syntax_getArg(v_x_74_, v___x_100_);
v___x_102_ = l_Lean_Fmt_fmt(v___x_101_, v_a_75_, v_a_99_);
if (lean_ptr_tag(v___x_102_) == 0)
{
lean_object* v_a_103_; lean_object* v_a_104_; lean_object* v___x_105_; lean_object* v_rbTk_106_; lean_object* v___x_107_; 
v_a_103_ = lean_ctor_get(v___x_102_, 0);
lean_inc(v_a_103_);
v_a_104_ = lean_ctor_get(v___x_102_, 1);
lean_inc(v_a_104_);
lean_dec_ref_known(v___x_102_, 2);
v___x_105_ = lean_unsigned_to_nat(4u);
v_rbTk_106_ = l_Lean_Syntax_getArg(v_x_74_, v___x_105_);
lean_dec(v_x_74_);
v___x_107_ = l_Lean_Fmt_fmt(v_rbTk_106_, v_a_75_, v_a_104_);
if (lean_ptr_tag(v___x_107_) == 0)
{
lean_object* v_a_108_; lean_object* v_a_109_; lean_object* v___x_111_; uint8_t v_isShared_112_; uint8_t v_isSharedCheck_127_; 
v_a_108_ = lean_ctor_get(v___x_107_, 0);
v_a_109_ = lean_ctor_get(v___x_107_, 1);
v_isSharedCheck_127_ = !lean_is_exclusive(v___x_107_);
if (v_isSharedCheck_127_ == 0)
{
v___x_111_ = v___x_107_;
v_isShared_112_ = v_isSharedCheck_127_;
goto v_resetjp_110_;
}
else
{
lean_inc(v_a_109_);
lean_inc(v_a_108_);
lean_dec(v___x_107_);
v___x_111_ = lean_box(0);
v_isShared_112_ = v_isSharedCheck_127_;
goto v_resetjp_110_;
}
v_resetjp_110_:
{
lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_125_; 
v___x_113_ = lean_mk_empty_array_with_capacity(v___x_81_);
lean_inc_ref(v___x_113_);
v___x_114_ = lean_array_push(v___x_113_, v_a_93_);
v___x_115_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_115_, 0, v___x_114_);
v___x_116_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_116_, 0, v_a_98_);
v___x_117_ = lean_array_push(v___x_113_, v_a_103_);
v___x_118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_118_, 0, v___x_117_);
v___x_119_ = lean_mk_empty_array_with_capacity(v___x_100_);
v___x_120_ = lean_array_push(v___x_119_, v___x_115_);
v___x_121_ = lean_array_push(v___x_120_, v___x_116_);
v___x_122_ = lean_array_push(v___x_121_, v___x_118_);
v___x_123_ = l_Lean_Fmt_Layouts_metaApplication(v_a_90_, v___x_122_, v_a_108_);
if (v_isShared_112_ == 0)
{
lean_ctor_set(v___x_111_, 0, v___x_123_);
v___x_125_ = v___x_111_;
goto v_reusejp_124_;
}
else
{
lean_object* v_reuseFailAlloc_126_; 
v_reuseFailAlloc_126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_126_, 0, v___x_123_);
lean_ctor_set(v_reuseFailAlloc_126_, 1, v_a_109_);
v___x_125_ = v_reuseFailAlloc_126_;
goto v_reusejp_124_;
}
v_reusejp_124_:
{
return v___x_125_;
}
}
}
else
{
lean_dec(v_a_103_);
lean_dec(v_a_98_);
lean_dec(v_a_93_);
lean_dec(v_a_90_);
return v___x_107_;
}
}
else
{
lean_dec(v_a_98_);
lean_dec(v_a_93_);
lean_dec(v_a_90_);
lean_dec(v_x_74_);
return v___x_102_;
}
}
else
{
lean_dec(v_a_93_);
lean_dec(v_a_90_);
lean_dec(v_x_74_);
return v___x_97_;
}
}
else
{
lean_dec(v_a_90_);
lean_dec(v_x_74_);
return v___x_92_;
}
}
else
{
lean_dec(v___x_82_);
lean_dec(v_x_74_);
return v___x_89_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtZonedDateTimeWithTimeZone___boxed(lean_object* v_x_128_, lean_object* v_a_129_, lean_object* v_a_130_){
_start:
{
lean_object* v_res_131_; 
v_res_131_ = l_Lean_Fmt_fmtZonedDateTimeWithTimeZone(v_x_128_, v_a_129_, v_a_130_);
lean_dec_ref(v_a_129_);
return v_res_131_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTimeWithTimeZone___regBuiltin_Lean_Fmt_fmtZonedDateTimeWithTimeZone__1(){
_start:
{
lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; 
v___x_138_ = l_Lean_Fmt_fmtAttribute;
v___x_139_ = ((lean_object*)(l_Lean_Fmt_fmtZonedDateTimeWithTimeZone___closed__1));
v___x_140_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTimeWithTimeZone___regBuiltin_Lean_Fmt_fmtZonedDateTimeWithTimeZone__1___closed__1));
v___x_141_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtZonedDateTimeWithTimeZone___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_138_, v___x_139_, v___x_140_, v___x_141_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTimeWithTimeZone___regBuiltin_Lean_Fmt_fmtZonedDateTimeWithTimeZone__1___boxed(lean_object* v_a_144_){
_start:
{
lean_object* v_res_145_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTimeWithTimeZone___regBuiltin_Lean_Fmt_fmtZonedDateTimeWithTimeZone__1();
v_res_145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_145_, 0, _res.v0);
}
return v_res_145_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPlainDateTime(lean_object* v_x_151_, lean_object* v_a_152_, lean_object* v_a_153_){
_start:
{
lean_object* v___x_154_; uint8_t v___x_155_; 
v___x_154_ = ((lean_object*)(l_Lean_Fmt_fmtPlainDateTime___closed__1));
lean_inc(v_x_151_);
v___x_155_ = l_Lean_Syntax_isOfKind(v_x_151_, v___x_154_);
if (v___x_155_ == 0)
{
lean_object* v___x_156_; lean_object* v___x_157_; 
lean_dec(v_x_151_);
v___x_156_ = l_Lean_Fmt_Error_partialFormatter;
v___x_157_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_157_, 0, v___x_156_);
lean_ctor_set(v___x_157_, 1, v_a_153_);
return v___x_157_;
}
else
{
lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; uint8_t v___x_161_; 
v___x_158_ = lean_unsigned_to_nat(1u);
v___x_159_ = l_Lean_Syntax_getArg(v_x_151_, v___x_158_);
v___x_160_ = ((lean_object*)(l_Lean_Fmt_fmtZonedDateTime___closed__5));
lean_inc(v___x_159_);
v___x_161_ = l_Lean_Syntax_isOfKind(v___x_159_, v___x_160_);
if (v___x_161_ == 0)
{
lean_object* v___x_162_; lean_object* v___x_163_; 
lean_dec(v___x_159_);
lean_dec(v_x_151_);
v___x_162_ = l_Lean_Fmt_Error_partialFormatter;
v___x_163_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_163_, 0, v___x_162_);
lean_ctor_set(v___x_163_, 1, v_a_153_);
return v___x_163_;
}
else
{
lean_object* v___x_164_; lean_object* v_lbTk_165_; lean_object* v___x_166_; 
v___x_164_ = lean_unsigned_to_nat(0u);
v_lbTk_165_ = l_Lean_Syntax_getArg(v_x_151_, v___x_164_);
v___x_166_ = l_Lean_Fmt_fmt(v_lbTk_165_, v_a_152_, v_a_153_);
if (lean_ptr_tag(v___x_166_) == 0)
{
lean_object* v_a_167_; lean_object* v_a_168_; lean_object* v___x_169_; 
v_a_167_ = lean_ctor_get(v___x_166_, 0);
lean_inc(v_a_167_);
v_a_168_ = lean_ctor_get(v___x_166_, 1);
lean_inc(v_a_168_);
lean_dec_ref_known(v___x_166_, 2);
v___x_169_ = l_Lean_Fmt_fmt(v___x_159_, v_a_152_, v_a_168_);
if (lean_ptr_tag(v___x_169_) == 0)
{
lean_object* v_a_170_; lean_object* v_a_171_; lean_object* v___x_172_; lean_object* v_rbTk_173_; lean_object* v___x_174_; 
v_a_170_ = lean_ctor_get(v___x_169_, 0);
lean_inc(v_a_170_);
v_a_171_ = lean_ctor_get(v___x_169_, 1);
lean_inc(v_a_171_);
lean_dec_ref_known(v___x_169_, 2);
v___x_172_ = lean_unsigned_to_nat(2u);
v_rbTk_173_ = l_Lean_Syntax_getArg(v_x_151_, v___x_172_);
lean_dec(v_x_151_);
v___x_174_ = l_Lean_Fmt_fmt(v_rbTk_173_, v_a_152_, v_a_171_);
if (lean_ptr_tag(v___x_174_) == 0)
{
lean_object* v_a_175_; lean_object* v_a_176_; lean_object* v___x_178_; uint8_t v_isShared_179_; uint8_t v_isSharedCheck_188_; 
v_a_175_ = lean_ctor_get(v___x_174_, 0);
v_a_176_ = lean_ctor_get(v___x_174_, 1);
v_isSharedCheck_188_ = !lean_is_exclusive(v___x_174_);
if (v_isSharedCheck_188_ == 0)
{
v___x_178_ = v___x_174_;
v_isShared_179_ = v_isSharedCheck_188_;
goto v_resetjp_177_;
}
else
{
lean_inc(v_a_176_);
lean_inc(v_a_175_);
lean_dec(v___x_174_);
v___x_178_ = lean_box(0);
v_isShared_179_ = v_isSharedCheck_188_;
goto v_resetjp_177_;
}
v_resetjp_177_:
{
lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_186_; 
v___x_180_ = lean_mk_empty_array_with_capacity(v___x_158_);
lean_inc_ref(v___x_180_);
v___x_181_ = lean_array_push(v___x_180_, v_a_170_);
v___x_182_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_182_, 0, v___x_181_);
v___x_183_ = lean_array_push(v___x_180_, v___x_182_);
v___x_184_ = l_Lean_Fmt_Layouts_metaApplication(v_a_167_, v___x_183_, v_a_175_);
if (v_isShared_179_ == 0)
{
lean_ctor_set(v___x_178_, 0, v___x_184_);
v___x_186_ = v___x_178_;
goto v_reusejp_185_;
}
else
{
lean_object* v_reuseFailAlloc_187_; 
v_reuseFailAlloc_187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_187_, 0, v___x_184_);
lean_ctor_set(v_reuseFailAlloc_187_, 1, v_a_176_);
v___x_186_ = v_reuseFailAlloc_187_;
goto v_reusejp_185_;
}
v_reusejp_185_:
{
return v___x_186_;
}
}
}
else
{
lean_dec(v_a_170_);
lean_dec(v_a_167_);
return v___x_174_;
}
}
else
{
lean_dec(v_a_167_);
lean_dec(v_x_151_);
return v___x_169_;
}
}
else
{
lean_dec(v___x_159_);
lean_dec(v_x_151_);
return v___x_166_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPlainDateTime___boxed(lean_object* v_x_189_, lean_object* v_a_190_, lean_object* v_a_191_){
_start:
{
lean_object* v_res_192_; 
v_res_192_ = l_Lean_Fmt_fmtPlainDateTime(v_x_189_, v_a_190_, v_a_191_);
lean_dec_ref(v_a_190_);
return v_res_192_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDateTime___regBuiltin_Lean_Fmt_fmtPlainDateTime__1(){
_start:
{
lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; 
v___x_199_ = l_Lean_Fmt_fmtAttribute;
v___x_200_ = ((lean_object*)(l_Lean_Fmt_fmtPlainDateTime___closed__1));
v___x_201_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDateTime___regBuiltin_Lean_Fmt_fmtPlainDateTime__1___closed__1));
v___x_202_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtPlainDateTime___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_199_, v___x_200_, v___x_201_, v___x_202_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDateTime___regBuiltin_Lean_Fmt_fmtPlainDateTime__1___boxed(lean_object* v_a_205_){
_start:
{
lean_object* v_res_206_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDateTime___regBuiltin_Lean_Fmt_fmtPlainDateTime__1();
v_res_206_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_206_, 0, _res.v0);
}
return v_res_206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPlainDate(lean_object* v_x_212_, lean_object* v_a_213_, lean_object* v_a_214_){
_start:
{
lean_object* v___x_215_; uint8_t v___x_216_; 
v___x_215_ = ((lean_object*)(l_Lean_Fmt_fmtPlainDate___closed__1));
lean_inc(v_x_212_);
v___x_216_ = l_Lean_Syntax_isOfKind(v_x_212_, v___x_215_);
if (v___x_216_ == 0)
{
lean_object* v___x_217_; lean_object* v___x_218_; 
lean_dec(v_x_212_);
v___x_217_ = l_Lean_Fmt_Error_partialFormatter;
v___x_218_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_218_, 0, v___x_217_);
lean_ctor_set(v___x_218_, 1, v_a_214_);
return v___x_218_;
}
else
{
lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; uint8_t v___x_222_; 
v___x_219_ = lean_unsigned_to_nat(1u);
v___x_220_ = l_Lean_Syntax_getArg(v_x_212_, v___x_219_);
v___x_221_ = ((lean_object*)(l_Lean_Fmt_fmtZonedDateTime___closed__5));
lean_inc(v___x_220_);
v___x_222_ = l_Lean_Syntax_isOfKind(v___x_220_, v___x_221_);
if (v___x_222_ == 0)
{
lean_object* v___x_223_; lean_object* v___x_224_; 
lean_dec(v___x_220_);
lean_dec(v_x_212_);
v___x_223_ = l_Lean_Fmt_Error_partialFormatter;
v___x_224_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_224_, 0, v___x_223_);
lean_ctor_set(v___x_224_, 1, v_a_214_);
return v___x_224_;
}
else
{
lean_object* v___x_225_; lean_object* v_lbTk_226_; lean_object* v___x_227_; 
v___x_225_ = lean_unsigned_to_nat(0u);
v_lbTk_226_ = l_Lean_Syntax_getArg(v_x_212_, v___x_225_);
v___x_227_ = l_Lean_Fmt_fmt(v_lbTk_226_, v_a_213_, v_a_214_);
if (lean_ptr_tag(v___x_227_) == 0)
{
lean_object* v_a_228_; lean_object* v_a_229_; lean_object* v___x_230_; 
v_a_228_ = lean_ctor_get(v___x_227_, 0);
lean_inc(v_a_228_);
v_a_229_ = lean_ctor_get(v___x_227_, 1);
lean_inc(v_a_229_);
lean_dec_ref_known(v___x_227_, 2);
v___x_230_ = l_Lean_Fmt_fmt(v___x_220_, v_a_213_, v_a_229_);
if (lean_ptr_tag(v___x_230_) == 0)
{
lean_object* v_a_231_; lean_object* v_a_232_; lean_object* v___x_233_; lean_object* v_rbTk_234_; lean_object* v___x_235_; 
v_a_231_ = lean_ctor_get(v___x_230_, 0);
lean_inc(v_a_231_);
v_a_232_ = lean_ctor_get(v___x_230_, 1);
lean_inc(v_a_232_);
lean_dec_ref_known(v___x_230_, 2);
v___x_233_ = lean_unsigned_to_nat(2u);
v_rbTk_234_ = l_Lean_Syntax_getArg(v_x_212_, v___x_233_);
lean_dec(v_x_212_);
v___x_235_ = l_Lean_Fmt_fmt(v_rbTk_234_, v_a_213_, v_a_232_);
if (lean_ptr_tag(v___x_235_) == 0)
{
lean_object* v_a_236_; lean_object* v_a_237_; lean_object* v___x_239_; uint8_t v_isShared_240_; uint8_t v_isSharedCheck_249_; 
v_a_236_ = lean_ctor_get(v___x_235_, 0);
v_a_237_ = lean_ctor_get(v___x_235_, 1);
v_isSharedCheck_249_ = !lean_is_exclusive(v___x_235_);
if (v_isSharedCheck_249_ == 0)
{
v___x_239_ = v___x_235_;
v_isShared_240_ = v_isSharedCheck_249_;
goto v_resetjp_238_;
}
else
{
lean_inc(v_a_237_);
lean_inc(v_a_236_);
lean_dec(v___x_235_);
v___x_239_ = lean_box(0);
v_isShared_240_ = v_isSharedCheck_249_;
goto v_resetjp_238_;
}
v_resetjp_238_:
{
lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_247_; 
v___x_241_ = lean_mk_empty_array_with_capacity(v___x_219_);
lean_inc_ref(v___x_241_);
v___x_242_ = lean_array_push(v___x_241_, v_a_231_);
v___x_243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_243_, 0, v___x_242_);
v___x_244_ = lean_array_push(v___x_241_, v___x_243_);
v___x_245_ = l_Lean_Fmt_Layouts_metaApplication(v_a_228_, v___x_244_, v_a_236_);
if (v_isShared_240_ == 0)
{
lean_ctor_set(v___x_239_, 0, v___x_245_);
v___x_247_ = v___x_239_;
goto v_reusejp_246_;
}
else
{
lean_object* v_reuseFailAlloc_248_; 
v_reuseFailAlloc_248_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_248_, 0, v___x_245_);
lean_ctor_set(v_reuseFailAlloc_248_, 1, v_a_237_);
v___x_247_ = v_reuseFailAlloc_248_;
goto v_reusejp_246_;
}
v_reusejp_246_:
{
return v___x_247_;
}
}
}
else
{
lean_dec(v_a_231_);
lean_dec(v_a_228_);
return v___x_235_;
}
}
else
{
lean_dec(v_a_228_);
lean_dec(v_x_212_);
return v___x_230_;
}
}
else
{
lean_dec(v___x_220_);
lean_dec(v_x_212_);
return v___x_227_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPlainDate___boxed(lean_object* v_x_250_, lean_object* v_a_251_, lean_object* v_a_252_){
_start:
{
lean_object* v_res_253_; 
v_res_253_ = l_Lean_Fmt_fmtPlainDate(v_x_250_, v_a_251_, v_a_252_);
lean_dec_ref(v_a_251_);
return v_res_253_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDate___regBuiltin_Lean_Fmt_fmtPlainDate__1(){
_start:
{
lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; 
v___x_260_ = l_Lean_Fmt_fmtAttribute;
v___x_261_ = ((lean_object*)(l_Lean_Fmt_fmtPlainDate___closed__1));
v___x_262_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDate___regBuiltin_Lean_Fmt_fmtPlainDate__1___closed__1));
v___x_263_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtPlainDate___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_260_, v___x_261_, v___x_262_, v___x_263_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDate___regBuiltin_Lean_Fmt_fmtPlainDate__1___boxed(lean_object* v_a_266_){
_start:
{
lean_object* v_res_267_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDate___regBuiltin_Lean_Fmt_fmtPlainDate__1();
v_res_267_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_267_, 0, _res.v0);
}
return v_res_267_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPlainTime(lean_object* v_x_273_, lean_object* v_a_274_, lean_object* v_a_275_){
_start:
{
lean_object* v___x_276_; uint8_t v___x_277_; 
v___x_276_ = ((lean_object*)(l_Lean_Fmt_fmtPlainTime___closed__1));
lean_inc(v_x_273_);
v___x_277_ = l_Lean_Syntax_isOfKind(v_x_273_, v___x_276_);
if (v___x_277_ == 0)
{
lean_object* v___x_278_; lean_object* v___x_279_; 
lean_dec(v_x_273_);
v___x_278_ = l_Lean_Fmt_Error_partialFormatter;
v___x_279_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_279_, 0, v___x_278_);
lean_ctor_set(v___x_279_, 1, v_a_275_);
return v___x_279_;
}
else
{
lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; uint8_t v___x_283_; 
v___x_280_ = lean_unsigned_to_nat(1u);
v___x_281_ = l_Lean_Syntax_getArg(v_x_273_, v___x_280_);
v___x_282_ = ((lean_object*)(l_Lean_Fmt_fmtZonedDateTime___closed__5));
lean_inc(v___x_281_);
v___x_283_ = l_Lean_Syntax_isOfKind(v___x_281_, v___x_282_);
if (v___x_283_ == 0)
{
lean_object* v___x_284_; lean_object* v___x_285_; 
lean_dec(v___x_281_);
lean_dec(v_x_273_);
v___x_284_ = l_Lean_Fmt_Error_partialFormatter;
v___x_285_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_285_, 0, v___x_284_);
lean_ctor_set(v___x_285_, 1, v_a_275_);
return v___x_285_;
}
else
{
lean_object* v___x_286_; lean_object* v_lbTk_287_; lean_object* v___x_288_; 
v___x_286_ = lean_unsigned_to_nat(0u);
v_lbTk_287_ = l_Lean_Syntax_getArg(v_x_273_, v___x_286_);
v___x_288_ = l_Lean_Fmt_fmt(v_lbTk_287_, v_a_274_, v_a_275_);
if (lean_ptr_tag(v___x_288_) == 0)
{
lean_object* v_a_289_; lean_object* v_a_290_; lean_object* v___x_291_; 
v_a_289_ = lean_ctor_get(v___x_288_, 0);
lean_inc(v_a_289_);
v_a_290_ = lean_ctor_get(v___x_288_, 1);
lean_inc(v_a_290_);
lean_dec_ref_known(v___x_288_, 2);
v___x_291_ = l_Lean_Fmt_fmt(v___x_281_, v_a_274_, v_a_290_);
if (lean_ptr_tag(v___x_291_) == 0)
{
lean_object* v_a_292_; lean_object* v_a_293_; lean_object* v___x_294_; lean_object* v_rbTk_295_; lean_object* v___x_296_; 
v_a_292_ = lean_ctor_get(v___x_291_, 0);
lean_inc(v_a_292_);
v_a_293_ = lean_ctor_get(v___x_291_, 1);
lean_inc(v_a_293_);
lean_dec_ref_known(v___x_291_, 2);
v___x_294_ = lean_unsigned_to_nat(2u);
v_rbTk_295_ = l_Lean_Syntax_getArg(v_x_273_, v___x_294_);
lean_dec(v_x_273_);
v___x_296_ = l_Lean_Fmt_fmt(v_rbTk_295_, v_a_274_, v_a_293_);
if (lean_ptr_tag(v___x_296_) == 0)
{
lean_object* v_a_297_; lean_object* v_a_298_; lean_object* v___x_300_; uint8_t v_isShared_301_; uint8_t v_isSharedCheck_310_; 
v_a_297_ = lean_ctor_get(v___x_296_, 0);
v_a_298_ = lean_ctor_get(v___x_296_, 1);
v_isSharedCheck_310_ = !lean_is_exclusive(v___x_296_);
if (v_isSharedCheck_310_ == 0)
{
v___x_300_ = v___x_296_;
v_isShared_301_ = v_isSharedCheck_310_;
goto v_resetjp_299_;
}
else
{
lean_inc(v_a_298_);
lean_inc(v_a_297_);
lean_dec(v___x_296_);
v___x_300_ = lean_box(0);
v_isShared_301_ = v_isSharedCheck_310_;
goto v_resetjp_299_;
}
v_resetjp_299_:
{
lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_308_; 
v___x_302_ = lean_mk_empty_array_with_capacity(v___x_280_);
lean_inc_ref(v___x_302_);
v___x_303_ = lean_array_push(v___x_302_, v_a_292_);
v___x_304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_304_, 0, v___x_303_);
v___x_305_ = lean_array_push(v___x_302_, v___x_304_);
v___x_306_ = l_Lean_Fmt_Layouts_metaApplication(v_a_289_, v___x_305_, v_a_297_);
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 0, v___x_306_);
v___x_308_ = v___x_300_;
goto v_reusejp_307_;
}
else
{
lean_object* v_reuseFailAlloc_309_; 
v_reuseFailAlloc_309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_309_, 0, v___x_306_);
lean_ctor_set(v_reuseFailAlloc_309_, 1, v_a_298_);
v___x_308_ = v_reuseFailAlloc_309_;
goto v_reusejp_307_;
}
v_reusejp_307_:
{
return v___x_308_;
}
}
}
else
{
lean_dec(v_a_292_);
lean_dec(v_a_289_);
return v___x_296_;
}
}
else
{
lean_dec(v_a_289_);
lean_dec(v_x_273_);
return v___x_291_;
}
}
else
{
lean_dec(v___x_281_);
lean_dec(v_x_273_);
return v___x_288_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPlainTime___boxed(lean_object* v_x_311_, lean_object* v_a_312_, lean_object* v_a_313_){
_start:
{
lean_object* v_res_314_; 
v_res_314_ = l_Lean_Fmt_fmtPlainTime(v_x_311_, v_a_312_, v_a_313_);
lean_dec_ref(v_a_312_);
return v_res_314_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainTime___regBuiltin_Lean_Fmt_fmtPlainTime__1(){
_start:
{
lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; 
v___x_321_ = l_Lean_Fmt_fmtAttribute;
v___x_322_ = ((lean_object*)(l_Lean_Fmt_fmtPlainTime___closed__1));
v___x_323_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainTime___regBuiltin_Lean_Fmt_fmtPlainTime__1___closed__1));
v___x_324_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtPlainTime___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_321_, v___x_322_, v___x_323_, v___x_324_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainTime___regBuiltin_Lean_Fmt_fmtPlainTime__1___boxed(lean_object* v_a_327_){
_start:
{
lean_object* v_res_328_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainTime___regBuiltin_Lean_Fmt_fmtPlainTime__1();
v_res_328_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_328_, 0, _res.v0);
}
return v_res_328_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTimeZoneOffset(lean_object* v_x_334_, lean_object* v_a_335_, lean_object* v_a_336_){
_start:
{
lean_object* v___x_337_; uint8_t v___x_338_; 
v___x_337_ = ((lean_object*)(l_Lean_Fmt_fmtTimeZoneOffset___closed__1));
lean_inc(v_x_334_);
v___x_338_ = l_Lean_Syntax_isOfKind(v_x_334_, v___x_337_);
if (v___x_338_ == 0)
{
lean_object* v___x_339_; lean_object* v___x_340_; 
lean_dec(v_x_334_);
v___x_339_ = l_Lean_Fmt_Error_partialFormatter;
v___x_340_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_340_, 0, v___x_339_);
lean_ctor_set(v___x_340_, 1, v_a_336_);
return v___x_340_;
}
else
{
lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; uint8_t v___x_344_; 
v___x_341_ = lean_unsigned_to_nat(1u);
v___x_342_ = l_Lean_Syntax_getArg(v_x_334_, v___x_341_);
v___x_343_ = ((lean_object*)(l_Lean_Fmt_fmtZonedDateTime___closed__5));
lean_inc(v___x_342_);
v___x_344_ = l_Lean_Syntax_isOfKind(v___x_342_, v___x_343_);
if (v___x_344_ == 0)
{
lean_object* v___x_345_; lean_object* v___x_346_; 
lean_dec(v___x_342_);
lean_dec(v_x_334_);
v___x_345_ = l_Lean_Fmt_Error_partialFormatter;
v___x_346_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_346_, 0, v___x_345_);
lean_ctor_set(v___x_346_, 1, v_a_336_);
return v___x_346_;
}
else
{
lean_object* v___x_347_; lean_object* v_lbTk_348_; lean_object* v___x_349_; 
v___x_347_ = lean_unsigned_to_nat(0u);
v_lbTk_348_ = l_Lean_Syntax_getArg(v_x_334_, v___x_347_);
v___x_349_ = l_Lean_Fmt_fmt(v_lbTk_348_, v_a_335_, v_a_336_);
if (lean_ptr_tag(v___x_349_) == 0)
{
lean_object* v_a_350_; lean_object* v_a_351_; lean_object* v___x_352_; 
v_a_350_ = lean_ctor_get(v___x_349_, 0);
lean_inc(v_a_350_);
v_a_351_ = lean_ctor_get(v___x_349_, 1);
lean_inc(v_a_351_);
lean_dec_ref_known(v___x_349_, 2);
v___x_352_ = l_Lean_Fmt_fmt(v___x_342_, v_a_335_, v_a_351_);
if (lean_ptr_tag(v___x_352_) == 0)
{
lean_object* v_a_353_; lean_object* v_a_354_; lean_object* v___x_355_; lean_object* v_rbTk_356_; lean_object* v___x_357_; 
v_a_353_ = lean_ctor_get(v___x_352_, 0);
lean_inc(v_a_353_);
v_a_354_ = lean_ctor_get(v___x_352_, 1);
lean_inc(v_a_354_);
lean_dec_ref_known(v___x_352_, 2);
v___x_355_ = lean_unsigned_to_nat(2u);
v_rbTk_356_ = l_Lean_Syntax_getArg(v_x_334_, v___x_355_);
lean_dec(v_x_334_);
v___x_357_ = l_Lean_Fmt_fmt(v_rbTk_356_, v_a_335_, v_a_354_);
if (lean_ptr_tag(v___x_357_) == 0)
{
lean_object* v_a_358_; lean_object* v_a_359_; lean_object* v___x_361_; uint8_t v_isShared_362_; uint8_t v_isSharedCheck_371_; 
v_a_358_ = lean_ctor_get(v___x_357_, 0);
v_a_359_ = lean_ctor_get(v___x_357_, 1);
v_isSharedCheck_371_ = !lean_is_exclusive(v___x_357_);
if (v_isSharedCheck_371_ == 0)
{
v___x_361_ = v___x_357_;
v_isShared_362_ = v_isSharedCheck_371_;
goto v_resetjp_360_;
}
else
{
lean_inc(v_a_359_);
lean_inc(v_a_358_);
lean_dec(v___x_357_);
v___x_361_ = lean_box(0);
v_isShared_362_ = v_isSharedCheck_371_;
goto v_resetjp_360_;
}
v_resetjp_360_:
{
lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_369_; 
v___x_363_ = lean_mk_empty_array_with_capacity(v___x_341_);
lean_inc_ref(v___x_363_);
v___x_364_ = lean_array_push(v___x_363_, v_a_353_);
v___x_365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_365_, 0, v___x_364_);
v___x_366_ = lean_array_push(v___x_363_, v___x_365_);
v___x_367_ = l_Lean_Fmt_Layouts_metaApplication(v_a_350_, v___x_366_, v_a_358_);
if (v_isShared_362_ == 0)
{
lean_ctor_set(v___x_361_, 0, v___x_367_);
v___x_369_ = v___x_361_;
goto v_reusejp_368_;
}
else
{
lean_object* v_reuseFailAlloc_370_; 
v_reuseFailAlloc_370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_370_, 0, v___x_367_);
lean_ctor_set(v_reuseFailAlloc_370_, 1, v_a_359_);
v___x_369_ = v_reuseFailAlloc_370_;
goto v_reusejp_368_;
}
v_reusejp_368_:
{
return v___x_369_;
}
}
}
else
{
lean_dec(v_a_353_);
lean_dec(v_a_350_);
return v___x_357_;
}
}
else
{
lean_dec(v_a_350_);
lean_dec(v_x_334_);
return v___x_352_;
}
}
else
{
lean_dec(v___x_342_);
lean_dec(v_x_334_);
return v___x_349_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTimeZoneOffset___boxed(lean_object* v_x_372_, lean_object* v_a_373_, lean_object* v_a_374_){
_start:
{
lean_object* v_res_375_; 
v_res_375_ = l_Lean_Fmt_fmtTimeZoneOffset(v_x_372_, v_a_373_, v_a_374_);
lean_dec_ref(v_a_373_);
return v_res_375_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZoneOffset___regBuiltin_Lean_Fmt_fmtTimeZoneOffset__1(){
_start:
{
lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; 
v___x_382_ = l_Lean_Fmt_fmtAttribute;
v___x_383_ = ((lean_object*)(l_Lean_Fmt_fmtTimeZoneOffset___closed__1));
v___x_384_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZoneOffset___regBuiltin_Lean_Fmt_fmtTimeZoneOffset__1___closed__1));
v___x_385_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTimeZoneOffset___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_382_, v___x_383_, v___x_384_, v___x_385_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZoneOffset___regBuiltin_Lean_Fmt_fmtTimeZoneOffset__1___boxed(lean_object* v_a_388_){
_start:
{
lean_object* v_res_389_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZoneOffset___regBuiltin_Lean_Fmt_fmtTimeZoneOffset__1();
v_res_389_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_389_, 0, _res.v0);
}
return v_res_389_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTimeZone(lean_object* v_x_395_, lean_object* v_a_396_, lean_object* v_a_397_){
_start:
{
lean_object* v___x_398_; uint8_t v___x_399_; 
v___x_398_ = ((lean_object*)(l_Lean_Fmt_fmtTimeZone___closed__1));
lean_inc(v_x_395_);
v___x_399_ = l_Lean_Syntax_isOfKind(v_x_395_, v___x_398_);
if (v___x_399_ == 0)
{
lean_object* v___x_400_; lean_object* v___x_401_; 
lean_dec(v_x_395_);
v___x_400_ = l_Lean_Fmt_Error_partialFormatter;
v___x_401_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_401_, 0, v___x_400_);
lean_ctor_set(v___x_401_, 1, v_a_397_);
return v___x_401_;
}
else
{
lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; uint8_t v___x_405_; 
v___x_402_ = lean_unsigned_to_nat(1u);
v___x_403_ = l_Lean_Syntax_getArg(v_x_395_, v___x_402_);
v___x_404_ = ((lean_object*)(l_Lean_Fmt_fmtZonedDateTime___closed__5));
lean_inc(v___x_403_);
v___x_405_ = l_Lean_Syntax_isOfKind(v___x_403_, v___x_404_);
if (v___x_405_ == 0)
{
lean_object* v___x_406_; lean_object* v___x_407_; 
lean_dec(v___x_403_);
lean_dec(v_x_395_);
v___x_406_ = l_Lean_Fmt_Error_partialFormatter;
v___x_407_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_407_, 0, v___x_406_);
lean_ctor_set(v___x_407_, 1, v_a_397_);
return v___x_407_;
}
else
{
lean_object* v___x_408_; lean_object* v_lbTk_409_; lean_object* v___x_410_; 
v___x_408_ = lean_unsigned_to_nat(0u);
v_lbTk_409_ = l_Lean_Syntax_getArg(v_x_395_, v___x_408_);
v___x_410_ = l_Lean_Fmt_fmt(v_lbTk_409_, v_a_396_, v_a_397_);
if (lean_ptr_tag(v___x_410_) == 0)
{
lean_object* v_a_411_; lean_object* v_a_412_; lean_object* v___x_413_; 
v_a_411_ = lean_ctor_get(v___x_410_, 0);
lean_inc(v_a_411_);
v_a_412_ = lean_ctor_get(v___x_410_, 1);
lean_inc(v_a_412_);
lean_dec_ref_known(v___x_410_, 2);
v___x_413_ = l_Lean_Fmt_fmt(v___x_403_, v_a_396_, v_a_412_);
if (lean_ptr_tag(v___x_413_) == 0)
{
lean_object* v_a_414_; lean_object* v_a_415_; lean_object* v___x_416_; lean_object* v_rbTk_417_; lean_object* v___x_418_; 
v_a_414_ = lean_ctor_get(v___x_413_, 0);
lean_inc(v_a_414_);
v_a_415_ = lean_ctor_get(v___x_413_, 1);
lean_inc(v_a_415_);
lean_dec_ref_known(v___x_413_, 2);
v___x_416_ = lean_unsigned_to_nat(2u);
v_rbTk_417_ = l_Lean_Syntax_getArg(v_x_395_, v___x_416_);
lean_dec(v_x_395_);
v___x_418_ = l_Lean_Fmt_fmt(v_rbTk_417_, v_a_396_, v_a_415_);
if (lean_ptr_tag(v___x_418_) == 0)
{
lean_object* v_a_419_; lean_object* v_a_420_; lean_object* v___x_422_; uint8_t v_isShared_423_; uint8_t v_isSharedCheck_432_; 
v_a_419_ = lean_ctor_get(v___x_418_, 0);
v_a_420_ = lean_ctor_get(v___x_418_, 1);
v_isSharedCheck_432_ = !lean_is_exclusive(v___x_418_);
if (v_isSharedCheck_432_ == 0)
{
v___x_422_ = v___x_418_;
v_isShared_423_ = v_isSharedCheck_432_;
goto v_resetjp_421_;
}
else
{
lean_inc(v_a_420_);
lean_inc(v_a_419_);
lean_dec(v___x_418_);
v___x_422_ = lean_box(0);
v_isShared_423_ = v_isSharedCheck_432_;
goto v_resetjp_421_;
}
v_resetjp_421_:
{
lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_430_; 
v___x_424_ = lean_mk_empty_array_with_capacity(v___x_402_);
lean_inc_ref(v___x_424_);
v___x_425_ = lean_array_push(v___x_424_, v_a_414_);
v___x_426_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_426_, 0, v___x_425_);
v___x_427_ = lean_array_push(v___x_424_, v___x_426_);
v___x_428_ = l_Lean_Fmt_Layouts_metaApplication(v_a_411_, v___x_427_, v_a_419_);
if (v_isShared_423_ == 0)
{
lean_ctor_set(v___x_422_, 0, v___x_428_);
v___x_430_ = v___x_422_;
goto v_reusejp_429_;
}
else
{
lean_object* v_reuseFailAlloc_431_; 
v_reuseFailAlloc_431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_431_, 0, v___x_428_);
lean_ctor_set(v_reuseFailAlloc_431_, 1, v_a_420_);
v___x_430_ = v_reuseFailAlloc_431_;
goto v_reusejp_429_;
}
v_reusejp_429_:
{
return v___x_430_;
}
}
}
else
{
lean_dec(v_a_414_);
lean_dec(v_a_411_);
return v___x_418_;
}
}
else
{
lean_dec(v_a_411_);
lean_dec(v_x_395_);
return v___x_413_;
}
}
else
{
lean_dec(v___x_403_);
lean_dec(v_x_395_);
return v___x_410_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTimeZone___boxed(lean_object* v_x_433_, lean_object* v_a_434_, lean_object* v_a_435_){
_start:
{
lean_object* v_res_436_; 
v_res_436_ = l_Lean_Fmt_fmtTimeZone(v_x_433_, v_a_434_, v_a_435_);
lean_dec_ref(v_a_434_);
return v_res_436_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZone___regBuiltin_Lean_Fmt_fmtTimeZone__1(){
_start:
{
lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; 
v___x_443_ = l_Lean_Fmt_fmtAttribute;
v___x_444_ = ((lean_object*)(l_Lean_Fmt_fmtTimeZone___closed__1));
v___x_445_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZone___regBuiltin_Lean_Fmt_fmtTimeZone__1___closed__1));
v___x_446_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTimeZone___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_443_, v___x_444_, v___x_445_, v___x_446_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZone___regBuiltin_Lean_Fmt_fmtTimeZone__1___boxed(lean_object* v_a_449_){
_start:
{
lean_object* v_res_450_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZone___regBuiltin_Lean_Fmt_fmtTimeZone__1();
v_res_450_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_450_, 0, _res.v0);
}
return v_res_450_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_Formatters_Std_Time_Notation_Spec(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Std_Time_Notation(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Std_Time_Notation_Spec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTime___regBuiltin_Lean_Fmt_fmtZonedDateTime__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtZonedDateTimeWithTimeZone___regBuiltin_Lean_Fmt_fmtZonedDateTimeWithTimeZone__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDateTime___regBuiltin_Lean_Fmt_fmtPlainDateTime__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainDate___regBuiltin_Lean_Fmt_fmtPlainDate__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtPlainTime___regBuiltin_Lean_Fmt_fmtPlainTime__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZoneOffset___regBuiltin_Lean_Fmt_fmtTimeZoneOffset__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Time_Notation_0__Lean_Fmt_fmtTimeZone___regBuiltin_Lean_Fmt_fmtTimeZone__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Std_Time_Notation(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Std_Time_Notation(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Std_Time_Notation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Lean_Fmt_Formatters_Std_Time_Notation_Spec(uint8_t builtin);
lean_object* initialize_Std_Time_Notation(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Std_Time_Notation(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_Formatters_Std_Time_Notation_Spec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Time_Notation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Std_Time_Notation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Std_Time_Notation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Std_Time_Notation(builtin);
}
#ifdef __cplusplus
}
#endif
