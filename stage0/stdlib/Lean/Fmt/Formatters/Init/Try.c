// Lean compiler output
// Module: Lean.Fmt.Formatters.Init.Try
// Imports: public import Lean.Fmt.FmtM.Basic meta import Init.Try import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Fmt_fmtAltsTactic___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_fmtAttribute;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_tacticOptConfigItems___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_assignmentDeclaration(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_fmtNamedArgumentTerm_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSeq(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_fmtDeclWithModifiers(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtArray___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryTrace_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryTrace_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTryTrace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Fmt_fmtTryTrace___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtTryTrace___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Fmt_fmtTryTrace___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtTryTrace___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Fmt_fmtTryTrace___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtTryTrace___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "tryTrace"};
static const lean_object* l_Lean_Fmt_fmtTryTrace___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__3_value;
static const lean_ctor_object l_Lean_Fmt_fmtTryTrace___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtTryTrace___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__4_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtTryTrace___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__4_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtTryTrace___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__4_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__3_value),LEAN_SCALAR_PTR_LITERAL(222, 128, 230, 128, 87, 180, 97, 21)}};
static const lean_object* l_Lean_Fmt_fmtTryTrace___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__4_value;
static const lean_string_object l_Lean_Fmt_fmtTryTrace___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l_Lean_Fmt_fmtTryTrace___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__5_value;
static const lean_ctor_object l_Lean_Fmt_fmtTryTrace___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtTryTrace___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__6_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtTryTrace___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__6_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtTryTrace___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__6_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__5_value),LEAN_SCALAR_PTR_LITERAL(137, 208, 10, 74, 108, 50, 106, 48)}};
static const lean_object* l_Lean_Fmt_fmtTryTrace___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__6_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTryTrace(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTryTrace___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtTryTrace"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(60, 92, 240, 64, 170, 15, 118, 63)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTryTraceWith___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "tryTraceWith"};
static const lean_object* l_Lean_Fmt_fmtTryTraceWith___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTryTraceWith___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTryTraceWith___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtTryTraceWith___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTryTraceWith___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtTryTraceWith___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTryTraceWith___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtTryTraceWith___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTryTraceWith___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtTryTraceWith___closed__0_value),LEAN_SCALAR_PTR_LITERAL(13, 89, 220, 7, 252, 66, 194, 105)}};
static const lean_object* l_Lean_Fmt_fmtTryTraceWith___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTryTraceWith___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtTryTraceWith___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Lean_Fmt_fmtTryTraceWith___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtTryTraceWith___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtTryTraceWith___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtTryTraceWith___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTryTraceWith___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtTryTraceWith___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTryTraceWith___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtTryTraceWith___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTryTraceWith___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtTryTraceWith___closed__2_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_Lean_Fmt_fmtTryTraceWith___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtTryTraceWith___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTryTraceWith(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTryTraceWith___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTraceWith___regBuiltin_Lean_Fmt_fmtTryTraceWith__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtTryTraceWith"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTraceWith___regBuiltin_Lean_Fmt_fmtTryTraceWith__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTraceWith___regBuiltin_Lean_Fmt_fmtTryTraceWith__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTraceWith___regBuiltin_Lean_Fmt_fmtTryTraceWith__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTraceWith___regBuiltin_Lean_Fmt_fmtTryTraceWith__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTraceWith___regBuiltin_Lean_Fmt_fmtTryTraceWith__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTraceWith___regBuiltin_Lean_Fmt_fmtTryTraceWith__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTraceWith___regBuiltin_Lean_Fmt_fmtTryTraceWith__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTraceWith___regBuiltin_Lean_Fmt_fmtTryTraceWith__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 240, 66, 1, 26, 250, 42, 59)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTraceWith___regBuiltin_Lean_Fmt_fmtTryTraceWith__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTraceWith___regBuiltin_Lean_Fmt_fmtTryTraceWith__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTraceWith___regBuiltin_Lean_Fmt_fmtTryTraceWith__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTraceWith___regBuiltin_Lean_Fmt_fmtTryTraceWith__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "group"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(206, 113, 20, 57, 188, 177, 187, 30)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtAttemptAll___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "attemptAll"};
static const lean_object* l_Lean_Fmt_fmtAttemptAll___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtAttemptAll___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtAttemptAll___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtAttemptAll___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtAttemptAll___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtAttemptAll___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtAttemptAll___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtAttemptAll___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtAttemptAll___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtAttemptAll___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 233, 242, 37, 159, 125, 179, 213)}};
static const lean_object* l_Lean_Fmt_fmtAttemptAll___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtAttemptAll___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtAttemptAll(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtAttemptAll___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAll___regBuiltin_Lean_Fmt_fmtAttemptAll__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtAttemptAll"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAll___regBuiltin_Lean_Fmt_fmtAttemptAll__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAll___regBuiltin_Lean_Fmt_fmtAttemptAll__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAll___regBuiltin_Lean_Fmt_fmtAttemptAll__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAll___regBuiltin_Lean_Fmt_fmtAttemptAll__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAll___regBuiltin_Lean_Fmt_fmtAttemptAll__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAll___regBuiltin_Lean_Fmt_fmtAttemptAll__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAll___regBuiltin_Lean_Fmt_fmtAttemptAll__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAll___regBuiltin_Lean_Fmt_fmtAttemptAll__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(146, 122, 157, 27, 191, 203, 238, 27)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAll___regBuiltin_Lean_Fmt_fmtAttemptAll__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAll___regBuiltin_Lean_Fmt_fmtAttemptAll__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAll___regBuiltin_Lean_Fmt_fmtAttemptAll__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAll___regBuiltin_Lean_Fmt_fmtAttemptAll__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtAttemptAllPar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "attemptAllPar"};
static const lean_object* l_Lean_Fmt_fmtAttemptAllPar___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtAttemptAllPar___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtAttemptAllPar___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtAttemptAllPar___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtAttemptAllPar___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtAttemptAllPar___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtAttemptAllPar___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtAttemptAllPar___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtAttemptAllPar___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtAttemptAllPar___closed__0_value),LEAN_SCALAR_PTR_LITERAL(94, 73, 192, 8, 247, 249, 123, 255)}};
static const lean_object* l_Lean_Fmt_fmtAttemptAllPar___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtAttemptAllPar___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtAttemptAllPar(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtAttemptAllPar___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAllPar___regBuiltin_Lean_Fmt_fmtAttemptAllPar__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtAttemptAllPar"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAllPar___regBuiltin_Lean_Fmt_fmtAttemptAllPar__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAllPar___regBuiltin_Lean_Fmt_fmtAttemptAllPar__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAllPar___regBuiltin_Lean_Fmt_fmtAttemptAllPar__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAllPar___regBuiltin_Lean_Fmt_fmtAttemptAllPar__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAllPar___regBuiltin_Lean_Fmt_fmtAttemptAllPar__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAllPar___regBuiltin_Lean_Fmt_fmtAttemptAllPar__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAllPar___regBuiltin_Lean_Fmt_fmtAttemptAllPar__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAllPar___regBuiltin_Lean_Fmt_fmtAttemptAllPar__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(65, 18, 184, 109, 35, 28, 13, 198)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAllPar___regBuiltin_Lean_Fmt_fmtAttemptAllPar__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAllPar___regBuiltin_Lean_Fmt_fmtAttemptAllPar__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAllPar___regBuiltin_Lean_Fmt_fmtAttemptAllPar__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAllPar___regBuiltin_Lean_Fmt_fmtAttemptAllPar__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtFirstPar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "firstPar"};
static const lean_object* l_Lean_Fmt_fmtFirstPar___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtFirstPar___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtFirstPar___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtFirstPar___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtFirstPar___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtFirstPar___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtFirstPar___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtFirstPar___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtFirstPar___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtFirstPar___closed__0_value),LEAN_SCALAR_PTR_LITERAL(178, 43, 83, 229, 83, 112, 229, 7)}};
static const lean_object* l_Lean_Fmt_fmtFirstPar___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtFirstPar___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtFirstPar(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtFirstPar___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtFirstPar___regBuiltin_Lean_Fmt_fmtFirstPar__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtFirstPar"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtFirstPar___regBuiltin_Lean_Fmt_fmtFirstPar__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtFirstPar___regBuiltin_Lean_Fmt_fmtFirstPar__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtFirstPar___regBuiltin_Lean_Fmt_fmtFirstPar__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtFirstPar___regBuiltin_Lean_Fmt_fmtFirstPar__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtFirstPar___regBuiltin_Lean_Fmt_fmtFirstPar__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtFirstPar___regBuiltin_Lean_Fmt_fmtFirstPar__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtFirstPar___regBuiltin_Lean_Fmt_fmtFirstPar__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtFirstPar___regBuiltin_Lean_Fmt_fmtFirstPar__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(122, 228, 53, 195, 255, 245, 101, 231)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtFirstPar___regBuiltin_Lean_Fmt_fmtFirstPar__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtFirstPar___regBuiltin_Lean_Fmt_fmtFirstPar__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtFirstPar___regBuiltin_Lean_Fmt_fmtFirstPar__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtFirstPar___regBuiltin_Lean_Fmt_fmtFirstPar__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTryResult___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tryResult"};
static const lean_object* l_Lean_Fmt_fmtTryResult___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTryResult___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTryResult___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtTryResult___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTryResult___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtTryResult___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTryResult___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtTryResult___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTryResult___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtTryResult___closed__0_value),LEAN_SCALAR_PTR_LITERAL(176, 153, 96, 187, 124, 208, 140, 174)}};
static const lean_object* l_Lean_Fmt_fmtTryResult___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTryResult___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTryResult(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTryResult___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryResult___regBuiltin_Lean_Fmt_fmtTryResult__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtTryResult"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryResult___regBuiltin_Lean_Fmt_fmtTryResult__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryResult___regBuiltin_Lean_Fmt_fmtTryResult__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryResult___regBuiltin_Lean_Fmt_fmtTryResult__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryResult___regBuiltin_Lean_Fmt_fmtTryResult__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryResult___regBuiltin_Lean_Fmt_fmtTryResult__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryResult___regBuiltin_Lean_Fmt_fmtTryResult__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryResult___regBuiltin_Lean_Fmt_fmtTryResult__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryResult___regBuiltin_Lean_Fmt_fmtTryResult__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(239, 246, 74, 33, 110, 184, 19, 159)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryResult___regBuiltin_Lean_Fmt_fmtTryResult__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryResult___regBuiltin_Lean_Fmt_fmtTryResult__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryResult___regBuiltin_Lean_Fmt_fmtTryResult__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryResult___regBuiltin_Lean_Fmt_fmtTryResult__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRegisterTryTactic___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lean_Fmt_fmtRegisterTryTactic___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRegisterTryTactic___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtRegisterTryTactic___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "registerTryTactic"};
static const lean_object* l_Lean_Fmt_fmtRegisterTryTactic___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRegisterTryTactic___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_fmtRegisterTryTactic___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtRegisterTryTactic___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRegisterTryTactic___closed__2_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtRegisterTryTactic___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRegisterTryTactic___closed__2_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtRegisterTryTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtRegisterTryTactic___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRegisterTryTactic___closed__2_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtRegisterTryTactic___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 133, 180, 171, 152, 84, 222, 30)}};
static const lean_object* l_Lean_Fmt_fmtRegisterTryTactic___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtRegisterTryTactic___closed__2_value;
static const lean_array_object l_Lean_Fmt_fmtRegisterTryTactic___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_fmtRegisterTryTactic___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtRegisterTryTactic___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtRegisterTryTactic___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "num"};
static const lean_object* l_Lean_Fmt_fmtRegisterTryTactic___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtRegisterTryTactic___closed__4_value;
static const lean_ctor_object l_Lean_Fmt_fmtRegisterTryTactic___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRegisterTryTactic___closed__4_value),LEAN_SCALAR_PTR_LITERAL(227, 68, 22, 222, 47, 51, 204, 84)}};
static const lean_object* l_Lean_Fmt_fmtRegisterTryTactic___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtRegisterTryTactic___closed__5_value;
static const lean_string_object l_Lean_Fmt_fmtRegisterTryTactic___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "docComment"};
static const lean_object* l_Lean_Fmt_fmtRegisterTryTactic___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtRegisterTryTactic___closed__6_value;
static const lean_ctor_object l_Lean_Fmt_fmtRegisterTryTactic___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtRegisterTryTactic___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRegisterTryTactic___closed__7_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtRegisterTryTactic___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRegisterTryTactic___closed__7_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtRegisterTryTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtRegisterTryTactic___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRegisterTryTactic___closed__7_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtRegisterTryTactic___closed__6_value),LEAN_SCALAR_PTR_LITERAL(44, 76, 179, 33, 27, 4, 201, 125)}};
static const lean_object* l_Lean_Fmt_fmtRegisterTryTactic___closed__7 = (const lean_object*)&l_Lean_Fmt_fmtRegisterTryTactic___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRegisterTryTactic(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRegisterTryTactic___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtRegisterTryTactic___regBuiltin_Lean_Fmt_fmtRegisterTryTactic__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "fmtRegisterTryTactic"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtRegisterTryTactic___regBuiltin_Lean_Fmt_fmtRegisterTryTactic__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtRegisterTryTactic___regBuiltin_Lean_Fmt_fmtRegisterTryTactic__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtRegisterTryTactic___regBuiltin_Lean_Fmt_fmtRegisterTryTactic__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTryTrace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtRegisterTryTactic___regBuiltin_Lean_Fmt_fmtRegisterTryTactic__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtRegisterTryTactic___regBuiltin_Lean_Fmt_fmtRegisterTryTactic__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtRegisterTryTactic___regBuiltin_Lean_Fmt_fmtRegisterTryTactic__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtRegisterTryTactic___regBuiltin_Lean_Fmt_fmtRegisterTryTactic__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtRegisterTryTactic___regBuiltin_Lean_Fmt_fmtRegisterTryTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(127, 206, 98, 108, 88, 222, 60, 160)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtRegisterTryTactic___regBuiltin_Lean_Fmt_fmtRegisterTryTactic__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtRegisterTryTactic___regBuiltin_Lean_Fmt_fmtRegisterTryTactic__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtRegisterTryTactic___regBuiltin_Lean_Fmt_fmtRegisterTryTactic__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtRegisterTryTactic___regBuiltin_Lean_Fmt_fmtRegisterTryTactic__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryTrace_spec__0(size_t v_sz_1_, size_t v_i_2_, lean_object* v_bs_3_, lean_object* v___y_4_, lean_object* v___y_5_){
_start:
{
uint8_t v___x_6_; 
v___x_6_ = lean_usize_dec_lt(v_i_2_, v_sz_1_);
if (v___x_6_ == 0)
{
lean_object* v___x_7_; 
v___x_7_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7_, 0, v_bs_3_);
lean_ctor_set(v___x_7_, 1, v___y_5_);
return v___x_7_;
}
else
{
lean_object* v_v_8_; lean_object* v___x_9_; 
v_v_8_ = lean_array_uget_borrowed(v_bs_3_, v_i_2_);
lean_inc(v_v_8_);
v___x_9_ = l_Lean_Fmt_fmt(v_v_8_, v___y_4_, v___y_5_);
if (lean_ptr_tag(v___x_9_) == 0)
{
lean_object* v_a_10_; lean_object* v_a_11_; lean_object* v___x_12_; lean_object* v_bs_x27_13_; size_t v___x_14_; size_t v___x_15_; lean_object* v___x_16_; 
v_a_10_ = lean_ctor_get(v___x_9_, 0);
lean_inc(v_a_10_);
v_a_11_ = lean_ctor_get(v___x_9_, 1);
lean_inc(v_a_11_);
lean_dec_ref_known(v___x_9_, 2);
v___x_12_ = lean_unsigned_to_nat(0u);
v_bs_x27_13_ = lean_array_uset(v_bs_3_, v_i_2_, v___x_12_);
v___x_14_ = ((size_t)1ULL);
v___x_15_ = lean_usize_add(v_i_2_, v___x_14_);
v___x_16_ = lean_array_uset(v_bs_x27_13_, v_i_2_, v_a_10_);
v_i_2_ = v___x_15_;
v_bs_3_ = v___x_16_;
v___y_5_ = v_a_11_;
goto _start;
}
else
{
lean_object* v_a_18_; lean_object* v_a_19_; lean_object* v___x_21_; uint8_t v_isShared_22_; uint8_t v_isSharedCheck_26_; 
lean_dec_ref(v_bs_3_);
v_a_18_ = lean_ctor_get(v___x_9_, 0);
v_a_19_ = lean_ctor_get(v___x_9_, 1);
v_isSharedCheck_26_ = !lean_is_exclusive(v___x_9_);
if (v_isSharedCheck_26_ == 0)
{
v___x_21_ = v___x_9_;
v_isShared_22_ = v_isSharedCheck_26_;
goto v_resetjp_20_;
}
else
{
lean_inc(v_a_19_);
lean_inc(v_a_18_);
lean_dec(v___x_9_);
v___x_21_ = lean_box(0);
v_isShared_22_ = v_isSharedCheck_26_;
goto v_resetjp_20_;
}
v_resetjp_20_:
{
lean_object* v___x_24_; 
if (v_isShared_22_ == 0)
{
v___x_24_ = v___x_21_;
goto v_reusejp_23_;
}
else
{
lean_object* v_reuseFailAlloc_25_; 
v_reuseFailAlloc_25_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_25_, 0, v_a_18_);
lean_ctor_set(v_reuseFailAlloc_25_, 1, v_a_19_);
v___x_24_ = v_reuseFailAlloc_25_;
goto v_reusejp_23_;
}
v_reusejp_23_:
{
return v___x_24_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryTrace_spec__0___boxed(lean_object* v_sz_27_, lean_object* v_i_28_, lean_object* v_bs_29_, lean_object* v___y_30_, lean_object* v___y_31_){
_start:
{
size_t v_sz_boxed_32_; size_t v_i_boxed_33_; lean_object* v_res_34_; 
v_sz_boxed_32_ = lean_unbox_usize(v_sz_27_);
lean_dec(v_sz_27_);
v_i_boxed_33_ = lean_unbox_usize(v_i_28_);
lean_dec(v_i_28_);
v_res_34_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryTrace_spec__0(v_sz_boxed_32_, v_i_boxed_33_, v_bs_29_, v___y_30_, v___y_31_);
lean_dec_ref(v___y_30_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTryTrace(lean_object* v_x_50_, lean_object* v_a_51_, lean_object* v_a_52_){
_start:
{
lean_object* v___x_53_; uint8_t v___x_54_; 
v___x_53_ = ((lean_object*)(l_Lean_Fmt_fmtTryTrace___closed__4));
lean_inc(v_x_50_);
v___x_54_ = l_Lean_Syntax_isOfKind(v_x_50_, v___x_53_);
if (v___x_54_ == 0)
{
lean_object* v___x_55_; lean_object* v___x_56_; 
lean_dec(v_x_50_);
v___x_55_ = l_Lean_Fmt_Error_partialFormatter;
v___x_56_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_56_, 0, v___x_55_);
lean_ctor_set(v___x_56_, 1, v_a_52_);
return v___x_56_;
}
else
{
lean_object* v___x_57_; lean_object* v_cfg_58_; lean_object* v___x_59_; uint8_t v___x_60_; 
v___x_57_ = lean_unsigned_to_nat(1u);
v_cfg_58_ = l_Lean_Syntax_getArg(v_x_50_, v___x_57_);
v___x_59_ = ((lean_object*)(l_Lean_Fmt_fmtTryTrace___closed__6));
lean_inc(v_cfg_58_);
v___x_60_ = l_Lean_Syntax_isOfKind(v_cfg_58_, v___x_59_);
if (v___x_60_ == 0)
{
lean_object* v___x_61_; lean_object* v___x_62_; 
lean_dec(v_cfg_58_);
lean_dec(v_x_50_);
v___x_61_ = l_Lean_Fmt_Error_partialFormatter;
v___x_62_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_62_, 0, v___x_61_);
lean_ctor_set(v___x_62_, 1, v_a_52_);
return v___x_62_;
}
else
{
lean_object* v___x_63_; lean_object* v_tryTk_64_; lean_object* v___x_65_; 
v___x_63_ = lean_unsigned_to_nat(0u);
v_tryTk_64_ = l_Lean_Syntax_getArg(v_x_50_, v___x_63_);
lean_dec(v_x_50_);
v___x_65_ = l_Lean_Fmt_fmt(v_tryTk_64_, v_a_51_, v_a_52_);
if (lean_ptr_tag(v___x_65_) == 0)
{
lean_object* v_a_66_; lean_object* v_a_67_; lean_object* v___x_68_; 
v_a_66_ = lean_ctor_get(v___x_65_, 0);
lean_inc(v_a_66_);
v_a_67_ = lean_ctor_get(v___x_65_, 1);
lean_inc(v_a_67_);
lean_dec_ref_known(v___x_65_, 2);
v___x_68_ = l_Lean_Fmt_tacticOptConfigItems___redArg(v_cfg_58_, v_a_67_);
if (lean_ptr_tag(v___x_68_) == 0)
{
lean_object* v_a_69_; lean_object* v_a_70_; size_t v_sz_71_; size_t v___x_72_; lean_object* v___x_73_; 
v_a_69_ = lean_ctor_get(v___x_68_, 0);
lean_inc(v_a_69_);
v_a_70_ = lean_ctor_get(v___x_68_, 1);
lean_inc(v_a_70_);
lean_dec_ref_known(v___x_68_, 2);
v_sz_71_ = lean_array_size(v_a_69_);
v___x_72_ = ((size_t)0ULL);
v___x_73_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryTrace_spec__0(v_sz_71_, v___x_72_, v_a_69_, v_a_51_, v_a_70_);
if (lean_ptr_tag(v___x_73_) == 0)
{
lean_object* v_a_74_; lean_object* v_a_75_; lean_object* v___x_77_; uint8_t v_isShared_78_; uint8_t v_isSharedCheck_88_; 
v_a_74_ = lean_ctor_get(v___x_73_, 0);
v_a_75_ = lean_ctor_get(v___x_73_, 1);
v_isSharedCheck_88_ = !lean_is_exclusive(v___x_73_);
if (v_isSharedCheck_88_ == 0)
{
v___x_77_ = v___x_73_;
v_isShared_78_ = v_isSharedCheck_88_;
goto v_resetjp_76_;
}
else
{
lean_inc(v_a_75_);
lean_inc(v_a_74_);
lean_dec(v___x_73_);
v___x_77_ = lean_box(0);
v_isShared_78_ = v_isSharedCheck_88_;
goto v_resetjp_76_;
}
v_resetjp_76_:
{
lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; uint8_t v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_86_; 
v___x_79_ = lean_mk_empty_array_with_capacity(v___x_57_);
v___x_80_ = lean_array_push(v___x_79_, v_a_66_);
v___x_81_ = l_Array_append___redArg(v___x_80_, v_a_74_);
lean_dec(v_a_74_);
v___x_82_ = 0;
v___x_83_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_83_, 0, v___x_60_);
lean_ctor_set_uint8(v___x_83_, 1, v___x_82_);
lean_ctor_set_uint8(v___x_83_, 2, v___x_82_);
lean_ctor_set_uint8(v___x_83_, 3, v___x_82_);
v___x_84_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_81_, v___x_83_);
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 0, v___x_84_);
v___x_86_ = v___x_77_;
goto v_reusejp_85_;
}
else
{
lean_object* v_reuseFailAlloc_87_; 
v_reuseFailAlloc_87_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_87_, 0, v___x_84_);
lean_ctor_set(v_reuseFailAlloc_87_, 1, v_a_75_);
v___x_86_ = v_reuseFailAlloc_87_;
goto v_reusejp_85_;
}
v_reusejp_85_:
{
return v___x_86_;
}
}
}
else
{
lean_object* v_a_89_; lean_object* v_a_90_; lean_object* v___x_92_; uint8_t v_isShared_93_; uint8_t v_isSharedCheck_97_; 
lean_dec(v_a_66_);
v_a_89_ = lean_ctor_get(v___x_73_, 0);
v_a_90_ = lean_ctor_get(v___x_73_, 1);
v_isSharedCheck_97_ = !lean_is_exclusive(v___x_73_);
if (v_isSharedCheck_97_ == 0)
{
v___x_92_ = v___x_73_;
v_isShared_93_ = v_isSharedCheck_97_;
goto v_resetjp_91_;
}
else
{
lean_inc(v_a_90_);
lean_inc(v_a_89_);
lean_dec(v___x_73_);
v___x_92_ = lean_box(0);
v_isShared_93_ = v_isSharedCheck_97_;
goto v_resetjp_91_;
}
v_resetjp_91_:
{
lean_object* v___x_95_; 
if (v_isShared_93_ == 0)
{
v___x_95_ = v___x_92_;
goto v_reusejp_94_;
}
else
{
lean_object* v_reuseFailAlloc_96_; 
v_reuseFailAlloc_96_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_96_, 0, v_a_89_);
lean_ctor_set(v_reuseFailAlloc_96_, 1, v_a_90_);
v___x_95_ = v_reuseFailAlloc_96_;
goto v_reusejp_94_;
}
v_reusejp_94_:
{
return v___x_95_;
}
}
}
}
else
{
lean_object* v_a_98_; lean_object* v_a_99_; lean_object* v___x_101_; uint8_t v_isShared_102_; uint8_t v_isSharedCheck_106_; 
lean_dec(v_a_66_);
v_a_98_ = lean_ctor_get(v___x_68_, 0);
v_a_99_ = lean_ctor_get(v___x_68_, 1);
v_isSharedCheck_106_ = !lean_is_exclusive(v___x_68_);
if (v_isSharedCheck_106_ == 0)
{
v___x_101_ = v___x_68_;
v_isShared_102_ = v_isSharedCheck_106_;
goto v_resetjp_100_;
}
else
{
lean_inc(v_a_99_);
lean_inc(v_a_98_);
lean_dec(v___x_68_);
v___x_101_ = lean_box(0);
v_isShared_102_ = v_isSharedCheck_106_;
goto v_resetjp_100_;
}
v_resetjp_100_:
{
lean_object* v___x_104_; 
if (v_isShared_102_ == 0)
{
v___x_104_ = v___x_101_;
goto v_reusejp_103_;
}
else
{
lean_object* v_reuseFailAlloc_105_; 
v_reuseFailAlloc_105_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_105_, 0, v_a_98_);
lean_ctor_set(v_reuseFailAlloc_105_, 1, v_a_99_);
v___x_104_ = v_reuseFailAlloc_105_;
goto v_reusejp_103_;
}
v_reusejp_103_:
{
return v___x_104_;
}
}
}
}
else
{
lean_dec(v_cfg_58_);
return v___x_65_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTryTrace___boxed(lean_object* v_x_107_, lean_object* v_a_108_, lean_object* v_a_109_){
_start:
{
lean_object* v_res_110_; 
v_res_110_ = l_Lean_Fmt_fmtTryTrace(v_x_107_, v_a_108_, v_a_109_);
lean_dec_ref(v_a_108_);
return v_res_110_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1(){
_start:
{
lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; 
v___x_118_ = l_Lean_Fmt_fmtAttribute;
v___x_119_ = ((lean_object*)(l_Lean_Fmt_fmtTryTrace___closed__4));
v___x_120_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1___closed__2));
v___x_121_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTryTrace___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_118_, v___x_119_, v___x_120_, v___x_121_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1___boxed(lean_object* v_a_124_){
_start:
{
lean_object* v_res_125_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1();
v_res_125_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_125_, 0, _res.v0);
}
return v_res_125_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTryTraceWith(lean_object* v_x_138_, lean_object* v_a_139_, lean_object* v_a_140_){
_start:
{
lean_object* v___x_141_; uint8_t v___x_142_; 
v___x_141_ = ((lean_object*)(l_Lean_Fmt_fmtTryTraceWith___closed__1));
lean_inc(v_x_138_);
v___x_142_ = l_Lean_Syntax_isOfKind(v_x_138_, v___x_141_);
if (v___x_142_ == 0)
{
lean_object* v___x_143_; lean_object* v___x_144_; 
lean_dec(v_x_138_);
v___x_143_ = l_Lean_Fmt_Error_partialFormatter;
v___x_144_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_144_, 0, v___x_143_);
lean_ctor_set(v___x_144_, 1, v_a_140_);
return v___x_144_;
}
else
{
lean_object* v___x_145_; lean_object* v_cfg_146_; lean_object* v___x_147_; uint8_t v___x_148_; 
v___x_145_ = lean_unsigned_to_nat(1u);
v_cfg_146_ = l_Lean_Syntax_getArg(v_x_138_, v___x_145_);
v___x_147_ = ((lean_object*)(l_Lean_Fmt_fmtTryTrace___closed__6));
lean_inc(v_cfg_146_);
v___x_148_ = l_Lean_Syntax_isOfKind(v_cfg_146_, v___x_147_);
if (v___x_148_ == 0)
{
lean_object* v___x_149_; lean_object* v___x_150_; 
lean_dec(v_cfg_146_);
lean_dec(v_x_138_);
v___x_149_ = l_Lean_Fmt_Error_partialFormatter;
v___x_150_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_150_, 0, v___x_149_);
lean_ctor_set(v___x_150_, 1, v_a_140_);
return v___x_150_;
}
else
{
lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; uint8_t v___x_154_; 
v___x_151_ = lean_unsigned_to_nat(3u);
v___x_152_ = l_Lean_Syntax_getArg(v_x_138_, v___x_151_);
v___x_153_ = ((lean_object*)(l_Lean_Fmt_fmtTryTraceWith___closed__3));
lean_inc(v___x_152_);
v___x_154_ = l_Lean_Syntax_isOfKind(v___x_152_, v___x_153_);
if (v___x_154_ == 0)
{
lean_object* v___x_155_; lean_object* v___x_156_; 
lean_dec(v___x_152_);
lean_dec(v_cfg_146_);
lean_dec(v_x_138_);
v___x_155_ = l_Lean_Fmt_Error_partialFormatter;
v___x_156_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_156_, 0, v___x_155_);
lean_ctor_set(v___x_156_, 1, v_a_140_);
return v___x_156_;
}
else
{
lean_object* v___x_157_; lean_object* v_tryTk_158_; lean_object* v___x_159_; 
v___x_157_ = lean_unsigned_to_nat(0u);
v_tryTk_158_ = l_Lean_Syntax_getArg(v_x_138_, v___x_157_);
v___x_159_ = l_Lean_Fmt_fmt(v_tryTk_158_, v_a_139_, v_a_140_);
if (lean_ptr_tag(v___x_159_) == 0)
{
lean_object* v_a_160_; lean_object* v_a_161_; lean_object* v___x_162_; 
v_a_160_ = lean_ctor_get(v___x_159_, 0);
lean_inc(v_a_160_);
v_a_161_ = lean_ctor_get(v___x_159_, 1);
lean_inc(v_a_161_);
lean_dec_ref_known(v___x_159_, 2);
v___x_162_ = l_Lean_Fmt_tacticOptConfigItems___redArg(v_cfg_146_, v_a_161_);
if (lean_ptr_tag(v___x_162_) == 0)
{
lean_object* v_a_163_; lean_object* v_a_164_; size_t v_sz_165_; size_t v___x_166_; lean_object* v___x_167_; 
v_a_163_ = lean_ctor_get(v___x_162_, 0);
lean_inc(v_a_163_);
v_a_164_ = lean_ctor_get(v___x_162_, 1);
lean_inc(v_a_164_);
lean_dec_ref_known(v___x_162_, 2);
v_sz_165_ = lean_array_size(v_a_163_);
v___x_166_ = ((size_t)0ULL);
v___x_167_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryTrace_spec__0(v_sz_165_, v___x_166_, v_a_163_, v_a_139_, v_a_164_);
if (lean_ptr_tag(v___x_167_) == 0)
{
lean_object* v_a_168_; lean_object* v_a_169_; lean_object* v___x_170_; lean_object* v_arrowTk_171_; lean_object* v___x_172_; 
v_a_168_ = lean_ctor_get(v___x_167_, 0);
lean_inc(v_a_168_);
v_a_169_ = lean_ctor_get(v___x_167_, 1);
lean_inc(v_a_169_);
lean_dec_ref_known(v___x_167_, 2);
v___x_170_ = lean_unsigned_to_nat(2u);
v_arrowTk_171_ = l_Lean_Syntax_getArg(v_x_138_, v___x_170_);
lean_dec(v_x_138_);
v___x_172_ = l_Lean_Fmt_fmt(v_arrowTk_171_, v_a_139_, v_a_169_);
if (lean_ptr_tag(v___x_172_) == 0)
{
lean_object* v_a_173_; lean_object* v_a_174_; lean_object* v___x_175_; 
v_a_173_ = lean_ctor_get(v___x_172_, 0);
lean_inc(v_a_173_);
v_a_174_ = lean_ctor_get(v___x_172_, 1);
lean_inc(v_a_174_);
lean_dec_ref_known(v___x_172_, 2);
v___x_175_ = l_Lean_Fmt_fmt(v___x_152_, v_a_139_, v_a_174_);
if (lean_ptr_tag(v___x_175_) == 0)
{
lean_object* v_a_176_; lean_object* v_a_177_; lean_object* v___x_179_; uint8_t v_isShared_180_; uint8_t v_isSharedCheck_191_; 
v_a_176_ = lean_ctor_get(v___x_175_, 0);
v_a_177_ = lean_ctor_get(v___x_175_, 1);
v_isSharedCheck_191_ = !lean_is_exclusive(v___x_175_);
if (v_isSharedCheck_191_ == 0)
{
v___x_179_ = v___x_175_;
v_isShared_180_ = v_isSharedCheck_191_;
goto v_resetjp_178_;
}
else
{
lean_inc(v_a_177_);
lean_inc(v_a_176_);
lean_dec(v___x_175_);
v___x_179_ = lean_box(0);
v_isShared_180_ = v_isSharedCheck_191_;
goto v_resetjp_178_;
}
v_resetjp_178_:
{
lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; uint8_t v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_189_; 
v___x_181_ = lean_mk_empty_array_with_capacity(v___x_145_);
v___x_182_ = lean_array_push(v___x_181_, v_a_160_);
v___x_183_ = l_Array_append___redArg(v___x_182_, v_a_168_);
lean_dec(v_a_168_);
v___x_184_ = 0;
v___x_185_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_185_, 0, v___x_154_);
lean_ctor_set_uint8(v___x_185_, 1, v___x_184_);
lean_ctor_set_uint8(v___x_185_, 2, v___x_184_);
lean_ctor_set_uint8(v___x_185_, 3, v___x_184_);
v___x_186_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_183_, v___x_185_);
v___x_187_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v___x_186_, v_a_173_, v_a_176_, v___x_184_);
if (v_isShared_180_ == 0)
{
lean_ctor_set(v___x_179_, 0, v___x_187_);
v___x_189_ = v___x_179_;
goto v_reusejp_188_;
}
else
{
lean_object* v_reuseFailAlloc_190_; 
v_reuseFailAlloc_190_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_190_, 0, v___x_187_);
lean_ctor_set(v_reuseFailAlloc_190_, 1, v_a_177_);
v___x_189_ = v_reuseFailAlloc_190_;
goto v_reusejp_188_;
}
v_reusejp_188_:
{
return v___x_189_;
}
}
}
else
{
lean_dec(v_a_173_);
lean_dec(v_a_168_);
lean_dec(v_a_160_);
return v___x_175_;
}
}
else
{
lean_dec(v_a_168_);
lean_dec(v_a_160_);
lean_dec(v___x_152_);
return v___x_172_;
}
}
else
{
lean_object* v_a_192_; lean_object* v_a_193_; lean_object* v___x_195_; uint8_t v_isShared_196_; uint8_t v_isSharedCheck_200_; 
lean_dec(v_a_160_);
lean_dec(v___x_152_);
lean_dec(v_x_138_);
v_a_192_ = lean_ctor_get(v___x_167_, 0);
v_a_193_ = lean_ctor_get(v___x_167_, 1);
v_isSharedCheck_200_ = !lean_is_exclusive(v___x_167_);
if (v_isSharedCheck_200_ == 0)
{
v___x_195_ = v___x_167_;
v_isShared_196_ = v_isSharedCheck_200_;
goto v_resetjp_194_;
}
else
{
lean_inc(v_a_193_);
lean_inc(v_a_192_);
lean_dec(v___x_167_);
v___x_195_ = lean_box(0);
v_isShared_196_ = v_isSharedCheck_200_;
goto v_resetjp_194_;
}
v_resetjp_194_:
{
lean_object* v___x_198_; 
if (v_isShared_196_ == 0)
{
v___x_198_ = v___x_195_;
goto v_reusejp_197_;
}
else
{
lean_object* v_reuseFailAlloc_199_; 
v_reuseFailAlloc_199_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_199_, 0, v_a_192_);
lean_ctor_set(v_reuseFailAlloc_199_, 1, v_a_193_);
v___x_198_ = v_reuseFailAlloc_199_;
goto v_reusejp_197_;
}
v_reusejp_197_:
{
return v___x_198_;
}
}
}
}
else
{
lean_object* v_a_201_; lean_object* v_a_202_; lean_object* v___x_204_; uint8_t v_isShared_205_; uint8_t v_isSharedCheck_209_; 
lean_dec(v_a_160_);
lean_dec(v___x_152_);
lean_dec(v_x_138_);
v_a_201_ = lean_ctor_get(v___x_162_, 0);
v_a_202_ = lean_ctor_get(v___x_162_, 1);
v_isSharedCheck_209_ = !lean_is_exclusive(v___x_162_);
if (v_isSharedCheck_209_ == 0)
{
v___x_204_ = v___x_162_;
v_isShared_205_ = v_isSharedCheck_209_;
goto v_resetjp_203_;
}
else
{
lean_inc(v_a_202_);
lean_inc(v_a_201_);
lean_dec(v___x_162_);
v___x_204_ = lean_box(0);
v_isShared_205_ = v_isSharedCheck_209_;
goto v_resetjp_203_;
}
v_resetjp_203_:
{
lean_object* v___x_207_; 
if (v_isShared_205_ == 0)
{
v___x_207_ = v___x_204_;
goto v_reusejp_206_;
}
else
{
lean_object* v_reuseFailAlloc_208_; 
v_reuseFailAlloc_208_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_208_, 0, v_a_201_);
lean_ctor_set(v_reuseFailAlloc_208_, 1, v_a_202_);
v___x_207_ = v_reuseFailAlloc_208_;
goto v_reusejp_206_;
}
v_reusejp_206_:
{
return v___x_207_;
}
}
}
}
else
{
lean_dec(v___x_152_);
lean_dec(v_cfg_146_);
lean_dec(v_x_138_);
return v___x_159_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTryTraceWith___boxed(lean_object* v_x_210_, lean_object* v_a_211_, lean_object* v_a_212_){
_start:
{
lean_object* v_res_213_; 
v_res_213_ = l_Lean_Fmt_fmtTryTraceWith(v_x_210_, v_a_211_, v_a_212_);
lean_dec_ref(v_a_211_);
return v_res_213_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTraceWith___regBuiltin_Lean_Fmt_fmtTryTraceWith__1(){
_start:
{
lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; 
v___x_220_ = l_Lean_Fmt_fmtAttribute;
v___x_221_ = ((lean_object*)(l_Lean_Fmt_fmtTryTraceWith___closed__1));
v___x_222_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTraceWith___regBuiltin_Lean_Fmt_fmtTryTraceWith__1___closed__1));
v___x_223_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTryTraceWith___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_220_, v___x_221_, v___x_222_, v___x_223_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTraceWith___regBuiltin_Lean_Fmt_fmtTryTraceWith__1___boxed(lean_object* v_a_226_){
_start:
{
lean_object* v_res_227_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTraceWith___regBuiltin_Lean_Fmt_fmtTryTraceWith__1();
v_res_227_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_227_, 0, _res.v0);
}
return v_res_227_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__1(size_t v_sz_228_, size_t v_i_229_, lean_object* v_bs_230_){
_start:
{
uint8_t v___x_231_; 
v___x_231_ = lean_usize_dec_lt(v_i_229_, v_sz_228_);
if (v___x_231_ == 0)
{
return v_bs_230_;
}
else
{
lean_object* v_v_232_; lean_object* v_snd_233_; lean_object* v___x_234_; lean_object* v_bs_x27_235_; size_t v___x_236_; size_t v___x_237_; lean_object* v___x_238_; 
v_v_232_ = lean_array_uget_borrowed(v_bs_230_, v_i_229_);
v_snd_233_ = lean_ctor_get(v_v_232_, 1);
lean_inc(v_snd_233_);
v___x_234_ = lean_unsigned_to_nat(0u);
v_bs_x27_235_ = lean_array_uset(v_bs_230_, v_i_229_, v___x_234_);
v___x_236_ = ((size_t)1ULL);
v___x_237_ = lean_usize_add(v_i_229_, v___x_236_);
v___x_238_ = lean_array_uset(v_bs_x27_235_, v_i_229_, v_snd_233_);
v_i_229_ = v___x_237_;
v_bs_230_ = v___x_238_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__1___boxed(lean_object* v_sz_240_, lean_object* v_i_241_, lean_object* v_bs_242_){
_start:
{
size_t v_sz_boxed_243_; size_t v_i_boxed_244_; lean_object* v_res_245_; 
v_sz_boxed_243_ = lean_unbox_usize(v_sz_240_);
lean_dec(v_sz_240_);
v_i_boxed_244_ = lean_unbox_usize(v_i_241_);
lean_dec(v_i_241_);
v_res_245_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__1(v_sz_boxed_243_, v_i_boxed_244_, v_bs_242_);
return v_res_245_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__2(size_t v_sz_246_, size_t v_i_247_, lean_object* v_bs_248_){
_start:
{
uint8_t v___x_249_; 
v___x_249_ = lean_usize_dec_lt(v_i_247_, v_sz_246_);
if (v___x_249_ == 0)
{
return v_bs_248_;
}
else
{
lean_object* v_v_250_; lean_object* v_fst_251_; lean_object* v___x_252_; lean_object* v_bs_x27_253_; size_t v___x_254_; size_t v___x_255_; lean_object* v___x_256_; 
v_v_250_ = lean_array_uget_borrowed(v_bs_248_, v_i_247_);
v_fst_251_ = lean_ctor_get(v_v_250_, 0);
lean_inc(v_fst_251_);
v___x_252_ = lean_unsigned_to_nat(0u);
v_bs_x27_253_ = lean_array_uset(v_bs_248_, v_i_247_, v___x_252_);
v___x_254_ = ((size_t)1ULL);
v___x_255_ = lean_usize_add(v_i_247_, v___x_254_);
v___x_256_ = lean_array_uset(v_bs_x27_253_, v_i_247_, v_fst_251_);
v_i_247_ = v___x_255_;
v_bs_248_ = v___x_256_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__2___boxed(lean_object* v_sz_258_, lean_object* v_i_259_, lean_object* v_bs_260_){
_start:
{
size_t v_sz_boxed_261_; size_t v_i_boxed_262_; lean_object* v_res_263_; 
v_sz_boxed_261_ = lean_unbox_usize(v_sz_258_);
lean_dec(v_sz_258_);
v_i_boxed_262_ = lean_unbox_usize(v_i_259_);
lean_dec(v_i_259_);
v_res_263_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__2(v_sz_boxed_261_, v_i_boxed_262_, v_bs_260_);
return v_res_263_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__0(size_t v_sz_267_, size_t v_i_268_, lean_object* v_bs_269_){
_start:
{
uint8_t v___x_270_; 
v___x_270_ = lean_usize_dec_lt(v_i_268_, v_sz_267_);
if (v___x_270_ == 0)
{
lean_object* v___x_271_; 
v___x_271_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_271_, 0, v_bs_269_);
return v___x_271_;
}
else
{
lean_object* v_v_272_; lean_object* v___x_273_; uint8_t v___x_274_; 
v_v_272_ = lean_array_uget(v_bs_269_, v_i_268_);
v___x_273_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__0___closed__1));
lean_inc(v_v_272_);
v___x_274_ = l_Lean_Syntax_isOfKind(v_v_272_, v___x_273_);
if (v___x_274_ == 0)
{
lean_object* v___x_275_; 
lean_dec(v_v_272_);
lean_dec_ref(v_bs_269_);
v___x_275_ = lean_box(0);
return v___x_275_;
}
else
{
lean_object* v___x_276_; lean_object* v_tacticSeqs_277_; lean_object* v___x_278_; uint8_t v___x_279_; 
v___x_276_ = lean_unsigned_to_nat(1u);
v_tacticSeqs_277_ = l_Lean_Syntax_getArg(v_v_272_, v___x_276_);
v___x_278_ = ((lean_object*)(l_Lean_Fmt_fmtTryTraceWith___closed__3));
lean_inc(v_tacticSeqs_277_);
v___x_279_ = l_Lean_Syntax_isOfKind(v_tacticSeqs_277_, v___x_278_);
if (v___x_279_ == 0)
{
lean_object* v___x_280_; 
lean_dec(v_tacticSeqs_277_);
lean_dec(v_v_272_);
lean_dec_ref(v_bs_269_);
v___x_280_ = lean_box(0);
return v___x_280_;
}
else
{
lean_object* v___x_281_; lean_object* v_bs_x27_282_; lean_object* v_barTks_283_; lean_object* v___x_284_; size_t v___x_285_; size_t v___x_286_; lean_object* v___x_287_; 
v___x_281_ = lean_unsigned_to_nat(0u);
v_bs_x27_282_ = lean_array_uset(v_bs_269_, v_i_268_, v___x_281_);
v_barTks_283_ = l_Lean_Syntax_getArg(v_v_272_, v___x_281_);
lean_dec(v_v_272_);
v___x_284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_284_, 0, v_barTks_283_);
lean_ctor_set(v___x_284_, 1, v_tacticSeqs_277_);
v___x_285_ = ((size_t)1ULL);
v___x_286_ = lean_usize_add(v_i_268_, v___x_285_);
v___x_287_ = lean_array_uset(v_bs_x27_282_, v_i_268_, v___x_284_);
v_i_268_ = v___x_286_;
v_bs_269_ = v___x_287_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__0___boxed(lean_object* v_sz_289_, lean_object* v_i_290_, lean_object* v_bs_291_){
_start:
{
size_t v_sz_boxed_292_; size_t v_i_boxed_293_; lean_object* v_res_294_; 
v_sz_boxed_292_ = lean_unbox_usize(v_sz_289_);
lean_dec(v_sz_289_);
v_i_boxed_293_ = lean_unbox_usize(v_i_290_);
lean_dec(v_i_290_);
v_res_294_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__0(v_sz_boxed_292_, v_i_boxed_293_, v_bs_291_);
return v_res_294_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtAttemptAll(lean_object* v_x_301_, lean_object* v_a_302_, lean_object* v_a_303_){
_start:
{
lean_object* v___x_304_; uint8_t v___x_305_; 
v___x_304_ = ((lean_object*)(l_Lean_Fmt_fmtAttemptAll___closed__1));
lean_inc(v_x_301_);
v___x_305_ = l_Lean_Syntax_isOfKind(v_x_301_, v___x_304_);
if (v___x_305_ == 0)
{
lean_object* v___x_306_; lean_object* v___x_307_; 
lean_dec(v_x_301_);
v___x_306_ = l_Lean_Fmt_Error_partialFormatter;
v___x_307_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_307_, 0, v___x_306_);
lean_ctor_set(v___x_307_, 1, v_a_303_);
return v___x_307_;
}
else
{
lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; size_t v_sz_311_; size_t v___x_312_; lean_object* v___x_313_; 
v___x_308_ = lean_unsigned_to_nat(1u);
v___x_309_ = l_Lean_Syntax_getArg(v_x_301_, v___x_308_);
v___x_310_ = l_Lean_Syntax_getArgs(v___x_309_);
lean_dec(v___x_309_);
v_sz_311_ = lean_array_size(v___x_310_);
v___x_312_ = ((size_t)0ULL);
v___x_313_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__0(v_sz_311_, v___x_312_, v___x_310_);
if (!lean_is_scalar(v___x_313_))
{
lean_object* v_val_316_; lean_object* v___x_317_; lean_object* v_attemptAllTk_318_; size_t v_sz_319_; lean_object* v_tacticSeqs_320_; lean_object* v_barTks_321_; lean_object* v___x_322_; 
v_val_316_ = lean_ctor_get(v___x_313_, 0);
lean_inc_n(v_val_316_, 2);
lean_dec_ref_known(v___x_313_, 1);
v___x_317_ = lean_unsigned_to_nat(0u);
v_attemptAllTk_318_ = l_Lean_Syntax_getArg(v_x_301_, v___x_317_);
lean_dec(v_x_301_);
v_sz_319_ = lean_array_size(v_val_316_);
v_tacticSeqs_320_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__1(v_sz_319_, v___x_312_, v_val_316_);
v_barTks_321_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__2(v_sz_319_, v___x_312_, v_val_316_);
v___x_322_ = l_Lean_Fmt_fmtAltsTactic___redArg(v_attemptAllTk_318_, v_barTks_321_, v_tacticSeqs_320_, v_a_302_, v_a_303_);
lean_dec_ref(v_tacticSeqs_320_);
lean_dec_ref(v_barTks_321_);
return v___x_322_;
}
else
{
lean_object* v___x_314_; lean_object* v___x_315_; 
lean_dec(v_x_301_);
v___x_314_ = l_Lean_Fmt_Error_partialFormatter;
v___x_315_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_315_, 0, v___x_314_);
lean_ctor_set(v___x_315_, 1, v_a_303_);
return v___x_315_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtAttemptAll___boxed(lean_object* v_x_323_, lean_object* v_a_324_, lean_object* v_a_325_){
_start:
{
lean_object* v_res_326_; 
v_res_326_ = l_Lean_Fmt_fmtAttemptAll(v_x_323_, v_a_324_, v_a_325_);
lean_dec_ref(v_a_324_);
return v_res_326_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAll___regBuiltin_Lean_Fmt_fmtAttemptAll__1(){
_start:
{
lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; 
v___x_333_ = l_Lean_Fmt_fmtAttribute;
v___x_334_ = ((lean_object*)(l_Lean_Fmt_fmtAttemptAll___closed__1));
v___x_335_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAll___regBuiltin_Lean_Fmt_fmtAttemptAll__1___closed__1));
v___x_336_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtAttemptAll___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_333_, v___x_334_, v___x_335_, v___x_336_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAll___regBuiltin_Lean_Fmt_fmtAttemptAll__1___boxed(lean_object* v_a_339_){
_start:
{
lean_object* v_res_340_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAll___regBuiltin_Lean_Fmt_fmtAttemptAll__1();
v_res_340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_340_, 0, _res.v0);
}
return v_res_340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtAttemptAllPar(lean_object* v_x_347_, lean_object* v_a_348_, lean_object* v_a_349_){
_start:
{
lean_object* v___x_350_; uint8_t v___x_351_; 
v___x_350_ = ((lean_object*)(l_Lean_Fmt_fmtAttemptAllPar___closed__1));
lean_inc(v_x_347_);
v___x_351_ = l_Lean_Syntax_isOfKind(v_x_347_, v___x_350_);
if (v___x_351_ == 0)
{
lean_object* v___x_352_; lean_object* v___x_353_; 
lean_dec(v_x_347_);
v___x_352_ = l_Lean_Fmt_Error_partialFormatter;
v___x_353_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_353_, 0, v___x_352_);
lean_ctor_set(v___x_353_, 1, v_a_349_);
return v___x_353_;
}
else
{
lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; size_t v_sz_357_; size_t v___x_358_; lean_object* v___x_359_; 
v___x_354_ = lean_unsigned_to_nat(1u);
v___x_355_ = l_Lean_Syntax_getArg(v_x_347_, v___x_354_);
v___x_356_ = l_Lean_Syntax_getArgs(v___x_355_);
lean_dec(v___x_355_);
v_sz_357_ = lean_array_size(v___x_356_);
v___x_358_ = ((size_t)0ULL);
v___x_359_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__0(v_sz_357_, v___x_358_, v___x_356_);
if (!lean_is_scalar(v___x_359_))
{
lean_object* v_val_362_; lean_object* v___x_363_; lean_object* v_attemptAllParTk_364_; size_t v_sz_365_; lean_object* v_tacticSeqs_366_; lean_object* v_barTks_367_; lean_object* v___x_368_; 
v_val_362_ = lean_ctor_get(v___x_359_, 0);
lean_inc_n(v_val_362_, 2);
lean_dec_ref_known(v___x_359_, 1);
v___x_363_ = lean_unsigned_to_nat(0u);
v_attemptAllParTk_364_ = l_Lean_Syntax_getArg(v_x_347_, v___x_363_);
lean_dec(v_x_347_);
v_sz_365_ = lean_array_size(v_val_362_);
v_tacticSeqs_366_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__1(v_sz_365_, v___x_358_, v_val_362_);
v_barTks_367_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__2(v_sz_365_, v___x_358_, v_val_362_);
v___x_368_ = l_Lean_Fmt_fmtAltsTactic___redArg(v_attemptAllParTk_364_, v_barTks_367_, v_tacticSeqs_366_, v_a_348_, v_a_349_);
lean_dec_ref(v_tacticSeqs_366_);
lean_dec_ref(v_barTks_367_);
return v___x_368_;
}
else
{
lean_object* v___x_360_; lean_object* v___x_361_; 
lean_dec(v_x_347_);
v___x_360_ = l_Lean_Fmt_Error_partialFormatter;
v___x_361_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_361_, 0, v___x_360_);
lean_ctor_set(v___x_361_, 1, v_a_349_);
return v___x_361_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtAttemptAllPar___boxed(lean_object* v_x_369_, lean_object* v_a_370_, lean_object* v_a_371_){
_start:
{
lean_object* v_res_372_; 
v_res_372_ = l_Lean_Fmt_fmtAttemptAllPar(v_x_369_, v_a_370_, v_a_371_);
lean_dec_ref(v_a_370_);
return v_res_372_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAllPar___regBuiltin_Lean_Fmt_fmtAttemptAllPar__1(){
_start:
{
lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; 
v___x_379_ = l_Lean_Fmt_fmtAttribute;
v___x_380_ = ((lean_object*)(l_Lean_Fmt_fmtAttemptAllPar___closed__1));
v___x_381_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAllPar___regBuiltin_Lean_Fmt_fmtAttemptAllPar__1___closed__1));
v___x_382_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtAttemptAllPar___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_379_, v___x_380_, v___x_381_, v___x_382_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAllPar___regBuiltin_Lean_Fmt_fmtAttemptAllPar__1___boxed(lean_object* v_a_385_){
_start:
{
lean_object* v_res_386_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAllPar___regBuiltin_Lean_Fmt_fmtAttemptAllPar__1();
v_res_386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_386_, 0, _res.v0);
}
return v_res_386_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtFirstPar(lean_object* v_x_393_, lean_object* v_a_394_, lean_object* v_a_395_){
_start:
{
lean_object* v___x_396_; uint8_t v___x_397_; 
v___x_396_ = ((lean_object*)(l_Lean_Fmt_fmtFirstPar___closed__1));
lean_inc(v_x_393_);
v___x_397_ = l_Lean_Syntax_isOfKind(v_x_393_, v___x_396_);
if (v___x_397_ == 0)
{
lean_object* v___x_398_; lean_object* v___x_399_; 
lean_dec(v_x_393_);
v___x_398_ = l_Lean_Fmt_Error_partialFormatter;
v___x_399_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_399_, 0, v___x_398_);
lean_ctor_set(v___x_399_, 1, v_a_395_);
return v___x_399_;
}
else
{
lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; size_t v_sz_403_; size_t v___x_404_; lean_object* v___x_405_; 
v___x_400_ = lean_unsigned_to_nat(1u);
v___x_401_ = l_Lean_Syntax_getArg(v_x_393_, v___x_400_);
v___x_402_ = l_Lean_Syntax_getArgs(v___x_401_);
lean_dec(v___x_401_);
v_sz_403_ = lean_array_size(v___x_402_);
v___x_404_ = ((size_t)0ULL);
v___x_405_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__0(v_sz_403_, v___x_404_, v___x_402_);
if (!lean_is_scalar(v___x_405_))
{
lean_object* v_val_408_; lean_object* v___x_409_; lean_object* v_firstParTk_410_; size_t v_sz_411_; lean_object* v_tacticSeqs_412_; lean_object* v_barTks_413_; lean_object* v___x_414_; 
v_val_408_ = lean_ctor_get(v___x_405_, 0);
lean_inc_n(v_val_408_, 2);
lean_dec_ref_known(v___x_405_, 1);
v___x_409_ = lean_unsigned_to_nat(0u);
v_firstParTk_410_ = l_Lean_Syntax_getArg(v_x_393_, v___x_409_);
lean_dec(v_x_393_);
v_sz_411_ = lean_array_size(v_val_408_);
v_tacticSeqs_412_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__1(v_sz_411_, v___x_404_, v_val_408_);
v_barTks_413_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtAttemptAll_spec__2(v_sz_411_, v___x_404_, v_val_408_);
v___x_414_ = l_Lean_Fmt_fmtAltsTactic___redArg(v_firstParTk_410_, v_barTks_413_, v_tacticSeqs_412_, v_a_394_, v_a_395_);
lean_dec_ref(v_tacticSeqs_412_);
lean_dec_ref(v_barTks_413_);
return v___x_414_;
}
else
{
lean_object* v___x_406_; lean_object* v___x_407_; 
lean_dec(v_x_393_);
v___x_406_ = l_Lean_Fmt_Error_partialFormatter;
v___x_407_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_407_, 0, v___x_406_);
lean_ctor_set(v___x_407_, 1, v_a_395_);
return v___x_407_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtFirstPar___boxed(lean_object* v_x_415_, lean_object* v_a_416_, lean_object* v_a_417_){
_start:
{
lean_object* v_res_418_; 
v_res_418_ = l_Lean_Fmt_fmtFirstPar(v_x_415_, v_a_416_, v_a_417_);
lean_dec_ref(v_a_416_);
return v_res_418_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtFirstPar___regBuiltin_Lean_Fmt_fmtFirstPar__1(){
_start:
{
lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; 
v___x_425_ = l_Lean_Fmt_fmtAttribute;
v___x_426_ = ((lean_object*)(l_Lean_Fmt_fmtFirstPar___closed__1));
v___x_427_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtFirstPar___regBuiltin_Lean_Fmt_fmtFirstPar__1___closed__1));
v___x_428_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtFirstPar___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_425_, v___x_426_, v___x_427_, v___x_428_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtFirstPar___regBuiltin_Lean_Fmt_fmtFirstPar__1___boxed(lean_object* v_a_431_){
_start:
{
lean_object* v_res_432_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtFirstPar___regBuiltin_Lean_Fmt_fmtFirstPar__1();
v_res_432_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_432_, 0, _res.v0);
}
return v_res_432_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTryResult(lean_object* v_x_439_, lean_object* v_a_440_, lean_object* v_a_441_){
_start:
{
lean_object* v___x_442_; uint8_t v___x_443_; 
v___x_442_ = ((lean_object*)(l_Lean_Fmt_fmtTryResult___closed__1));
lean_inc(v_x_439_);
v___x_443_ = l_Lean_Syntax_isOfKind(v_x_439_, v___x_442_);
if (v___x_443_ == 0)
{
lean_object* v___x_444_; lean_object* v___x_445_; 
lean_dec(v_x_439_);
v___x_444_ = l_Lean_Fmt_Error_partialFormatter;
v___x_445_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_445_, 0, v___x_444_);
lean_ctor_set(v___x_445_, 1, v_a_441_);
return v___x_445_;
}
else
{
lean_object* v___x_446_; lean_object* v_trySuggestionsTk_447_; lean_object* v___x_448_; 
v___x_446_ = lean_unsigned_to_nat(0u);
v_trySuggestionsTk_447_ = l_Lean_Syntax_getArg(v_x_439_, v___x_446_);
v___x_448_ = l_Lean_Fmt_fmt(v_trySuggestionsTk_447_, v_a_440_, v_a_441_);
if (lean_ptr_tag(v___x_448_) == 0)
{
lean_object* v_a_449_; lean_object* v_a_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v_tactics_453_; lean_object* v___x_454_; 
v_a_449_ = lean_ctor_get(v___x_448_, 0);
lean_inc(v_a_449_);
v_a_450_ = lean_ctor_get(v___x_448_, 1);
lean_inc(v_a_450_);
lean_dec_ref_known(v___x_448_, 2);
v___x_451_ = lean_unsigned_to_nat(1u);
v___x_452_ = l_Lean_Syntax_getArg(v_x_439_, v___x_451_);
lean_dec(v_x_439_);
v_tactics_453_ = l_Lean_Syntax_getArgs(v___x_452_);
lean_dec(v___x_452_);
v___x_454_ = l_Lean_Fmt_fmtArray___redArg(v_tactics_453_, v_a_440_, v_a_450_);
if (lean_ptr_tag(v___x_454_) == 0)
{
lean_object* v_a_455_; lean_object* v_a_456_; lean_object* v___x_458_; uint8_t v_isShared_459_; uint8_t v_isSharedCheck_469_; 
v_a_455_ = lean_ctor_get(v___x_454_, 0);
v_a_456_ = lean_ctor_get(v___x_454_, 1);
v_isSharedCheck_469_ = !lean_is_exclusive(v___x_454_);
if (v_isSharedCheck_469_ == 0)
{
v___x_458_ = v___x_454_;
v_isShared_459_ = v_isSharedCheck_469_;
goto v_resetjp_457_;
}
else
{
lean_inc(v_a_456_);
lean_inc(v_a_455_);
lean_dec(v___x_454_);
v___x_458_ = lean_box(0);
v_isShared_459_ = v_isSharedCheck_469_;
goto v_resetjp_457_;
}
v_resetjp_457_:
{
lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; uint8_t v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_467_; 
v___x_460_ = lean_mk_empty_array_with_capacity(v___x_451_);
v___x_461_ = lean_array_push(v___x_460_, v_a_449_);
v___x_462_ = l_Array_append___redArg(v___x_461_, v_a_455_);
lean_dec(v_a_455_);
v___x_463_ = 0;
v___x_464_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_464_, 0, v___x_443_);
lean_ctor_set_uint8(v___x_464_, 1, v___x_463_);
lean_ctor_set_uint8(v___x_464_, 2, v___x_463_);
lean_ctor_set_uint8(v___x_464_, 3, v___x_463_);
v___x_465_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_462_, v___x_464_);
if (v_isShared_459_ == 0)
{
lean_ctor_set(v___x_458_, 0, v___x_465_);
v___x_467_ = v___x_458_;
goto v_reusejp_466_;
}
else
{
lean_object* v_reuseFailAlloc_468_; 
v_reuseFailAlloc_468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_468_, 0, v___x_465_);
lean_ctor_set(v_reuseFailAlloc_468_, 1, v_a_456_);
v___x_467_ = v_reuseFailAlloc_468_;
goto v_reusejp_466_;
}
v_reusejp_466_:
{
return v___x_467_;
}
}
}
else
{
lean_object* v_a_470_; lean_object* v_a_471_; lean_object* v___x_473_; uint8_t v_isShared_474_; uint8_t v_isSharedCheck_478_; 
lean_dec(v_a_449_);
v_a_470_ = lean_ctor_get(v___x_454_, 0);
v_a_471_ = lean_ctor_get(v___x_454_, 1);
v_isSharedCheck_478_ = !lean_is_exclusive(v___x_454_);
if (v_isSharedCheck_478_ == 0)
{
v___x_473_ = v___x_454_;
v_isShared_474_ = v_isSharedCheck_478_;
goto v_resetjp_472_;
}
else
{
lean_inc(v_a_471_);
lean_inc(v_a_470_);
lean_dec(v___x_454_);
v___x_473_ = lean_box(0);
v_isShared_474_ = v_isSharedCheck_478_;
goto v_resetjp_472_;
}
v_resetjp_472_:
{
lean_object* v___x_476_; 
if (v_isShared_474_ == 0)
{
v___x_476_ = v___x_473_;
goto v_reusejp_475_;
}
else
{
lean_object* v_reuseFailAlloc_477_; 
v_reuseFailAlloc_477_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_477_, 0, v_a_470_);
lean_ctor_set(v_reuseFailAlloc_477_, 1, v_a_471_);
v___x_476_ = v_reuseFailAlloc_477_;
goto v_reusejp_475_;
}
v_reusejp_475_:
{
return v___x_476_;
}
}
}
}
else
{
lean_dec(v_x_439_);
return v___x_448_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTryResult___boxed(lean_object* v_x_479_, lean_object* v_a_480_, lean_object* v_a_481_){
_start:
{
lean_object* v_res_482_; 
v_res_482_ = l_Lean_Fmt_fmtTryResult(v_x_479_, v_a_480_, v_a_481_);
lean_dec_ref(v_a_480_);
return v_res_482_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryResult___regBuiltin_Lean_Fmt_fmtTryResult__1(){
_start:
{
lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; 
v___x_489_ = l_Lean_Fmt_fmtAttribute;
v___x_490_ = ((lean_object*)(l_Lean_Fmt_fmtTryResult___closed__1));
v___x_491_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryResult___regBuiltin_Lean_Fmt_fmtTryResult__1___closed__1));
v___x_492_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTryResult___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_489_, v___x_490_, v___x_491_, v___x_492_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryResult___regBuiltin_Lean_Fmt_fmtTryResult__1___boxed(lean_object* v_a_495_){
_start:
{
lean_object* v_res_496_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryResult___regBuiltin_Lean_Fmt_fmtTryResult__1();
v_res_496_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_496_, 0, _res.v0);
}
return v_res_496_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRegisterTryTactic(lean_object* v_x_515_, lean_object* v_a_516_, lean_object* v_a_517_){
_start:
{
lean_object* v___x_518_; uint8_t v___x_519_; 
v___x_518_ = ((lean_object*)(l_Lean_Fmt_fmtRegisterTryTactic___closed__2));
lean_inc(v_x_515_);
v___x_519_ = l_Lean_Syntax_isOfKind(v_x_515_, v___x_518_);
if (v___x_519_ == 0)
{
lean_object* v___x_520_; lean_object* v___x_521_; 
lean_dec(v_x_515_);
v___x_520_ = l_Lean_Fmt_Error_partialFormatter;
v___x_521_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_521_, 0, v___x_520_);
lean_ctor_set(v___x_521_, 1, v_a_517_);
return v___x_521_;
}
else
{
lean_object* v___x_522_; lean_object* v___y_524_; lean_object* v___y_525_; lean_object* v___y_526_; lean_object* v___y_527_; lean_object* v___y_528_; lean_object* v___y_529_; lean_object* v___y_530_; lean_object* v___y_531_; lean_object* v___y_532_; lean_object* v___y_533_; lean_object* v___y_553_; lean_object* v___y_554_; lean_object* v_lbTk_x3f_555_; lean_object* v_priorityTk_x3f_556_; lean_object* v_colonEqTk_x3f_557_; lean_object* v_priority_x3f_558_; lean_object* v_rbTk_x3f_559_; lean_object* v___y_560_; lean_object* v___y_561_; lean_object* v_docComment_x3f_583_; lean_object* v___y_584_; lean_object* v___y_585_; lean_object* v___x_612_; uint8_t v___x_613_; 
v___x_522_ = lean_unsigned_to_nat(0u);
v___x_612_ = l_Lean_Syntax_getArg(v_x_515_, v___x_522_);
v___x_613_ = l_Lean_Syntax_isNone(v___x_612_);
if (v___x_613_ == 0)
{
lean_object* v___x_614_; uint8_t v___x_615_; 
v___x_614_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_612_);
v___x_615_ = l_Lean_Syntax_matchesNull(v___x_612_, v___x_614_);
if (v___x_615_ == 0)
{
lean_object* v___x_616_; lean_object* v___x_617_; 
lean_dec(v___x_612_);
lean_dec(v_x_515_);
v___x_616_ = l_Lean_Fmt_Error_partialFormatter;
v___x_617_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_617_, 0, v___x_616_);
lean_ctor_set(v___x_617_, 1, v_a_517_);
return v___x_617_;
}
else
{
lean_object* v_docComment_x3f_618_; lean_object* v___x_619_; uint8_t v___x_620_; 
v_docComment_x3f_618_ = l_Lean_Syntax_getArg(v___x_612_, v___x_522_);
lean_dec(v___x_612_);
v___x_619_ = ((lean_object*)(l_Lean_Fmt_fmtRegisterTryTactic___closed__7));
lean_inc(v_docComment_x3f_618_);
v___x_620_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_618_, v___x_619_);
if (v___x_620_ == 0)
{
lean_object* v___x_621_; lean_object* v___x_622_; 
lean_dec(v_docComment_x3f_618_);
lean_dec(v_x_515_);
v___x_621_ = l_Lean_Fmt_Error_partialFormatter;
v___x_622_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_622_, 0, v___x_621_);
lean_ctor_set(v___x_622_, 1, v_a_517_);
return v___x_622_;
}
else
{
lean_object* v___x_623_; 
v___x_623_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_623_, 0, v_docComment_x3f_618_);
v_docComment_x3f_583_ = v___x_623_;
v___y_584_ = v_a_516_;
v___y_585_ = v_a_517_;
goto v___jp_582_;
}
}
}
else
{
lean_object* v___x_624_; 
lean_dec(v___x_612_);
v___x_624_ = lean_box(0);
v_docComment_x3f_583_ = v___x_624_;
v___y_584_ = v_a_516_;
v___y_585_ = v_a_517_;
goto v___jp_582_;
}
v___jp_523_:
{
lean_object* v___x_534_; 
v___x_534_ = l_Lean_Fmt_fmtNamedArgumentTerm_x3f(v___y_532_, v___y_529_, v___y_528_, v___y_533_, v___y_531_, v___y_525_, v___y_524_);
if (lean_ptr_tag(v___x_534_) == 0)
{
lean_object* v_a_535_; lean_object* v_a_536_; lean_object* v___x_537_; 
v_a_535_ = lean_ctor_get(v___x_534_, 0);
lean_inc(v_a_535_);
v_a_536_ = lean_ctor_get(v___x_534_, 1);
lean_inc(v_a_536_);
lean_dec_ref_known(v___x_534_, 2);
v___x_537_ = l_Lean_Fmt_fmt(v___y_526_, v___y_525_, v_a_536_);
if (lean_ptr_tag(v___x_537_) == 0)
{
lean_object* v_a_538_; lean_object* v_a_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; uint8_t v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; uint8_t v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; 
v_a_538_ = lean_ctor_get(v___x_537_, 0);
lean_inc(v_a_538_);
v_a_539_ = lean_ctor_get(v___x_537_, 1);
lean_inc(v_a_539_);
lean_dec_ref_known(v___x_537_, 2);
v___x_540_ = lean_unsigned_to_nat(2u);
v___x_541_ = lean_mk_empty_array_with_capacity(v___x_540_);
v___x_542_ = lean_array_push(v___x_541_, v___y_530_);
v___x_543_ = lean_array_push(v___x_542_, v_a_535_);
v___x_544_ = 0;
v___x_545_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_545_, 0, v___x_519_);
lean_ctor_set_uint8(v___x_545_, 1, v___x_544_);
lean_ctor_set_uint8(v___x_545_, 2, v___x_544_);
lean_ctor_set_uint8(v___x_545_, 3, v___x_544_);
v___x_546_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_543_, v___x_545_);
v___x_547_ = 1;
v___x_548_ = l_Lean_Fmt_Layouts_keywordPrefixedSeq(v___x_546_, v_a_538_, v___x_547_);
v___x_549_ = lean_box(0);
v___x_550_ = ((lean_object*)(l_Lean_Fmt_fmtRegisterTryTactic___closed__3));
v___x_551_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_527_, v___x_549_, v___x_550_, v___x_548_, v___y_525_, v_a_539_);
return v___x_551_;
}
else
{
lean_dec(v_a_535_);
lean_dec_ref(v___y_530_);
lean_dec(v___y_527_);
return v___x_537_;
}
}
else
{
lean_dec_ref(v___y_530_);
lean_dec(v___y_527_);
lean_dec(v___y_526_);
return v___x_534_;
}
}
v___jp_552_:
{
lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; uint8_t v___x_565_; 
v___x_562_ = lean_unsigned_to_nat(3u);
v___x_563_ = l_Lean_Syntax_getArg(v_x_515_, v___x_562_);
lean_dec(v_x_515_);
v___x_564_ = ((lean_object*)(l_Lean_Fmt_fmtTryTraceWith___closed__3));
lean_inc(v___x_563_);
v___x_565_ = l_Lean_Syntax_isOfKind(v___x_563_, v___x_564_);
if (v___x_565_ == 0)
{
lean_object* v___x_566_; lean_object* v___x_567_; 
lean_dec(v___x_563_);
lean_dec(v_rbTk_x3f_559_);
lean_dec(v_priority_x3f_558_);
lean_dec(v_colonEqTk_x3f_557_);
lean_dec(v_priorityTk_x3f_556_);
lean_dec(v_lbTk_x3f_555_);
lean_dec(v___y_554_);
lean_dec(v___y_553_);
v___x_566_ = l_Lean_Fmt_Error_partialFormatter;
v___x_567_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_567_, 0, v___x_566_);
lean_ctor_set(v___x_567_, 1, v___y_561_);
return v___x_567_;
}
else
{
lean_object* v___x_568_; 
v___x_568_ = l_Lean_Fmt_fmt(v___y_553_, v___y_560_, v___y_561_);
if (lean_ptr_tag(v___x_568_) == 0)
{
if (!lean_is_scalar(v_priority_x3f_558_))
{
lean_object* v_a_572_; lean_object* v_a_573_; lean_object* v_val_574_; lean_object* v___x_576_; uint8_t v_isShared_577_; uint8_t v_isSharedCheck_581_; 
v_a_572_ = lean_ctor_get(v___x_568_, 0);
lean_inc(v_a_572_);
v_a_573_ = lean_ctor_get(v___x_568_, 1);
lean_inc(v_a_573_);
lean_dec_ref_known(v___x_568_, 2);
v_val_574_ = lean_ctor_get(v_priority_x3f_558_, 0);
v_isSharedCheck_581_ = !lean_is_exclusive(v_priority_x3f_558_);
if (v_isSharedCheck_581_ == 0)
{
v___x_576_ = v_priority_x3f_558_;
v_isShared_577_ = v_isSharedCheck_581_;
goto v_resetjp_575_;
}
else
{
lean_inc(v_val_574_);
lean_dec(v_priority_x3f_558_);
v___x_576_ = lean_box(0);
v_isShared_577_ = v_isSharedCheck_581_;
goto v_resetjp_575_;
}
v_resetjp_575_:
{
lean_object* v___x_579_; 
if (v_isShared_577_ == 0)
{
v___x_579_ = v___x_576_;
goto v_reusejp_578_;
}
else
{
lean_object* v_reuseFailAlloc_580_; 
v_reuseFailAlloc_580_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_580_, 0, v_val_574_);
v___x_579_ = v_reuseFailAlloc_580_;
goto v_reusejp_578_;
}
v_reusejp_578_:
{
v___y_524_ = v_a_573_;
v___y_525_ = v___y_560_;
v___y_526_ = v___x_563_;
v___y_527_ = v___y_554_;
v___y_528_ = v_colonEqTk_x3f_557_;
v___y_529_ = v_priorityTk_x3f_556_;
v___y_530_ = v_a_572_;
v___y_531_ = v_rbTk_x3f_559_;
v___y_532_ = v_lbTk_x3f_555_;
v___y_533_ = v___x_579_;
goto v___jp_523_;
}
}
}
else
{
lean_object* v_a_569_; lean_object* v_a_570_; lean_object* v___x_571_; 
v_a_569_ = lean_ctor_get(v___x_568_, 0);
lean_inc(v_a_569_);
v_a_570_ = lean_ctor_get(v___x_568_, 1);
lean_inc(v_a_570_);
lean_dec_ref_known(v___x_568_, 2);
v___x_571_ = lean_box(0);
v___y_524_ = v_a_570_;
v___y_525_ = v___y_560_;
v___y_526_ = v___x_563_;
v___y_527_ = v___y_554_;
v___y_528_ = v_colonEqTk_x3f_557_;
v___y_529_ = v_priorityTk_x3f_556_;
v___y_530_ = v_a_569_;
v___y_531_ = v_rbTk_x3f_559_;
v___y_532_ = v_lbTk_x3f_555_;
v___y_533_ = v___x_571_;
goto v___jp_523_;
}
}
else
{
lean_dec(v___x_563_);
lean_dec(v_rbTk_x3f_559_);
lean_dec(v_priority_x3f_558_);
lean_dec(v_colonEqTk_x3f_557_);
lean_dec(v_priorityTk_x3f_556_);
lean_dec(v_lbTk_x3f_555_);
lean_dec(v___y_554_);
return v___x_568_;
}
}
}
v___jp_582_:
{
lean_object* v___x_586_; lean_object* v_registerTk_587_; lean_object* v___x_588_; lean_object* v___x_589_; uint8_t v___x_590_; 
v___x_586_ = lean_unsigned_to_nat(1u);
v_registerTk_587_ = l_Lean_Syntax_getArg(v_x_515_, v___x_586_);
v___x_588_ = lean_unsigned_to_nat(2u);
v___x_589_ = l_Lean_Syntax_getArg(v_x_515_, v___x_588_);
v___x_590_ = l_Lean_Syntax_isNone(v___x_589_);
if (v___x_590_ == 0)
{
lean_object* v___x_591_; uint8_t v___x_592_; 
v___x_591_ = lean_unsigned_to_nat(5u);
lean_inc(v___x_589_);
v___x_592_ = l_Lean_Syntax_matchesNull(v___x_589_, v___x_591_);
if (v___x_592_ == 0)
{
lean_object* v___x_593_; lean_object* v___x_594_; 
lean_dec(v___x_589_);
lean_dec(v_registerTk_587_);
lean_dec(v_docComment_x3f_583_);
lean_dec(v_x_515_);
v___x_593_ = l_Lean_Fmt_Error_partialFormatter;
v___x_594_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_594_, 0, v___x_593_);
lean_ctor_set(v___x_594_, 1, v___y_585_);
return v___x_594_;
}
else
{
lean_object* v___x_595_; lean_object* v_priority_x3f_596_; lean_object* v___x_597_; uint8_t v___x_598_; 
v___x_595_ = lean_unsigned_to_nat(3u);
v_priority_x3f_596_ = l_Lean_Syntax_getArg(v___x_589_, v___x_595_);
v___x_597_ = ((lean_object*)(l_Lean_Fmt_fmtRegisterTryTactic___closed__5));
lean_inc(v_priority_x3f_596_);
v___x_598_ = l_Lean_Syntax_isOfKind(v_priority_x3f_596_, v___x_597_);
if (v___x_598_ == 0)
{
lean_object* v___x_599_; lean_object* v___x_600_; 
lean_dec(v_priority_x3f_596_);
lean_dec(v___x_589_);
lean_dec(v_registerTk_587_);
lean_dec(v_docComment_x3f_583_);
lean_dec(v_x_515_);
v___x_599_ = l_Lean_Fmt_Error_partialFormatter;
v___x_600_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_600_, 0, v___x_599_);
lean_ctor_set(v___x_600_, 1, v___y_585_);
return v___x_600_;
}
else
{
lean_object* v_lbTk_x3f_601_; lean_object* v_priorityTk_x3f_602_; lean_object* v_colonEqTk_x3f_603_; lean_object* v___x_604_; lean_object* v_rbTk_x3f_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; 
v_lbTk_x3f_601_ = l_Lean_Syntax_getArg(v___x_589_, v___x_522_);
v_priorityTk_x3f_602_ = l_Lean_Syntax_getArg(v___x_589_, v___x_586_);
v_colonEqTk_x3f_603_ = l_Lean_Syntax_getArg(v___x_589_, v___x_588_);
v___x_604_ = lean_unsigned_to_nat(4u);
v_rbTk_x3f_605_ = l_Lean_Syntax_getArg(v___x_589_, v___x_604_);
lean_dec(v___x_589_);
v___x_606_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_606_, 0, v_lbTk_x3f_601_);
v___x_607_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_607_, 0, v_priorityTk_x3f_602_);
v___x_608_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_608_, 0, v_colonEqTk_x3f_603_);
v___x_609_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_609_, 0, v_priority_x3f_596_);
v___x_610_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_610_, 0, v_rbTk_x3f_605_);
v___y_553_ = v_registerTk_587_;
v___y_554_ = v_docComment_x3f_583_;
v_lbTk_x3f_555_ = v___x_606_;
v_priorityTk_x3f_556_ = v___x_607_;
v_colonEqTk_x3f_557_ = v___x_608_;
v_priority_x3f_558_ = v___x_609_;
v_rbTk_x3f_559_ = v___x_610_;
v___y_560_ = v___y_584_;
v___y_561_ = v___y_585_;
goto v___jp_552_;
}
}
}
else
{
lean_object* v___x_611_; 
lean_dec(v___x_589_);
v___x_611_ = lean_box(0);
v___y_553_ = v_registerTk_587_;
v___y_554_ = v_docComment_x3f_583_;
v_lbTk_x3f_555_ = v___x_611_;
v_priorityTk_x3f_556_ = v___x_611_;
v_colonEqTk_x3f_557_ = v___x_611_;
v_priority_x3f_558_ = v___x_611_;
v_rbTk_x3f_559_ = v___x_611_;
v___y_560_ = v___y_584_;
v___y_561_ = v___y_585_;
goto v___jp_552_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRegisterTryTactic___boxed(lean_object* v_x_625_, lean_object* v_a_626_, lean_object* v_a_627_){
_start:
{
lean_object* v_res_628_; 
v_res_628_ = l_Lean_Fmt_fmtRegisterTryTactic(v_x_625_, v_a_626_, v_a_627_);
lean_dec_ref(v_a_626_);
return v_res_628_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtRegisterTryTactic___regBuiltin_Lean_Fmt_fmtRegisterTryTactic__1(){
_start:
{
lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; 
v___x_635_ = l_Lean_Fmt_fmtAttribute;
v___x_636_ = ((lean_object*)(l_Lean_Fmt_fmtRegisterTryTactic___closed__2));
v___x_637_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtRegisterTryTactic___regBuiltin_Lean_Fmt_fmtRegisterTryTactic__1___closed__1));
v___x_638_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRegisterTryTactic___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_635_, v___x_636_, v___x_637_, v___x_638_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtRegisterTryTactic___regBuiltin_Lean_Fmt_fmtRegisterTryTactic__1___boxed(lean_object* v_a_641_){
_start:
{
lean_object* v_res_642_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtRegisterTryTactic___regBuiltin_Lean_Fmt_fmtRegisterTryTactic__1();
v_res_642_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_642_, 0, _res.v0);
}
return v_res_642_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Init_Try(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTrace___regBuiltin_Lean_Fmt_fmtTryTrace__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryTraceWith___regBuiltin_Lean_Fmt_fmtTryTraceWith__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAll___regBuiltin_Lean_Fmt_fmtAttemptAll__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtAttemptAllPar___regBuiltin_Lean_Fmt_fmtAttemptAllPar__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtFirstPar___regBuiltin_Lean_Fmt_fmtFirstPar__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtTryResult___regBuiltin_Lean_Fmt_fmtTryResult__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Try_0__Lean_Fmt_fmtRegisterTryTactic___regBuiltin_Lean_Fmt_fmtRegisterTryTactic__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_Try(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Init_Try(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_Try(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Init_Try(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Init_Try(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Try(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Init_Try(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Init_Try(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Init_Try(builtin);
}
#ifdef __cplusplus
}
#endif
