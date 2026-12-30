// Lean compiler output
// Module: Lean.Fmt.Formatters.Init.Guard
// Imports: public import Lean.Fmt.FmtM.Basic meta import Init.Guard import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_infixOperator(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_prefixOperator(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_typeAscription(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_fmtAttribute;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_getStxArg_x21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardColon(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardColon___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "colon"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(158, 254, 84, 58, 178, 14, 199, 231)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__3_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__4 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__4_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtGuardColon"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__5 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__5_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__6_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(217, 151, 25, 252, 6, 51, 161, 59)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__6 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardColonEq(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardColonEq___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "colonEq"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(117, 195, 203, 230, 89, 211, 239, 47)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtGuardColonEq"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(183, 237, 0, 65, 91, 249, 11, 203)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardEqual(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardEqual___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "equal"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 80, 62, 47, 176, 56, 79, 244)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtGuardEqual"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(198, 59, 199, 143, 35, 96, 60, 120)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___boxed(lean_object*);
static const lean_ctor_object l_Lean_Fmt_fmtGuardExprLike___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 1}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 1, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_fmtGuardExprLike___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGuardExprLike___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGuardExprLike___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_fmtGuardExprLike___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGuardExprLike___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardExprLike(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardExprLike___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGuardExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Fmt_fmtGuardExpr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGuardExpr___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtGuardExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "guardExpr"};
static const lean_object* l_Lean_Fmt_fmtGuardExpr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGuardExpr___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_fmtGuardExpr___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardExpr___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardExpr___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardExpr___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardExpr___closed__2_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGuardExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardExpr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardExpr___closed__2_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGuardExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(81, 0, 57, 230, 6, 90, 102, 33)}};
static const lean_object* l_Lean_Fmt_fmtGuardExpr___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGuardExpr___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardExpr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardExpr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExpr___regBuiltin_Lean_Fmt_fmtGuardExpr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtGuardExpr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExpr___regBuiltin_Lean_Fmt_fmtGuardExpr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExpr___regBuiltin_Lean_Fmt_fmtGuardExpr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExpr___regBuiltin_Lean_Fmt_fmtGuardExpr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExpr___regBuiltin_Lean_Fmt_fmtGuardExpr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExpr___regBuiltin_Lean_Fmt_fmtGuardExpr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExpr___regBuiltin_Lean_Fmt_fmtGuardExpr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExpr___regBuiltin_Lean_Fmt_fmtGuardExpr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExpr___regBuiltin_Lean_Fmt_fmtGuardExpr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 94, 165, 38, 82, 211, 51, 5)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExpr___regBuiltin_Lean_Fmt_fmtGuardExpr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExpr___regBuiltin_Lean_Fmt_fmtGuardExpr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExpr___regBuiltin_Lean_Fmt_fmtGuardExpr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExpr___regBuiltin_Lean_Fmt_fmtGuardExpr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGuardExprConv___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "guardExprConv"};
static const lean_object* l_Lean_Fmt_fmtGuardExprConv___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGuardExprConv___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGuardExprConv___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardExprConv___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardExprConv___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardExprConv___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardExprConv___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGuardExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardExprConv___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardExprConv___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGuardExprConv___closed__0_value),LEAN_SCALAR_PTR_LITERAL(35, 204, 249, 180, 228, 44, 37, 243)}};
static const lean_object* l_Lean_Fmt_fmtGuardExprConv___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGuardExprConv___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardExprConv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardExprConv___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprConv___regBuiltin_Lean_Fmt_fmtGuardExprConv__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtGuardExprConv"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprConv___regBuiltin_Lean_Fmt_fmtGuardExprConv__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprConv___regBuiltin_Lean_Fmt_fmtGuardExprConv__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprConv___regBuiltin_Lean_Fmt_fmtGuardExprConv__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprConv___regBuiltin_Lean_Fmt_fmtGuardExprConv__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprConv___regBuiltin_Lean_Fmt_fmtGuardExprConv__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprConv___regBuiltin_Lean_Fmt_fmtGuardExprConv__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprConv___regBuiltin_Lean_Fmt_fmtGuardExprConv__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprConv___regBuiltin_Lean_Fmt_fmtGuardExprConv__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(185, 126, 12, 125, 170, 88, 153, 89)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprConv___regBuiltin_Lean_Fmt_fmtGuardExprConv__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprConv___regBuiltin_Lean_Fmt_fmtGuardExprConv__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprConv___regBuiltin_Lean_Fmt_fmtGuardExprConv__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprConv___regBuiltin_Lean_Fmt_fmtGuardExprConv__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGuardExprCmd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lean_Fmt_fmtGuardExprCmd___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGuardExprCmd___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtGuardExprCmd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "guardExprCmd"};
static const lean_object* l_Lean_Fmt_fmtGuardExprCmd___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGuardExprCmd___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_fmtGuardExprCmd___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardExprCmd___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardExprCmd___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardExprCmd___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardExprCmd___closed__2_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGuardExprCmd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardExprCmd___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardExprCmd___closed__2_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGuardExprCmd___closed__1_value),LEAN_SCALAR_PTR_LITERAL(157, 243, 228, 205, 228, 23, 93, 39)}};
static const lean_object* l_Lean_Fmt_fmtGuardExprCmd___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGuardExprCmd___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardExprCmd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardExprCmd___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprCmd___regBuiltin_Lean_Fmt_fmtGuardExprCmd__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtGuardExprCmd"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprCmd___regBuiltin_Lean_Fmt_fmtGuardExprCmd__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprCmd___regBuiltin_Lean_Fmt_fmtGuardExprCmd__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprCmd___regBuiltin_Lean_Fmt_fmtGuardExprCmd__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprCmd___regBuiltin_Lean_Fmt_fmtGuardExprCmd__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprCmd___regBuiltin_Lean_Fmt_fmtGuardExprCmd__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprCmd___regBuiltin_Lean_Fmt_fmtGuardExprCmd__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprCmd___regBuiltin_Lean_Fmt_fmtGuardExprCmd__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprCmd___regBuiltin_Lean_Fmt_fmtGuardExprCmd__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(32, 165, 172, 99, 49, 70, 20, 155)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprCmd___regBuiltin_Lean_Fmt_fmtGuardExprCmd__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprCmd___regBuiltin_Lean_Fmt_fmtGuardExprCmd__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprCmd___regBuiltin_Lean_Fmt_fmtGuardExprCmd__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprCmd___regBuiltin_Lean_Fmt_fmtGuardExprCmd__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardTargetLike(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardTargetLike___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGuardTarget___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "guardTarget"};
static const lean_object* l_Lean_Fmt_fmtGuardTarget___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGuardTarget___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGuardTarget___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardTarget___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardTarget___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardTarget___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardTarget___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGuardExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardTarget___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardTarget___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGuardTarget___closed__0_value),LEAN_SCALAR_PTR_LITERAL(194, 4, 80, 225, 8, 32, 178, 134)}};
static const lean_object* l_Lean_Fmt_fmtGuardTarget___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGuardTarget___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardTarget(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardTarget___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTarget___regBuiltin_Lean_Fmt_fmtGuardTarget__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtGuardTarget"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTarget___regBuiltin_Lean_Fmt_fmtGuardTarget__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTarget___regBuiltin_Lean_Fmt_fmtGuardTarget__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTarget___regBuiltin_Lean_Fmt_fmtGuardTarget__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTarget___regBuiltin_Lean_Fmt_fmtGuardTarget__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTarget___regBuiltin_Lean_Fmt_fmtGuardTarget__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTarget___regBuiltin_Lean_Fmt_fmtGuardTarget__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTarget___regBuiltin_Lean_Fmt_fmtGuardTarget__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTarget___regBuiltin_Lean_Fmt_fmtGuardTarget__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 193, 186, 185, 132, 33, 72, 90)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTarget___regBuiltin_Lean_Fmt_fmtGuardTarget__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTarget___regBuiltin_Lean_Fmt_fmtGuardTarget__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTarget___regBuiltin_Lean_Fmt_fmtGuardTarget__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTarget___regBuiltin_Lean_Fmt_fmtGuardTarget__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGuardTargetConv___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "guardTargetConv"};
static const lean_object* l_Lean_Fmt_fmtGuardTargetConv___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGuardTargetConv___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGuardTargetConv___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardTargetConv___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardTargetConv___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardTargetConv___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardTargetConv___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGuardExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardTargetConv___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardTargetConv___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGuardTargetConv___closed__0_value),LEAN_SCALAR_PTR_LITERAL(9, 167, 126, 167, 155, 13, 186, 15)}};
static const lean_object* l_Lean_Fmt_fmtGuardTargetConv___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGuardTargetConv___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardTargetConv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardTargetConv___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTargetConv___regBuiltin_Lean_Fmt_fmtGuardTargetConv__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtGuardTargetConv"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTargetConv___regBuiltin_Lean_Fmt_fmtGuardTargetConv__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTargetConv___regBuiltin_Lean_Fmt_fmtGuardTargetConv__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTargetConv___regBuiltin_Lean_Fmt_fmtGuardTargetConv__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTargetConv___regBuiltin_Lean_Fmt_fmtGuardTargetConv__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTargetConv___regBuiltin_Lean_Fmt_fmtGuardTargetConv__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTargetConv___regBuiltin_Lean_Fmt_fmtGuardTargetConv__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTargetConv___regBuiltin_Lean_Fmt_fmtGuardTargetConv__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTargetConv___regBuiltin_Lean_Fmt_fmtGuardTargetConv__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(231, 87, 135, 206, 232, 120, 77, 243)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTargetConv___regBuiltin_Lean_Fmt_fmtGuardTargetConv__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTargetConv___regBuiltin_Lean_Fmt_fmtGuardTargetConv__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTargetConv___regBuiltin_Lean_Fmt_fmtGuardTargetConv__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTargetConv___regBuiltin_Lean_Fmt_fmtGuardTargetConv__1___boxed(lean_object*);
static const lean_ctor_object l_Lean_Fmt_fmtGuardHypLike___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 1, 1, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_fmtGuardHypLike___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGuardHypLike___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardHypLike(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardHypLike___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGuardHyp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "guardHyp"};
static const lean_object* l_Lean_Fmt_fmtGuardHyp___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGuardHyp___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGuardHyp___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardHyp___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardHyp___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardHyp___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardHyp___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGuardExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardHyp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardHyp___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGuardHyp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(3, 79, 231, 38, 72, 47, 167, 177)}};
static const lean_object* l_Lean_Fmt_fmtGuardHyp___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGuardHyp___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardHyp(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardHyp___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHyp___regBuiltin_Lean_Fmt_fmtGuardHyp__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtGuardHyp"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHyp___regBuiltin_Lean_Fmt_fmtGuardHyp__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHyp___regBuiltin_Lean_Fmt_fmtGuardHyp__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHyp___regBuiltin_Lean_Fmt_fmtGuardHyp__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHyp___regBuiltin_Lean_Fmt_fmtGuardHyp__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHyp___regBuiltin_Lean_Fmt_fmtGuardHyp__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHyp___regBuiltin_Lean_Fmt_fmtGuardHyp__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHyp___regBuiltin_Lean_Fmt_fmtGuardHyp__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHyp___regBuiltin_Lean_Fmt_fmtGuardHyp__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(64, 167, 84, 129, 91, 92, 221, 63)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHyp___regBuiltin_Lean_Fmt_fmtGuardHyp__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHyp___regBuiltin_Lean_Fmt_fmtGuardHyp__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHyp___regBuiltin_Lean_Fmt_fmtGuardHyp__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHyp___regBuiltin_Lean_Fmt_fmtGuardHyp__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGuardHypConv___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "guardHypConv"};
static const lean_object* l_Lean_Fmt_fmtGuardHypConv___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGuardHypConv___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGuardHypConv___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardHypConv___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardHypConv___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardHypConv___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardHypConv___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGuardExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardHypConv___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardHypConv___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGuardHypConv___closed__0_value),LEAN_SCALAR_PTR_LITERAL(249, 4, 67, 240, 71, 133, 21, 138)}};
static const lean_object* l_Lean_Fmt_fmtGuardHypConv___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGuardHypConv___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardHypConv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardHypConv___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHypConv___regBuiltin_Lean_Fmt_fmtGuardHypConv__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtGuardHypConv"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHypConv___regBuiltin_Lean_Fmt_fmtGuardHypConv__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHypConv___regBuiltin_Lean_Fmt_fmtGuardHypConv__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHypConv___regBuiltin_Lean_Fmt_fmtGuardHypConv__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHypConv___regBuiltin_Lean_Fmt_fmtGuardHypConv__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHypConv___regBuiltin_Lean_Fmt_fmtGuardHypConv__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHypConv___regBuiltin_Lean_Fmt_fmtGuardHypConv__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHypConv___regBuiltin_Lean_Fmt_fmtGuardHypConv__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHypConv___regBuiltin_Lean_Fmt_fmtGuardHypConv__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 106, 1, 115, 249, 132, 51, 42)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHypConv___regBuiltin_Lean_Fmt_fmtGuardHypConv__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHypConv___regBuiltin_Lean_Fmt_fmtGuardHypConv__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHypConv___regBuiltin_Lean_Fmt_fmtGuardHypConv__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHypConv___regBuiltin_Lean_Fmt_fmtGuardHypConv__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGuardCmd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "guardCmd"};
static const lean_object* l_Lean_Fmt_fmtGuardCmd___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGuardCmd___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGuardCmd___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardCmd___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardCmd___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardCmd___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardCmd___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGuardExprCmd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtGuardCmd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGuardCmd___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGuardCmd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(119, 150, 251, 111, 125, 167, 179, 116)}};
static const lean_object* l_Lean_Fmt_fmtGuardCmd___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGuardCmd___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardCmd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardCmd___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardCmd___regBuiltin_Lean_Fmt_fmtGuardCmd__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtGuardCmd"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardCmd___regBuiltin_Lean_Fmt_fmtGuardCmd__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardCmd___regBuiltin_Lean_Fmt_fmtGuardCmd__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardCmd___regBuiltin_Lean_Fmt_fmtGuardCmd__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardCmd___regBuiltin_Lean_Fmt_fmtGuardCmd__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardCmd___regBuiltin_Lean_Fmt_fmtGuardCmd__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardCmd___regBuiltin_Lean_Fmt_fmtGuardCmd__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardCmd___regBuiltin_Lean_Fmt_fmtGuardCmd__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardCmd___regBuiltin_Lean_Fmt_fmtGuardCmd__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(21, 203, 210, 129, 27, 14, 244, 75)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardCmd___regBuiltin_Lean_Fmt_fmtGuardCmd__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardCmd___regBuiltin_Lean_Fmt_fmtGuardCmd__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardCmd___regBuiltin_Lean_Fmt_fmtGuardCmd__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardCmd___regBuiltin_Lean_Fmt_fmtGuardCmd__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardColon(lean_object* v_stx_1_, lean_object* v_a_2_, lean_object* v_a_3_){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; 
v___x_4_ = lean_unsigned_to_nat(0u);
v___x_5_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_1_, v___x_4_, v_a_3_);
if (lean_ptr_tag(v___x_5_) == 0)
{
lean_object* v_a_6_; lean_object* v_a_7_; lean_object* v___x_8_; 
v_a_6_ = lean_ctor_get(v___x_5_, 0);
lean_inc(v_a_6_);
v_a_7_ = lean_ctor_get(v___x_5_, 1);
lean_inc(v_a_7_);
lean_dec_ref_known(v___x_5_, 2);
v___x_8_ = l_Lean_Fmt_fmt(v_a_6_, v_a_2_, v_a_7_);
return v___x_8_;
}
else
{
lean_object* v_a_9_; lean_object* v_a_10_; lean_object* v___x_12_; uint8_t v_isShared_13_; uint8_t v_isSharedCheck_17_; 
v_a_9_ = lean_ctor_get(v___x_5_, 0);
v_a_10_ = lean_ctor_get(v___x_5_, 1);
v_isSharedCheck_17_ = !lean_is_exclusive(v___x_5_);
if (v_isSharedCheck_17_ == 0)
{
v___x_12_ = v___x_5_;
v_isShared_13_ = v_isSharedCheck_17_;
goto v_resetjp_11_;
}
else
{
lean_inc(v_a_10_);
lean_inc(v_a_9_);
lean_dec(v___x_5_);
v___x_12_ = lean_box(0);
v_isShared_13_ = v_isSharedCheck_17_;
goto v_resetjp_11_;
}
v_resetjp_11_:
{
lean_object* v___x_15_; 
if (v_isShared_13_ == 0)
{
v___x_15_ = v___x_12_;
goto v_reusejp_14_;
}
else
{
lean_object* v_reuseFailAlloc_16_; 
v_reuseFailAlloc_16_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_16_, 0, v_a_9_);
lean_ctor_set(v_reuseFailAlloc_16_, 1, v_a_10_);
v___x_15_ = v_reuseFailAlloc_16_;
goto v_reusejp_14_;
}
v_reusejp_14_:
{
return v___x_15_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardColon___boxed(lean_object* v_stx_18_, lean_object* v_a_19_, lean_object* v_a_20_){
_start:
{
lean_object* v_res_21_; 
v_res_21_ = l_Lean_Fmt_fmtGuardColon(v_stx_18_, v_a_19_, v_a_20_);
lean_dec_ref(v_a_19_);
lean_dec(v_stx_18_);
return v_res_21_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1(){
_start:
{
lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; 
v___x_36_ = l_Lean_Fmt_fmtAttribute;
v___x_37_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__3));
v___x_38_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__6));
v___x_39_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGuardColon___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_36_, v___x_37_, v___x_38_, v___x_39_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___boxed(lean_object* v_a_42_){
_start:
{
lean_object* v_res_43_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1();
v_res_43_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_43_, 0, _res.v0);
}
return v_res_43_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardColonEq(lean_object* v_stx_44_, lean_object* v_a_45_, lean_object* v_a_46_){
_start:
{
lean_object* v___x_47_; lean_object* v___x_48_; 
v___x_47_ = lean_unsigned_to_nat(0u);
v___x_48_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_44_, v___x_47_, v_a_46_);
if (lean_ptr_tag(v___x_48_) == 0)
{
lean_object* v_a_49_; lean_object* v_a_50_; lean_object* v___x_51_; 
v_a_49_ = lean_ctor_get(v___x_48_, 0);
lean_inc(v_a_49_);
v_a_50_ = lean_ctor_get(v___x_48_, 1);
lean_inc(v_a_50_);
lean_dec_ref_known(v___x_48_, 2);
v___x_51_ = l_Lean_Fmt_fmt(v_a_49_, v_a_45_, v_a_50_);
return v___x_51_;
}
else
{
lean_object* v_a_52_; lean_object* v_a_53_; lean_object* v___x_55_; uint8_t v_isShared_56_; uint8_t v_isSharedCheck_60_; 
v_a_52_ = lean_ctor_get(v___x_48_, 0);
v_a_53_ = lean_ctor_get(v___x_48_, 1);
v_isSharedCheck_60_ = !lean_is_exclusive(v___x_48_);
if (v_isSharedCheck_60_ == 0)
{
v___x_55_ = v___x_48_;
v_isShared_56_ = v_isSharedCheck_60_;
goto v_resetjp_54_;
}
else
{
lean_inc(v_a_53_);
lean_inc(v_a_52_);
lean_dec(v___x_48_);
v___x_55_ = lean_box(0);
v_isShared_56_ = v_isSharedCheck_60_;
goto v_resetjp_54_;
}
v_resetjp_54_:
{
lean_object* v___x_58_; 
if (v_isShared_56_ == 0)
{
v___x_58_ = v___x_55_;
goto v_reusejp_57_;
}
else
{
lean_object* v_reuseFailAlloc_59_; 
v_reuseFailAlloc_59_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_59_, 0, v_a_52_);
lean_ctor_set(v_reuseFailAlloc_59_, 1, v_a_53_);
v___x_58_ = v_reuseFailAlloc_59_;
goto v_reusejp_57_;
}
v_reusejp_57_:
{
return v___x_58_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardColonEq___boxed(lean_object* v_stx_61_, lean_object* v_a_62_, lean_object* v_a_63_){
_start:
{
lean_object* v_res_64_; 
v_res_64_ = l_Lean_Fmt_fmtGuardColonEq(v_stx_61_, v_a_62_, v_a_63_);
lean_dec_ref(v_a_62_);
lean_dec(v_stx_61_);
return v_res_64_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1(){
_start:
{
lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; 
v___x_76_ = l_Lean_Fmt_fmtAttribute;
v___x_77_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___closed__1));
v___x_78_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___closed__3));
v___x_79_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGuardColonEq___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_76_, v___x_77_, v___x_78_, v___x_79_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___boxed(lean_object* v_a_82_){
_start:
{
lean_object* v_res_83_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1();
v_res_83_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_83_, 0, _res.v0);
}
return v_res_83_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardEqual(lean_object* v_stx_84_, lean_object* v_a_85_, lean_object* v_a_86_){
_start:
{
lean_object* v___x_87_; lean_object* v___x_88_; 
v___x_87_ = lean_unsigned_to_nat(0u);
v___x_88_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_84_, v___x_87_, v_a_86_);
if (lean_ptr_tag(v___x_88_) == 0)
{
lean_object* v_a_89_; lean_object* v_a_90_; lean_object* v___x_91_; 
v_a_89_ = lean_ctor_get(v___x_88_, 0);
lean_inc(v_a_89_);
v_a_90_ = lean_ctor_get(v___x_88_, 1);
lean_inc(v_a_90_);
lean_dec_ref_known(v___x_88_, 2);
v___x_91_ = l_Lean_Fmt_fmt(v_a_89_, v_a_85_, v_a_90_);
return v___x_91_;
}
else
{
lean_object* v_a_92_; lean_object* v_a_93_; lean_object* v___x_95_; uint8_t v_isShared_96_; uint8_t v_isSharedCheck_100_; 
v_a_92_ = lean_ctor_get(v___x_88_, 0);
v_a_93_ = lean_ctor_get(v___x_88_, 1);
v_isSharedCheck_100_ = !lean_is_exclusive(v___x_88_);
if (v_isSharedCheck_100_ == 0)
{
v___x_95_ = v___x_88_;
v_isShared_96_ = v_isSharedCheck_100_;
goto v_resetjp_94_;
}
else
{
lean_inc(v_a_93_);
lean_inc(v_a_92_);
lean_dec(v___x_88_);
v___x_95_ = lean_box(0);
v_isShared_96_ = v_isSharedCheck_100_;
goto v_resetjp_94_;
}
v_resetjp_94_:
{
lean_object* v___x_98_; 
if (v_isShared_96_ == 0)
{
v___x_98_ = v___x_95_;
goto v_reusejp_97_;
}
else
{
lean_object* v_reuseFailAlloc_99_; 
v_reuseFailAlloc_99_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_99_, 0, v_a_92_);
lean_ctor_set(v_reuseFailAlloc_99_, 1, v_a_93_);
v___x_98_ = v_reuseFailAlloc_99_;
goto v_reusejp_97_;
}
v_reusejp_97_:
{
return v___x_98_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardEqual___boxed(lean_object* v_stx_101_, lean_object* v_a_102_, lean_object* v_a_103_){
_start:
{
lean_object* v_res_104_; 
v_res_104_ = l_Lean_Fmt_fmtGuardEqual(v_stx_101_, v_a_102_, v_a_103_);
lean_dec_ref(v_a_102_);
lean_dec(v_stx_101_);
return v_res_104_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1(){
_start:
{
lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; 
v___x_116_ = l_Lean_Fmt_fmtAttribute;
v___x_117_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__1));
v___x_118_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__3));
v___x_119_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGuardEqual___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_116_, v___x_117_, v___x_118_, v___x_119_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___boxed(lean_object* v_a_122_){
_start:
{
lean_object* v_res_123_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1();
v_res_123_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_123_, 0, _res.v0);
}
return v_res_123_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardExprLike(lean_object* v_guardExprTk_130_, lean_object* v_lhs_131_, lean_object* v_equal_132_, lean_object* v_rhs_133_, lean_object* v_a_134_, lean_object* v_a_135_){
_start:
{
lean_object* v___x_136_; 
v___x_136_ = l_Lean_Fmt_fmt(v_guardExprTk_130_, v_a_134_, v_a_135_);
if (lean_ptr_tag(v___x_136_) == 0)
{
lean_object* v_a_137_; lean_object* v_a_138_; lean_object* v___x_139_; 
v_a_137_ = lean_ctor_get(v___x_136_, 0);
lean_inc(v_a_137_);
v_a_138_ = lean_ctor_get(v___x_136_, 1);
lean_inc(v_a_138_);
lean_dec_ref_known(v___x_136_, 2);
v___x_139_ = l_Lean_Fmt_fmt(v_lhs_131_, v_a_134_, v_a_138_);
if (lean_ptr_tag(v___x_139_) == 0)
{
lean_object* v_a_140_; lean_object* v_a_141_; lean_object* v___x_142_; 
v_a_140_ = lean_ctor_get(v___x_139_, 0);
lean_inc(v_a_140_);
v_a_141_ = lean_ctor_get(v___x_139_, 1);
lean_inc(v_a_141_);
lean_dec_ref_known(v___x_139_, 2);
v___x_142_ = l_Lean_Fmt_fmt(v_equal_132_, v_a_134_, v_a_141_);
if (lean_ptr_tag(v___x_142_) == 0)
{
lean_object* v_a_143_; lean_object* v_a_144_; lean_object* v___x_145_; 
v_a_143_ = lean_ctor_get(v___x_142_, 0);
lean_inc(v_a_143_);
v_a_144_ = lean_ctor_get(v___x_142_, 1);
lean_inc(v_a_144_);
lean_dec_ref_known(v___x_142_, 2);
v___x_145_ = l_Lean_Fmt_fmt(v_rhs_133_, v_a_134_, v_a_144_);
if (lean_ptr_tag(v___x_145_) == 0)
{
lean_object* v_a_146_; lean_object* v_a_147_; lean_object* v___x_149_; uint8_t v_isShared_150_; uint8_t v_isSharedCheck_167_; 
v_a_146_ = lean_ctor_get(v___x_145_, 0);
v_a_147_ = lean_ctor_get(v___x_145_, 1);
v_isSharedCheck_167_ = !lean_is_exclusive(v___x_145_);
if (v_isSharedCheck_167_ == 0)
{
v___x_149_ = v___x_145_;
v_isShared_150_ = v_isSharedCheck_167_;
goto v_resetjp_148_;
}
else
{
lean_inc(v_a_147_);
lean_inc(v_a_146_);
lean_dec(v___x_145_);
v___x_149_ = lean_box(0);
v_isShared_150_ = v_isSharedCheck_167_;
goto v_resetjp_148_;
}
v_resetjp_148_:
{
lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_165_; 
v___x_151_ = lean_unsigned_to_nat(3u);
v___x_152_ = lean_mk_empty_array_with_capacity(v___x_151_);
v___x_153_ = lean_array_push(v___x_152_, v_a_140_);
v___x_154_ = lean_array_push(v___x_153_, v_a_143_);
v___x_155_ = lean_array_push(v___x_154_, v_a_146_);
v___x_156_ = ((lean_object*)(l_Lean_Fmt_fmtGuardExprLike___closed__0));
v___x_157_ = l_Lean_Fmt_Layouts_infixOperator(v___x_155_, v___x_156_);
v___x_158_ = lean_unsigned_to_nat(2u);
v___x_159_ = lean_mk_empty_array_with_capacity(v___x_158_);
v___x_160_ = lean_array_push(v___x_159_, v_a_137_);
v___x_161_ = lean_array_push(v___x_160_, v___x_157_);
v___x_162_ = ((lean_object*)(l_Lean_Fmt_fmtGuardExprLike___closed__1));
v___x_163_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_161_, v___x_162_);
if (v_isShared_150_ == 0)
{
lean_ctor_set(v___x_149_, 0, v___x_163_);
v___x_165_ = v___x_149_;
goto v_reusejp_164_;
}
else
{
lean_object* v_reuseFailAlloc_166_; 
v_reuseFailAlloc_166_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_166_, 0, v___x_163_);
lean_ctor_set(v_reuseFailAlloc_166_, 1, v_a_147_);
v___x_165_ = v_reuseFailAlloc_166_;
goto v_reusejp_164_;
}
v_reusejp_164_:
{
return v___x_165_;
}
}
}
else
{
lean_dec(v_a_143_);
lean_dec(v_a_140_);
lean_dec(v_a_137_);
return v___x_145_;
}
}
else
{
lean_dec(v_a_140_);
lean_dec(v_a_137_);
lean_dec(v_rhs_133_);
return v___x_142_;
}
}
else
{
lean_dec(v_a_137_);
lean_dec(v_rhs_133_);
lean_dec(v_equal_132_);
return v___x_139_;
}
}
else
{
lean_dec(v_rhs_133_);
lean_dec(v_equal_132_);
lean_dec(v_lhs_131_);
return v___x_136_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardExprLike___boxed(lean_object* v_guardExprTk_168_, lean_object* v_lhs_169_, lean_object* v_equal_170_, lean_object* v_rhs_171_, lean_object* v_a_172_, lean_object* v_a_173_){
_start:
{
lean_object* v_res_174_; 
v_res_174_ = l_Lean_Fmt_fmtGuardExprLike(v_guardExprTk_168_, v_lhs_169_, v_equal_170_, v_rhs_171_, v_a_172_, v_a_173_);
lean_dec_ref(v_a_172_);
return v_res_174_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardExpr(lean_object* v_x_182_, lean_object* v_a_183_, lean_object* v_a_184_){
_start:
{
lean_object* v___x_185_; uint8_t v___x_186_; 
v___x_185_ = ((lean_object*)(l_Lean_Fmt_fmtGuardExpr___closed__2));
lean_inc(v_x_182_);
v___x_186_ = l_Lean_Syntax_isOfKind(v_x_182_, v___x_185_);
if (v___x_186_ == 0)
{
lean_object* v___x_187_; lean_object* v___x_188_; 
lean_dec(v_x_182_);
v___x_187_ = l_Lean_Fmt_Error_partialFormatter;
v___x_188_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_188_, 0, v___x_187_);
lean_ctor_set(v___x_188_, 1, v_a_184_);
return v___x_188_;
}
else
{
lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; uint8_t v___x_192_; 
v___x_189_ = lean_unsigned_to_nat(2u);
v___x_190_ = l_Lean_Syntax_getArg(v_x_182_, v___x_189_);
v___x_191_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__1));
lean_inc(v___x_190_);
v___x_192_ = l_Lean_Syntax_isOfKind(v___x_190_, v___x_191_);
if (v___x_192_ == 0)
{
lean_object* v___x_193_; lean_object* v___x_194_; 
lean_dec(v___x_190_);
lean_dec(v_x_182_);
v___x_193_ = l_Lean_Fmt_Error_partialFormatter;
v___x_194_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_194_, 0, v___x_193_);
lean_ctor_set(v___x_194_, 1, v_a_184_);
return v___x_194_;
}
else
{
lean_object* v___x_195_; lean_object* v_guardExprTk_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; 
v___x_195_ = lean_unsigned_to_nat(0u);
v_guardExprTk_196_ = l_Lean_Syntax_getArg(v_x_182_, v___x_195_);
v___x_197_ = lean_unsigned_to_nat(1u);
v___x_198_ = l_Lean_Syntax_getArg(v_x_182_, v___x_197_);
v___x_199_ = lean_unsigned_to_nat(3u);
v___x_200_ = l_Lean_Syntax_getArg(v_x_182_, v___x_199_);
lean_dec(v_x_182_);
v___x_201_ = l_Lean_Fmt_fmtGuardExprLike(v_guardExprTk_196_, v___x_198_, v___x_190_, v___x_200_, v_a_183_, v_a_184_);
return v___x_201_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardExpr___boxed(lean_object* v_x_202_, lean_object* v_a_203_, lean_object* v_a_204_){
_start:
{
lean_object* v_res_205_; 
v_res_205_ = l_Lean_Fmt_fmtGuardExpr(v_x_202_, v_a_203_, v_a_204_);
lean_dec_ref(v_a_203_);
return v_res_205_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExpr___regBuiltin_Lean_Fmt_fmtGuardExpr__1(){
_start:
{
lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; 
v___x_212_ = l_Lean_Fmt_fmtAttribute;
v___x_213_ = ((lean_object*)(l_Lean_Fmt_fmtGuardExpr___closed__2));
v___x_214_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExpr___regBuiltin_Lean_Fmt_fmtGuardExpr__1___closed__1));
v___x_215_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGuardExpr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_212_, v___x_213_, v___x_214_, v___x_215_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExpr___regBuiltin_Lean_Fmt_fmtGuardExpr__1___boxed(lean_object* v_a_218_){
_start:
{
lean_object* v_res_219_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExpr___regBuiltin_Lean_Fmt_fmtGuardExpr__1();
v_res_219_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_219_, 0, _res.v0);
}
return v_res_219_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardExprConv(lean_object* v_x_226_, lean_object* v_a_227_, lean_object* v_a_228_){
_start:
{
lean_object* v___x_229_; uint8_t v___x_230_; 
v___x_229_ = ((lean_object*)(l_Lean_Fmt_fmtGuardExprConv___closed__1));
lean_inc(v_x_226_);
v___x_230_ = l_Lean_Syntax_isOfKind(v_x_226_, v___x_229_);
if (v___x_230_ == 0)
{
lean_object* v___x_231_; lean_object* v___x_232_; 
lean_dec(v_x_226_);
v___x_231_ = l_Lean_Fmt_Error_partialFormatter;
v___x_232_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_232_, 0, v___x_231_);
lean_ctor_set(v___x_232_, 1, v_a_228_);
return v___x_232_;
}
else
{
lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; uint8_t v___x_236_; 
v___x_233_ = lean_unsigned_to_nat(2u);
v___x_234_ = l_Lean_Syntax_getArg(v_x_226_, v___x_233_);
v___x_235_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__1));
lean_inc(v___x_234_);
v___x_236_ = l_Lean_Syntax_isOfKind(v___x_234_, v___x_235_);
if (v___x_236_ == 0)
{
lean_object* v___x_237_; lean_object* v___x_238_; 
lean_dec(v___x_234_);
lean_dec(v_x_226_);
v___x_237_ = l_Lean_Fmt_Error_partialFormatter;
v___x_238_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_238_, 0, v___x_237_);
lean_ctor_set(v___x_238_, 1, v_a_228_);
return v___x_238_;
}
else
{
lean_object* v___x_239_; lean_object* v_guardExprTk_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; 
v___x_239_ = lean_unsigned_to_nat(0u);
v_guardExprTk_240_ = l_Lean_Syntax_getArg(v_x_226_, v___x_239_);
v___x_241_ = lean_unsigned_to_nat(1u);
v___x_242_ = l_Lean_Syntax_getArg(v_x_226_, v___x_241_);
v___x_243_ = lean_unsigned_to_nat(3u);
v___x_244_ = l_Lean_Syntax_getArg(v_x_226_, v___x_243_);
lean_dec(v_x_226_);
v___x_245_ = l_Lean_Fmt_fmtGuardExprLike(v_guardExprTk_240_, v___x_242_, v___x_234_, v___x_244_, v_a_227_, v_a_228_);
return v___x_245_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardExprConv___boxed(lean_object* v_x_246_, lean_object* v_a_247_, lean_object* v_a_248_){
_start:
{
lean_object* v_res_249_; 
v_res_249_ = l_Lean_Fmt_fmtGuardExprConv(v_x_246_, v_a_247_, v_a_248_);
lean_dec_ref(v_a_247_);
return v_res_249_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprConv___regBuiltin_Lean_Fmt_fmtGuardExprConv__1(){
_start:
{
lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; 
v___x_256_ = l_Lean_Fmt_fmtAttribute;
v___x_257_ = ((lean_object*)(l_Lean_Fmt_fmtGuardExprConv___closed__1));
v___x_258_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprConv___regBuiltin_Lean_Fmt_fmtGuardExprConv__1___closed__1));
v___x_259_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGuardExprConv___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_256_, v___x_257_, v___x_258_, v___x_259_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprConv___regBuiltin_Lean_Fmt_fmtGuardExprConv__1___boxed(lean_object* v_a_262_){
_start:
{
lean_object* v_res_263_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprConv___regBuiltin_Lean_Fmt_fmtGuardExprConv__1();
v_res_263_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_263_, 0, _res.v0);
}
return v_res_263_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardExprCmd(lean_object* v_x_271_, lean_object* v_a_272_, lean_object* v_a_273_){
_start:
{
lean_object* v___x_274_; uint8_t v___x_275_; 
v___x_274_ = ((lean_object*)(l_Lean_Fmt_fmtGuardExprCmd___closed__2));
lean_inc(v_x_271_);
v___x_275_ = l_Lean_Syntax_isOfKind(v_x_271_, v___x_274_);
if (v___x_275_ == 0)
{
lean_object* v___x_276_; lean_object* v___x_277_; 
lean_dec(v_x_271_);
v___x_276_ = l_Lean_Fmt_Error_partialFormatter;
v___x_277_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_277_, 0, v___x_276_);
lean_ctor_set(v___x_277_, 1, v_a_273_);
return v___x_277_;
}
else
{
lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; uint8_t v___x_281_; 
v___x_278_ = lean_unsigned_to_nat(2u);
v___x_279_ = l_Lean_Syntax_getArg(v_x_271_, v___x_278_);
v___x_280_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__1));
lean_inc(v___x_279_);
v___x_281_ = l_Lean_Syntax_isOfKind(v___x_279_, v___x_280_);
if (v___x_281_ == 0)
{
lean_object* v___x_282_; lean_object* v___x_283_; 
lean_dec(v___x_279_);
lean_dec(v_x_271_);
v___x_282_ = l_Lean_Fmt_Error_partialFormatter;
v___x_283_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_283_, 0, v___x_282_);
lean_ctor_set(v___x_283_, 1, v_a_273_);
return v___x_283_;
}
else
{
lean_object* v___x_284_; lean_object* v_guardExprTk_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; 
v___x_284_ = lean_unsigned_to_nat(0u);
v_guardExprTk_285_ = l_Lean_Syntax_getArg(v_x_271_, v___x_284_);
v___x_286_ = lean_unsigned_to_nat(1u);
v___x_287_ = l_Lean_Syntax_getArg(v_x_271_, v___x_286_);
v___x_288_ = lean_unsigned_to_nat(3u);
v___x_289_ = l_Lean_Syntax_getArg(v_x_271_, v___x_288_);
lean_dec(v_x_271_);
v___x_290_ = l_Lean_Fmt_fmtGuardExprLike(v_guardExprTk_285_, v___x_287_, v___x_279_, v___x_289_, v_a_272_, v_a_273_);
return v___x_290_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardExprCmd___boxed(lean_object* v_x_291_, lean_object* v_a_292_, lean_object* v_a_293_){
_start:
{
lean_object* v_res_294_; 
v_res_294_ = l_Lean_Fmt_fmtGuardExprCmd(v_x_291_, v_a_292_, v_a_293_);
lean_dec_ref(v_a_292_);
return v_res_294_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprCmd___regBuiltin_Lean_Fmt_fmtGuardExprCmd__1(){
_start:
{
lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; 
v___x_301_ = l_Lean_Fmt_fmtAttribute;
v___x_302_ = ((lean_object*)(l_Lean_Fmt_fmtGuardExprCmd___closed__2));
v___x_303_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprCmd___regBuiltin_Lean_Fmt_fmtGuardExprCmd__1___closed__1));
v___x_304_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGuardExprCmd___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_301_, v___x_302_, v___x_303_, v___x_304_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprCmd___regBuiltin_Lean_Fmt_fmtGuardExprCmd__1___boxed(lean_object* v_a_307_){
_start:
{
lean_object* v_res_308_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprCmd___regBuiltin_Lean_Fmt_fmtGuardExprCmd__1();
v_res_308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_308_, 0, _res.v0);
}
return v_res_308_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardTargetLike(lean_object* v_guardTargetTk_309_, lean_object* v_equal_310_, lean_object* v_rhs_311_, lean_object* v_a_312_, lean_object* v_a_313_){
_start:
{
lean_object* v___x_314_; 
v___x_314_ = l_Lean_Fmt_fmt(v_guardTargetTk_309_, v_a_312_, v_a_313_);
if (lean_ptr_tag(v___x_314_) == 0)
{
lean_object* v_a_315_; lean_object* v_a_316_; lean_object* v___x_317_; 
v_a_315_ = lean_ctor_get(v___x_314_, 0);
lean_inc(v_a_315_);
v_a_316_ = lean_ctor_get(v___x_314_, 1);
lean_inc(v_a_316_);
lean_dec_ref_known(v___x_314_, 2);
v___x_317_ = l_Lean_Fmt_fmt(v_equal_310_, v_a_312_, v_a_316_);
if (lean_ptr_tag(v___x_317_) == 0)
{
lean_object* v_a_318_; lean_object* v_a_319_; lean_object* v___x_320_; 
v_a_318_ = lean_ctor_get(v___x_317_, 0);
lean_inc(v_a_318_);
v_a_319_ = lean_ctor_get(v___x_317_, 1);
lean_inc(v_a_319_);
lean_dec_ref_known(v___x_317_, 2);
v___x_320_ = l_Lean_Fmt_fmt(v_rhs_311_, v_a_312_, v_a_319_);
if (lean_ptr_tag(v___x_320_) == 0)
{
lean_object* v_a_321_; lean_object* v_a_322_; lean_object* v___x_324_; uint8_t v_isShared_325_; uint8_t v_isSharedCheck_337_; 
v_a_321_ = lean_ctor_get(v___x_320_, 0);
v_a_322_ = lean_ctor_get(v___x_320_, 1);
v_isSharedCheck_337_ = !lean_is_exclusive(v___x_320_);
if (v_isSharedCheck_337_ == 0)
{
v___x_324_ = v___x_320_;
v_isShared_325_ = v_isSharedCheck_337_;
goto v_resetjp_323_;
}
else
{
lean_inc(v_a_322_);
lean_inc(v_a_321_);
lean_dec(v___x_320_);
v___x_324_ = lean_box(0);
v_isShared_325_ = v_isSharedCheck_337_;
goto v_resetjp_323_;
}
v_resetjp_323_:
{
uint8_t v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_335_; 
v___x_326_ = 2;
v___x_327_ = l_Lean_Fmt_Layouts_prefixOperator(v_a_318_, v_a_321_, v___x_326_);
v___x_328_ = lean_unsigned_to_nat(2u);
v___x_329_ = lean_mk_empty_array_with_capacity(v___x_328_);
v___x_330_ = lean_array_push(v___x_329_, v_a_315_);
v___x_331_ = lean_array_push(v___x_330_, v___x_327_);
v___x_332_ = ((lean_object*)(l_Lean_Fmt_fmtGuardExprLike___closed__1));
v___x_333_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_331_, v___x_332_);
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 0, v___x_333_);
v___x_335_ = v___x_324_;
goto v_reusejp_334_;
}
else
{
lean_object* v_reuseFailAlloc_336_; 
v_reuseFailAlloc_336_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_336_, 0, v___x_333_);
lean_ctor_set(v_reuseFailAlloc_336_, 1, v_a_322_);
v___x_335_ = v_reuseFailAlloc_336_;
goto v_reusejp_334_;
}
v_reusejp_334_:
{
return v___x_335_;
}
}
}
else
{
lean_dec(v_a_318_);
lean_dec(v_a_315_);
return v___x_320_;
}
}
else
{
lean_dec(v_a_315_);
lean_dec(v_rhs_311_);
return v___x_317_;
}
}
else
{
lean_dec(v_rhs_311_);
lean_dec(v_equal_310_);
return v___x_314_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardTargetLike___boxed(lean_object* v_guardTargetTk_338_, lean_object* v_equal_339_, lean_object* v_rhs_340_, lean_object* v_a_341_, lean_object* v_a_342_){
_start:
{
lean_object* v_res_343_; 
v_res_343_ = l_Lean_Fmt_fmtGuardTargetLike(v_guardTargetTk_338_, v_equal_339_, v_rhs_340_, v_a_341_, v_a_342_);
lean_dec_ref(v_a_341_);
return v_res_343_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardTarget(lean_object* v_x_350_, lean_object* v_a_351_, lean_object* v_a_352_){
_start:
{
lean_object* v___x_353_; uint8_t v___x_354_; 
v___x_353_ = ((lean_object*)(l_Lean_Fmt_fmtGuardTarget___closed__1));
lean_inc(v_x_350_);
v___x_354_ = l_Lean_Syntax_isOfKind(v_x_350_, v___x_353_);
if (v___x_354_ == 0)
{
lean_object* v___x_355_; lean_object* v___x_356_; 
lean_dec(v_x_350_);
v___x_355_ = l_Lean_Fmt_Error_partialFormatter;
v___x_356_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_356_, 0, v___x_355_);
lean_ctor_set(v___x_356_, 1, v_a_352_);
return v___x_356_;
}
else
{
lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; uint8_t v___x_360_; 
v___x_357_ = lean_unsigned_to_nat(1u);
v___x_358_ = l_Lean_Syntax_getArg(v_x_350_, v___x_357_);
v___x_359_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__1));
lean_inc(v___x_358_);
v___x_360_ = l_Lean_Syntax_isOfKind(v___x_358_, v___x_359_);
if (v___x_360_ == 0)
{
lean_object* v___x_361_; lean_object* v___x_362_; 
lean_dec(v___x_358_);
lean_dec(v_x_350_);
v___x_361_ = l_Lean_Fmt_Error_partialFormatter;
v___x_362_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_362_, 0, v___x_361_);
lean_ctor_set(v___x_362_, 1, v_a_352_);
return v___x_362_;
}
else
{
lean_object* v___x_363_; lean_object* v_guardTargetTk_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; 
v___x_363_ = lean_unsigned_to_nat(0u);
v_guardTargetTk_364_ = l_Lean_Syntax_getArg(v_x_350_, v___x_363_);
v___x_365_ = lean_unsigned_to_nat(2u);
v___x_366_ = l_Lean_Syntax_getArg(v_x_350_, v___x_365_);
lean_dec(v_x_350_);
v___x_367_ = l_Lean_Fmt_fmtGuardTargetLike(v_guardTargetTk_364_, v___x_358_, v___x_366_, v_a_351_, v_a_352_);
return v___x_367_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardTarget___boxed(lean_object* v_x_368_, lean_object* v_a_369_, lean_object* v_a_370_){
_start:
{
lean_object* v_res_371_; 
v_res_371_ = l_Lean_Fmt_fmtGuardTarget(v_x_368_, v_a_369_, v_a_370_);
lean_dec_ref(v_a_369_);
return v_res_371_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTarget___regBuiltin_Lean_Fmt_fmtGuardTarget__1(){
_start:
{
lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; 
v___x_378_ = l_Lean_Fmt_fmtAttribute;
v___x_379_ = ((lean_object*)(l_Lean_Fmt_fmtGuardTarget___closed__1));
v___x_380_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTarget___regBuiltin_Lean_Fmt_fmtGuardTarget__1___closed__1));
v___x_381_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGuardTarget___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_378_, v___x_379_, v___x_380_, v___x_381_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTarget___regBuiltin_Lean_Fmt_fmtGuardTarget__1___boxed(lean_object* v_a_384_){
_start:
{
lean_object* v_res_385_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTarget___regBuiltin_Lean_Fmt_fmtGuardTarget__1();
v_res_385_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_385_, 0, _res.v0);
}
return v_res_385_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardTargetConv(lean_object* v_x_392_, lean_object* v_a_393_, lean_object* v_a_394_){
_start:
{
lean_object* v___x_395_; uint8_t v___x_396_; 
v___x_395_ = ((lean_object*)(l_Lean_Fmt_fmtGuardTargetConv___closed__1));
lean_inc(v_x_392_);
v___x_396_ = l_Lean_Syntax_isOfKind(v_x_392_, v___x_395_);
if (v___x_396_ == 0)
{
lean_object* v___x_397_; lean_object* v___x_398_; 
lean_dec(v_x_392_);
v___x_397_ = l_Lean_Fmt_Error_partialFormatter;
v___x_398_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_398_, 0, v___x_397_);
lean_ctor_set(v___x_398_, 1, v_a_394_);
return v___x_398_;
}
else
{
lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; uint8_t v___x_402_; 
v___x_399_ = lean_unsigned_to_nat(1u);
v___x_400_ = l_Lean_Syntax_getArg(v_x_392_, v___x_399_);
v___x_401_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___closed__1));
lean_inc(v___x_400_);
v___x_402_ = l_Lean_Syntax_isOfKind(v___x_400_, v___x_401_);
if (v___x_402_ == 0)
{
lean_object* v___x_403_; lean_object* v___x_404_; 
lean_dec(v___x_400_);
lean_dec(v_x_392_);
v___x_403_ = l_Lean_Fmt_Error_partialFormatter;
v___x_404_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_404_, 0, v___x_403_);
lean_ctor_set(v___x_404_, 1, v_a_394_);
return v___x_404_;
}
else
{
lean_object* v___x_405_; lean_object* v_guardTargetTk_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; 
v___x_405_ = lean_unsigned_to_nat(0u);
v_guardTargetTk_406_ = l_Lean_Syntax_getArg(v_x_392_, v___x_405_);
v___x_407_ = lean_unsigned_to_nat(2u);
v___x_408_ = l_Lean_Syntax_getArg(v_x_392_, v___x_407_);
lean_dec(v_x_392_);
v___x_409_ = l_Lean_Fmt_fmtGuardTargetLike(v_guardTargetTk_406_, v___x_400_, v___x_408_, v_a_393_, v_a_394_);
return v___x_409_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardTargetConv___boxed(lean_object* v_x_410_, lean_object* v_a_411_, lean_object* v_a_412_){
_start:
{
lean_object* v_res_413_; 
v_res_413_ = l_Lean_Fmt_fmtGuardTargetConv(v_x_410_, v_a_411_, v_a_412_);
lean_dec_ref(v_a_411_);
return v_res_413_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTargetConv___regBuiltin_Lean_Fmt_fmtGuardTargetConv__1(){
_start:
{
lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; 
v___x_420_ = l_Lean_Fmt_fmtAttribute;
v___x_421_ = ((lean_object*)(l_Lean_Fmt_fmtGuardTargetConv___closed__1));
v___x_422_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTargetConv___regBuiltin_Lean_Fmt_fmtGuardTargetConv__1___closed__1));
v___x_423_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGuardTargetConv___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_420_, v___x_421_, v___x_422_, v___x_423_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTargetConv___regBuiltin_Lean_Fmt_fmtGuardTargetConv__1___boxed(lean_object* v_a_426_){
_start:
{
lean_object* v_res_427_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTargetConv___regBuiltin_Lean_Fmt_fmtGuardTargetConv__1();
v_res_427_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_427_, 0, _res.v0);
}
return v_res_427_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardHypLike(lean_object* v_guardHypTk_431_, lean_object* v_hyp_432_, lean_object* v_colon_x3f_433_, lean_object* v_type_x3f_434_, lean_object* v_colonEq_x3f_435_, lean_object* v_value_x3f_436_, lean_object* v_a_437_, lean_object* v_a_438_){
_start:
{
lean_object* v___x_439_; 
v___x_439_ = l_Lean_Fmt_fmt(v_guardHypTk_431_, v_a_437_, v_a_438_);
if (lean_ptr_tag(v___x_439_) == 0)
{
lean_object* v_a_440_; lean_object* v_a_441_; lean_object* v___x_442_; 
v_a_440_ = lean_ctor_get(v___x_439_, 0);
lean_inc(v_a_440_);
v_a_441_ = lean_ctor_get(v___x_439_, 1);
lean_inc(v_a_441_);
lean_dec_ref_known(v___x_439_, 2);
v___x_442_ = l_Lean_Fmt_fmt(v_hyp_432_, v_a_437_, v_a_441_);
if (lean_ptr_tag(v___x_442_) == 0)
{
lean_object* v_a_443_; lean_object* v_a_444_; lean_object* v___x_445_; 
v_a_443_ = lean_ctor_get(v___x_442_, 0);
lean_inc(v_a_443_);
v_a_444_ = lean_ctor_get(v___x_442_, 1);
lean_inc(v_a_444_);
lean_dec_ref_known(v___x_442_, 2);
v___x_445_ = l_Lean_Fmt_fmt_x3f(v_colon_x3f_433_, v_a_437_, v_a_444_);
if (lean_ptr_tag(v___x_445_) == 0)
{
lean_object* v_a_446_; lean_object* v_a_447_; lean_object* v___x_448_; 
v_a_446_ = lean_ctor_get(v___x_445_, 0);
lean_inc(v_a_446_);
v_a_447_ = lean_ctor_get(v___x_445_, 1);
lean_inc(v_a_447_);
lean_dec_ref_known(v___x_445_, 2);
v___x_448_ = l_Lean_Fmt_fmt_x3f(v_type_x3f_434_, v_a_437_, v_a_447_);
if (lean_ptr_tag(v___x_448_) == 0)
{
lean_object* v_a_449_; lean_object* v_a_450_; lean_object* v___x_451_; 
v_a_449_ = lean_ctor_get(v___x_448_, 0);
lean_inc(v_a_449_);
v_a_450_ = lean_ctor_get(v___x_448_, 1);
lean_inc(v_a_450_);
lean_dec_ref_known(v___x_448_, 2);
v___x_451_ = l_Lean_Fmt_fmt_x3f(v_colonEq_x3f_435_, v_a_437_, v_a_450_);
if (lean_ptr_tag(v___x_451_) == 0)
{
lean_object* v_a_452_; lean_object* v_a_453_; lean_object* v___x_454_; 
v_a_452_ = lean_ctor_get(v___x_451_, 0);
lean_inc(v_a_452_);
v_a_453_ = lean_ctor_get(v___x_451_, 1);
lean_inc(v_a_453_);
lean_dec_ref_known(v___x_451_, 2);
v___x_454_ = l_Lean_Fmt_fmt_x3f(v_value_x3f_436_, v_a_437_, v_a_453_);
if (lean_ptr_tag(v___x_454_) == 0)
{
lean_object* v_a_455_; lean_object* v_a_456_; lean_object* v___x_458_; uint8_t v_isShared_459_; uint8_t v_isSharedCheck_478_; 
v_a_455_ = lean_ctor_get(v___x_454_, 0);
v_a_456_ = lean_ctor_get(v___x_454_, 1);
v_isSharedCheck_478_ = !lean_is_exclusive(v___x_454_);
if (v_isSharedCheck_478_ == 0)
{
v___x_458_ = v___x_454_;
v_isShared_459_ = v_isSharedCheck_478_;
goto v_resetjp_457_;
}
else
{
lean_inc(v_a_456_);
lean_inc(v_a_455_);
lean_dec(v___x_454_);
v___x_458_ = lean_box(0);
v_isShared_459_ = v_isSharedCheck_478_;
goto v_resetjp_457_;
}
v_resetjp_457_:
{
lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_476_; 
v___x_460_ = ((lean_object*)(l_Lean_Fmt_fmtGuardHypLike___closed__0));
v___x_461_ = l_Lean_Fmt_Layouts_typeAscription(v_a_443_, v_a_446_, v_a_449_, v___x_460_);
v___x_462_ = lean_unsigned_to_nat(3u);
v___x_463_ = lean_mk_empty_array_with_capacity(v___x_462_);
v___x_464_ = lean_array_push(v___x_463_, v___x_461_);
v___x_465_ = lean_array_push(v___x_464_, v_a_452_);
v___x_466_ = lean_array_push(v___x_465_, v_a_455_);
v___x_467_ = ((lean_object*)(l_Lean_Fmt_fmtGuardExprLike___closed__0));
v___x_468_ = l_Lean_Fmt_Layouts_infixOperator(v___x_466_, v___x_467_);
v___x_469_ = lean_unsigned_to_nat(2u);
v___x_470_ = lean_mk_empty_array_with_capacity(v___x_469_);
v___x_471_ = lean_array_push(v___x_470_, v_a_440_);
v___x_472_ = lean_array_push(v___x_471_, v___x_468_);
v___x_473_ = ((lean_object*)(l_Lean_Fmt_fmtGuardExprLike___closed__1));
v___x_474_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_472_, v___x_473_);
if (v_isShared_459_ == 0)
{
lean_ctor_set(v___x_458_, 0, v___x_474_);
v___x_476_ = v___x_458_;
goto v_reusejp_475_;
}
else
{
lean_object* v_reuseFailAlloc_477_; 
v_reuseFailAlloc_477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_477_, 0, v___x_474_);
lean_ctor_set(v_reuseFailAlloc_477_, 1, v_a_456_);
v___x_476_ = v_reuseFailAlloc_477_;
goto v_reusejp_475_;
}
v_reusejp_475_:
{
return v___x_476_;
}
}
}
else
{
lean_dec(v_a_452_);
lean_dec(v_a_449_);
lean_dec(v_a_446_);
lean_dec(v_a_443_);
lean_dec(v_a_440_);
return v___x_454_;
}
}
else
{
lean_dec(v_a_449_);
lean_dec(v_a_446_);
lean_dec(v_a_443_);
lean_dec(v_a_440_);
lean_dec(v_value_x3f_436_);
return v___x_451_;
}
}
else
{
lean_dec(v_a_446_);
lean_dec(v_a_443_);
lean_dec(v_a_440_);
lean_dec(v_value_x3f_436_);
lean_dec(v_colonEq_x3f_435_);
return v___x_448_;
}
}
else
{
lean_dec(v_a_443_);
lean_dec(v_a_440_);
lean_dec(v_value_x3f_436_);
lean_dec(v_colonEq_x3f_435_);
lean_dec(v_type_x3f_434_);
return v___x_445_;
}
}
else
{
lean_dec(v_a_440_);
lean_dec(v_value_x3f_436_);
lean_dec(v_colonEq_x3f_435_);
lean_dec(v_type_x3f_434_);
lean_dec(v_colon_x3f_433_);
return v___x_442_;
}
}
else
{
lean_dec(v_value_x3f_436_);
lean_dec(v_colonEq_x3f_435_);
lean_dec(v_type_x3f_434_);
lean_dec(v_colon_x3f_433_);
lean_dec(v_hyp_432_);
return v___x_439_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardHypLike___boxed(lean_object* v_guardHypTk_479_, lean_object* v_hyp_480_, lean_object* v_colon_x3f_481_, lean_object* v_type_x3f_482_, lean_object* v_colonEq_x3f_483_, lean_object* v_value_x3f_484_, lean_object* v_a_485_, lean_object* v_a_486_){
_start:
{
lean_object* v_res_487_; 
v_res_487_ = l_Lean_Fmt_fmtGuardHypLike(v_guardHypTk_479_, v_hyp_480_, v_colon_x3f_481_, v_type_x3f_482_, v_colonEq_x3f_483_, v_value_x3f_484_, v_a_485_, v_a_486_);
lean_dec_ref(v_a_485_);
return v_res_487_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardHyp(lean_object* v_x_494_, lean_object* v_a_495_, lean_object* v_a_496_){
_start:
{
lean_object* v___x_497_; uint8_t v___x_498_; 
v___x_497_ = ((lean_object*)(l_Lean_Fmt_fmtGuardHyp___closed__1));
lean_inc(v_x_494_);
v___x_498_ = l_Lean_Syntax_isOfKind(v_x_494_, v___x_497_);
if (v___x_498_ == 0)
{
lean_object* v___x_499_; lean_object* v___x_500_; 
lean_dec(v_x_494_);
v___x_499_ = l_Lean_Fmt_Error_partialFormatter;
v___x_500_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_500_, 0, v___x_499_);
lean_ctor_set(v___x_500_, 1, v_a_496_);
return v___x_500_;
}
else
{
lean_object* v___x_501_; lean_object* v_guardHypTk_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___y_506_; lean_object* v___y_507_; lean_object* v___y_508_; lean_object* v___y_509_; lean_object* v___y_510_; lean_object* v___y_511_; lean_object* v___y_524_; lean_object* v___y_525_; lean_object* v___y_526_; lean_object* v___y_527_; lean_object* v___y_528_; lean_object* v___y_529_; lean_object* v___y_540_; lean_object* v___y_541_; lean_object* v___y_542_; lean_object* v___y_543_; lean_object* v___y_544_; lean_object* v___y_545_; lean_object* v___y_556_; lean_object* v___y_557_; lean_object* v_colonEq_x3f_558_; lean_object* v_value_x3f_559_; lean_object* v___y_560_; lean_object* v___y_561_; lean_object* v___x_571_; lean_object* v_colon_x3f_573_; lean_object* v_type_x3f_574_; lean_object* v___y_575_; lean_object* v___y_576_; lean_object* v___x_592_; uint8_t v___x_593_; 
v___x_501_ = lean_unsigned_to_nat(0u);
v_guardHypTk_502_ = l_Lean_Syntax_getArg(v_x_494_, v___x_501_);
v___x_503_ = lean_unsigned_to_nat(1u);
v___x_504_ = l_Lean_Syntax_getArg(v_x_494_, v___x_503_);
v___x_571_ = lean_unsigned_to_nat(2u);
v___x_592_ = l_Lean_Syntax_getArg(v_x_494_, v___x_571_);
v___x_593_ = l_Lean_Syntax_isNone(v___x_592_);
if (v___x_593_ == 0)
{
uint8_t v___x_594_; 
lean_inc(v___x_592_);
v___x_594_ = l_Lean_Syntax_matchesNull(v___x_592_, v___x_571_);
if (v___x_594_ == 0)
{
lean_object* v___x_595_; lean_object* v___x_596_; 
lean_dec(v___x_592_);
lean_dec(v___x_504_);
lean_dec(v_guardHypTk_502_);
lean_dec(v_x_494_);
v___x_595_ = l_Lean_Fmt_Error_partialFormatter;
v___x_596_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_596_, 0, v___x_595_);
lean_ctor_set(v___x_596_, 1, v_a_496_);
return v___x_596_;
}
else
{
lean_object* v_colon_x3f_597_; lean_object* v___x_598_; uint8_t v___x_599_; 
v_colon_x3f_597_ = l_Lean_Syntax_getArg(v___x_592_, v___x_501_);
v___x_598_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__3));
lean_inc(v_colon_x3f_597_);
v___x_599_ = l_Lean_Syntax_isOfKind(v_colon_x3f_597_, v___x_598_);
if (v___x_599_ == 0)
{
lean_object* v___x_600_; lean_object* v___x_601_; 
lean_dec(v_colon_x3f_597_);
lean_dec(v___x_592_);
lean_dec(v___x_504_);
lean_dec(v_guardHypTk_502_);
lean_dec(v_x_494_);
v___x_600_ = l_Lean_Fmt_Error_partialFormatter;
v___x_601_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_601_, 0, v___x_600_);
lean_ctor_set(v___x_601_, 1, v_a_496_);
return v___x_601_;
}
else
{
lean_object* v_type_x3f_602_; lean_object* v___x_603_; lean_object* v___x_604_; 
v_type_x3f_602_ = l_Lean_Syntax_getArg(v___x_592_, v___x_503_);
lean_dec(v___x_592_);
v___x_603_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_603_, 0, v_colon_x3f_597_);
v___x_604_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_604_, 0, v_type_x3f_602_);
v_colon_x3f_573_ = v___x_603_;
v_type_x3f_574_ = v___x_604_;
v___y_575_ = v_a_495_;
v___y_576_ = v_a_496_;
goto v___jp_572_;
}
}
}
else
{
lean_object* v___x_605_; 
lean_dec(v___x_592_);
v___x_605_ = lean_box(0);
v_colon_x3f_573_ = v___x_605_;
v_type_x3f_574_ = v___x_605_;
v___y_575_ = v_a_495_;
v___y_576_ = v_a_496_;
goto v___jp_572_;
}
v___jp_505_:
{
if (!lean_is_scalar(v___y_510_))
{
lean_object* v_val_514_; lean_object* v___x_516_; uint8_t v_isShared_517_; uint8_t v_isSharedCheck_522_; 
v_val_514_ = lean_ctor_get(v___y_510_, 0);
v_isSharedCheck_522_ = !lean_is_exclusive(v___y_510_);
if (v_isSharedCheck_522_ == 0)
{
v___x_516_ = v___y_510_;
v_isShared_517_ = v_isSharedCheck_522_;
goto v_resetjp_515_;
}
else
{
lean_inc(v_val_514_);
lean_dec(v___y_510_);
v___x_516_ = lean_box(0);
v_isShared_517_ = v_isSharedCheck_522_;
goto v_resetjp_515_;
}
v_resetjp_515_:
{
lean_object* v___x_519_; 
if (v_isShared_517_ == 0)
{
v___x_519_ = v___x_516_;
goto v_reusejp_518_;
}
else
{
lean_object* v_reuseFailAlloc_521_; 
v_reuseFailAlloc_521_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_521_, 0, v_val_514_);
v___x_519_ = v_reuseFailAlloc_521_;
goto v_reusejp_518_;
}
v_reusejp_518_:
{
lean_object* v___x_520_; 
v___x_520_ = l_Lean_Fmt_fmtGuardHypLike(v_guardHypTk_502_, v___x_504_, v___y_508_, v___y_509_, v___y_511_, v___x_519_, v___y_506_, v___y_507_);
return v___x_520_;
}
}
}
else
{
lean_object* v___x_512_; lean_object* v___x_513_; 
v___x_512_ = lean_box(0);
v___x_513_ = l_Lean_Fmt_fmtGuardHypLike(v_guardHypTk_502_, v___x_504_, v___y_508_, v___y_509_, v___y_511_, v___x_512_, v___y_506_, v___y_507_);
return v___x_513_;
}
}
v___jp_523_:
{
if (!lean_is_scalar(v___y_526_))
{
lean_object* v_val_531_; lean_object* v___x_533_; uint8_t v_isShared_534_; uint8_t v_isSharedCheck_538_; 
v_val_531_ = lean_ctor_get(v___y_526_, 0);
v_isSharedCheck_538_ = !lean_is_exclusive(v___y_526_);
if (v_isSharedCheck_538_ == 0)
{
v___x_533_ = v___y_526_;
v_isShared_534_ = v_isSharedCheck_538_;
goto v_resetjp_532_;
}
else
{
lean_inc(v_val_531_);
lean_dec(v___y_526_);
v___x_533_ = lean_box(0);
v_isShared_534_ = v_isSharedCheck_538_;
goto v_resetjp_532_;
}
v_resetjp_532_:
{
lean_object* v___x_536_; 
if (v_isShared_534_ == 0)
{
v___x_536_ = v___x_533_;
goto v_reusejp_535_;
}
else
{
lean_object* v_reuseFailAlloc_537_; 
v_reuseFailAlloc_537_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_537_, 0, v_val_531_);
v___x_536_ = v_reuseFailAlloc_537_;
goto v_reusejp_535_;
}
v_reusejp_535_:
{
v___y_506_ = v___y_524_;
v___y_507_ = v___y_525_;
v___y_508_ = v___y_527_;
v___y_509_ = v___y_529_;
v___y_510_ = v___y_528_;
v___y_511_ = v___x_536_;
goto v___jp_505_;
}
}
}
else
{
lean_object* v___x_530_; 
v___x_530_ = lean_box(0);
v___y_506_ = v___y_524_;
v___y_507_ = v___y_525_;
v___y_508_ = v___y_527_;
v___y_509_ = v___y_529_;
v___y_510_ = v___y_528_;
v___y_511_ = v___x_530_;
goto v___jp_505_;
}
}
v___jp_539_:
{
if (!lean_is_scalar(v___y_544_))
{
lean_object* v_val_547_; lean_object* v___x_549_; uint8_t v_isShared_550_; uint8_t v_isSharedCheck_554_; 
v_val_547_ = lean_ctor_get(v___y_544_, 0);
v_isSharedCheck_554_ = !lean_is_exclusive(v___y_544_);
if (v_isSharedCheck_554_ == 0)
{
v___x_549_ = v___y_544_;
v_isShared_550_ = v_isSharedCheck_554_;
goto v_resetjp_548_;
}
else
{
lean_inc(v_val_547_);
lean_dec(v___y_544_);
v___x_549_ = lean_box(0);
v_isShared_550_ = v_isSharedCheck_554_;
goto v_resetjp_548_;
}
v_resetjp_548_:
{
lean_object* v___x_552_; 
if (v_isShared_550_ == 0)
{
v___x_552_ = v___x_549_;
goto v_reusejp_551_;
}
else
{
lean_object* v_reuseFailAlloc_553_; 
v_reuseFailAlloc_553_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_553_, 0, v_val_547_);
v___x_552_ = v_reuseFailAlloc_553_;
goto v_reusejp_551_;
}
v_reusejp_551_:
{
v___y_524_ = v___y_540_;
v___y_525_ = v___y_541_;
v___y_526_ = v___y_542_;
v___y_527_ = v___y_545_;
v___y_528_ = v___y_543_;
v___y_529_ = v___x_552_;
goto v___jp_523_;
}
}
}
else
{
lean_object* v___x_546_; 
v___x_546_ = lean_box(0);
v___y_524_ = v___y_540_;
v___y_525_ = v___y_541_;
v___y_526_ = v___y_542_;
v___y_527_ = v___y_545_;
v___y_528_ = v___y_543_;
v___y_529_ = v___x_546_;
goto v___jp_523_;
}
}
v___jp_555_:
{
if (!lean_is_scalar(v___y_556_))
{
lean_object* v_val_563_; lean_object* v___x_565_; uint8_t v_isShared_566_; uint8_t v_isSharedCheck_570_; 
v_val_563_ = lean_ctor_get(v___y_556_, 0);
v_isSharedCheck_570_ = !lean_is_exclusive(v___y_556_);
if (v_isSharedCheck_570_ == 0)
{
v___x_565_ = v___y_556_;
v_isShared_566_ = v_isSharedCheck_570_;
goto v_resetjp_564_;
}
else
{
lean_inc(v_val_563_);
lean_dec(v___y_556_);
v___x_565_ = lean_box(0);
v_isShared_566_ = v_isSharedCheck_570_;
goto v_resetjp_564_;
}
v_resetjp_564_:
{
lean_object* v___x_568_; 
if (v_isShared_566_ == 0)
{
v___x_568_ = v___x_565_;
goto v_reusejp_567_;
}
else
{
lean_object* v_reuseFailAlloc_569_; 
v_reuseFailAlloc_569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_569_, 0, v_val_563_);
v___x_568_ = v_reuseFailAlloc_569_;
goto v_reusejp_567_;
}
v_reusejp_567_:
{
v___y_540_ = v___y_560_;
v___y_541_ = v___y_561_;
v___y_542_ = v_colonEq_x3f_558_;
v___y_543_ = v_value_x3f_559_;
v___y_544_ = v___y_557_;
v___y_545_ = v___x_568_;
goto v___jp_539_;
}
}
}
else
{
lean_object* v___x_562_; 
v___x_562_ = lean_box(0);
v___y_540_ = v___y_560_;
v___y_541_ = v___y_561_;
v___y_542_ = v_colonEq_x3f_558_;
v___y_543_ = v_value_x3f_559_;
v___y_544_ = v___y_557_;
v___y_545_ = v___x_562_;
goto v___jp_539_;
}
}
v___jp_572_:
{
lean_object* v___x_577_; lean_object* v___x_578_; uint8_t v___x_579_; 
v___x_577_ = lean_unsigned_to_nat(3u);
v___x_578_ = l_Lean_Syntax_getArg(v_x_494_, v___x_577_);
lean_dec(v_x_494_);
v___x_579_ = l_Lean_Syntax_isNone(v___x_578_);
if (v___x_579_ == 0)
{
uint8_t v___x_580_; 
lean_inc(v___x_578_);
v___x_580_ = l_Lean_Syntax_matchesNull(v___x_578_, v___x_571_);
if (v___x_580_ == 0)
{
lean_object* v___x_581_; lean_object* v___x_582_; 
lean_dec(v___x_578_);
lean_dec(v_type_x3f_574_);
lean_dec(v_colon_x3f_573_);
lean_dec(v___x_504_);
lean_dec(v_guardHypTk_502_);
v___x_581_ = l_Lean_Fmt_Error_partialFormatter;
v___x_582_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_582_, 0, v___x_581_);
lean_ctor_set(v___x_582_, 1, v___y_576_);
return v___x_582_;
}
else
{
lean_object* v_colonEq_x3f_583_; lean_object* v___x_584_; uint8_t v___x_585_; 
v_colonEq_x3f_583_ = l_Lean_Syntax_getArg(v___x_578_, v___x_501_);
v___x_584_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___closed__1));
lean_inc(v_colonEq_x3f_583_);
v___x_585_ = l_Lean_Syntax_isOfKind(v_colonEq_x3f_583_, v___x_584_);
if (v___x_585_ == 0)
{
lean_object* v___x_586_; lean_object* v___x_587_; 
lean_dec(v_colonEq_x3f_583_);
lean_dec(v___x_578_);
lean_dec(v_type_x3f_574_);
lean_dec(v_colon_x3f_573_);
lean_dec(v___x_504_);
lean_dec(v_guardHypTk_502_);
v___x_586_ = l_Lean_Fmt_Error_partialFormatter;
v___x_587_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_587_, 0, v___x_586_);
lean_ctor_set(v___x_587_, 1, v___y_576_);
return v___x_587_;
}
else
{
lean_object* v_value_x3f_588_; lean_object* v___x_589_; lean_object* v___x_590_; 
v_value_x3f_588_ = l_Lean_Syntax_getArg(v___x_578_, v___x_503_);
lean_dec(v___x_578_);
v___x_589_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_589_, 0, v_colonEq_x3f_583_);
v___x_590_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_590_, 0, v_value_x3f_588_);
v___y_556_ = v_colon_x3f_573_;
v___y_557_ = v_type_x3f_574_;
v_colonEq_x3f_558_ = v___x_589_;
v_value_x3f_559_ = v___x_590_;
v___y_560_ = v___y_575_;
v___y_561_ = v___y_576_;
goto v___jp_555_;
}
}
}
else
{
lean_object* v___x_591_; 
lean_dec(v___x_578_);
v___x_591_ = lean_box(0);
v___y_556_ = v_colon_x3f_573_;
v___y_557_ = v_type_x3f_574_;
v_colonEq_x3f_558_ = v___x_591_;
v_value_x3f_559_ = v___x_591_;
v___y_560_ = v___y_575_;
v___y_561_ = v___y_576_;
goto v___jp_555_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardHyp___boxed(lean_object* v_x_606_, lean_object* v_a_607_, lean_object* v_a_608_){
_start:
{
lean_object* v_res_609_; 
v_res_609_ = l_Lean_Fmt_fmtGuardHyp(v_x_606_, v_a_607_, v_a_608_);
lean_dec_ref(v_a_607_);
return v_res_609_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHyp___regBuiltin_Lean_Fmt_fmtGuardHyp__1(){
_start:
{
lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; 
v___x_616_ = l_Lean_Fmt_fmtAttribute;
v___x_617_ = ((lean_object*)(l_Lean_Fmt_fmtGuardHyp___closed__1));
v___x_618_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHyp___regBuiltin_Lean_Fmt_fmtGuardHyp__1___closed__1));
v___x_619_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGuardHyp___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_616_, v___x_617_, v___x_618_, v___x_619_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHyp___regBuiltin_Lean_Fmt_fmtGuardHyp__1___boxed(lean_object* v_a_622_){
_start:
{
lean_object* v_res_623_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHyp___regBuiltin_Lean_Fmt_fmtGuardHyp__1();
v_res_623_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_623_, 0, _res.v0);
}
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardHypConv(lean_object* v_x_630_, lean_object* v_a_631_, lean_object* v_a_632_){
_start:
{
lean_object* v___x_633_; uint8_t v___x_634_; 
v___x_633_ = ((lean_object*)(l_Lean_Fmt_fmtGuardHypConv___closed__1));
lean_inc(v_x_630_);
v___x_634_ = l_Lean_Syntax_isOfKind(v_x_630_, v___x_633_);
if (v___x_634_ == 0)
{
lean_object* v___x_635_; lean_object* v___x_636_; 
lean_dec(v_x_630_);
v___x_635_ = l_Lean_Fmt_Error_partialFormatter;
v___x_636_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_636_, 0, v___x_635_);
lean_ctor_set(v___x_636_, 1, v_a_632_);
return v___x_636_;
}
else
{
lean_object* v___x_637_; lean_object* v_guardHypTk_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___y_642_; lean_object* v___y_643_; lean_object* v___y_644_; lean_object* v___y_645_; lean_object* v___y_646_; lean_object* v___y_647_; lean_object* v___y_660_; lean_object* v___y_661_; lean_object* v___y_662_; lean_object* v___y_663_; lean_object* v___y_664_; lean_object* v___y_665_; lean_object* v___y_676_; lean_object* v___y_677_; lean_object* v___y_678_; lean_object* v___y_679_; lean_object* v___y_680_; lean_object* v___y_681_; lean_object* v___y_692_; lean_object* v___y_693_; lean_object* v_colonEq_x3f_694_; lean_object* v_value_x3f_695_; lean_object* v___y_696_; lean_object* v___y_697_; lean_object* v___x_707_; lean_object* v_colon_x3f_709_; lean_object* v_type_x3f_710_; lean_object* v___y_711_; lean_object* v___y_712_; lean_object* v___x_728_; uint8_t v___x_729_; 
v___x_637_ = lean_unsigned_to_nat(0u);
v_guardHypTk_638_ = l_Lean_Syntax_getArg(v_x_630_, v___x_637_);
v___x_639_ = lean_unsigned_to_nat(1u);
v___x_640_ = l_Lean_Syntax_getArg(v_x_630_, v___x_639_);
v___x_707_ = lean_unsigned_to_nat(2u);
v___x_728_ = l_Lean_Syntax_getArg(v_x_630_, v___x_707_);
v___x_729_ = l_Lean_Syntax_isNone(v___x_728_);
if (v___x_729_ == 0)
{
uint8_t v___x_730_; 
lean_inc(v___x_728_);
v___x_730_ = l_Lean_Syntax_matchesNull(v___x_728_, v___x_707_);
if (v___x_730_ == 0)
{
lean_object* v___x_731_; lean_object* v___x_732_; 
lean_dec(v___x_728_);
lean_dec(v___x_640_);
lean_dec(v_guardHypTk_638_);
lean_dec(v_x_630_);
v___x_731_ = l_Lean_Fmt_Error_partialFormatter;
v___x_732_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_732_, 0, v___x_731_);
lean_ctor_set(v___x_732_, 1, v_a_632_);
return v___x_732_;
}
else
{
lean_object* v_colon_x3f_733_; lean_object* v___x_734_; uint8_t v___x_735_; 
v_colon_x3f_733_ = l_Lean_Syntax_getArg(v___x_728_, v___x_637_);
v___x_734_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___closed__3));
lean_inc(v_colon_x3f_733_);
v___x_735_ = l_Lean_Syntax_isOfKind(v_colon_x3f_733_, v___x_734_);
if (v___x_735_ == 0)
{
lean_object* v___x_736_; lean_object* v___x_737_; 
lean_dec(v_colon_x3f_733_);
lean_dec(v___x_728_);
lean_dec(v___x_640_);
lean_dec(v_guardHypTk_638_);
lean_dec(v_x_630_);
v___x_736_ = l_Lean_Fmt_Error_partialFormatter;
v___x_737_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_737_, 0, v___x_736_);
lean_ctor_set(v___x_737_, 1, v_a_632_);
return v___x_737_;
}
else
{
lean_object* v_type_x3f_738_; lean_object* v___x_739_; lean_object* v___x_740_; 
v_type_x3f_738_ = l_Lean_Syntax_getArg(v___x_728_, v___x_639_);
lean_dec(v___x_728_);
v___x_739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_739_, 0, v_colon_x3f_733_);
v___x_740_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_740_, 0, v_type_x3f_738_);
v_colon_x3f_709_ = v___x_739_;
v_type_x3f_710_ = v___x_740_;
v___y_711_ = v_a_631_;
v___y_712_ = v_a_632_;
goto v___jp_708_;
}
}
}
else
{
lean_object* v___x_741_; 
lean_dec(v___x_728_);
v___x_741_ = lean_box(0);
v_colon_x3f_709_ = v___x_741_;
v_type_x3f_710_ = v___x_741_;
v___y_711_ = v_a_631_;
v___y_712_ = v_a_632_;
goto v___jp_708_;
}
v___jp_641_:
{
if (!lean_is_scalar(v___y_642_))
{
lean_object* v_val_650_; lean_object* v___x_652_; uint8_t v_isShared_653_; uint8_t v_isSharedCheck_658_; 
v_val_650_ = lean_ctor_get(v___y_642_, 0);
v_isSharedCheck_658_ = !lean_is_exclusive(v___y_642_);
if (v_isSharedCheck_658_ == 0)
{
v___x_652_ = v___y_642_;
v_isShared_653_ = v_isSharedCheck_658_;
goto v_resetjp_651_;
}
else
{
lean_inc(v_val_650_);
lean_dec(v___y_642_);
v___x_652_ = lean_box(0);
v_isShared_653_ = v_isSharedCheck_658_;
goto v_resetjp_651_;
}
v_resetjp_651_:
{
lean_object* v___x_655_; 
if (v_isShared_653_ == 0)
{
v___x_655_ = v___x_652_;
goto v_reusejp_654_;
}
else
{
lean_object* v_reuseFailAlloc_657_; 
v_reuseFailAlloc_657_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_657_, 0, v_val_650_);
v___x_655_ = v_reuseFailAlloc_657_;
goto v_reusejp_654_;
}
v_reusejp_654_:
{
lean_object* v___x_656_; 
v___x_656_ = l_Lean_Fmt_fmtGuardHypLike(v_guardHypTk_638_, v___x_640_, v___y_646_, v___y_645_, v___y_647_, v___x_655_, v___y_643_, v___y_644_);
return v___x_656_;
}
}
}
else
{
lean_object* v___x_648_; lean_object* v___x_649_; 
v___x_648_ = lean_box(0);
v___x_649_ = l_Lean_Fmt_fmtGuardHypLike(v_guardHypTk_638_, v___x_640_, v___y_646_, v___y_645_, v___y_647_, v___x_648_, v___y_643_, v___y_644_);
return v___x_649_;
}
}
v___jp_659_:
{
if (!lean_is_scalar(v___y_661_))
{
lean_object* v_val_667_; lean_object* v___x_669_; uint8_t v_isShared_670_; uint8_t v_isSharedCheck_674_; 
v_val_667_ = lean_ctor_get(v___y_661_, 0);
v_isSharedCheck_674_ = !lean_is_exclusive(v___y_661_);
if (v_isSharedCheck_674_ == 0)
{
v___x_669_ = v___y_661_;
v_isShared_670_ = v_isSharedCheck_674_;
goto v_resetjp_668_;
}
else
{
lean_inc(v_val_667_);
lean_dec(v___y_661_);
v___x_669_ = lean_box(0);
v_isShared_670_ = v_isSharedCheck_674_;
goto v_resetjp_668_;
}
v_resetjp_668_:
{
lean_object* v___x_672_; 
if (v_isShared_670_ == 0)
{
v___x_672_ = v___x_669_;
goto v_reusejp_671_;
}
else
{
lean_object* v_reuseFailAlloc_673_; 
v_reuseFailAlloc_673_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_673_, 0, v_val_667_);
v___x_672_ = v_reuseFailAlloc_673_;
goto v_reusejp_671_;
}
v_reusejp_671_:
{
v___y_642_ = v___y_660_;
v___y_643_ = v___y_662_;
v___y_644_ = v___y_664_;
v___y_645_ = v___y_665_;
v___y_646_ = v___y_663_;
v___y_647_ = v___x_672_;
goto v___jp_641_;
}
}
}
else
{
lean_object* v___x_666_; 
v___x_666_ = lean_box(0);
v___y_642_ = v___y_660_;
v___y_643_ = v___y_662_;
v___y_644_ = v___y_664_;
v___y_645_ = v___y_665_;
v___y_646_ = v___y_663_;
v___y_647_ = v___x_666_;
goto v___jp_641_;
}
}
v___jp_675_:
{
if (!lean_is_scalar(v___y_678_))
{
lean_object* v_val_683_; lean_object* v___x_685_; uint8_t v_isShared_686_; uint8_t v_isSharedCheck_690_; 
v_val_683_ = lean_ctor_get(v___y_678_, 0);
v_isSharedCheck_690_ = !lean_is_exclusive(v___y_678_);
if (v_isSharedCheck_690_ == 0)
{
v___x_685_ = v___y_678_;
v_isShared_686_ = v_isSharedCheck_690_;
goto v_resetjp_684_;
}
else
{
lean_inc(v_val_683_);
lean_dec(v___y_678_);
v___x_685_ = lean_box(0);
v_isShared_686_ = v_isSharedCheck_690_;
goto v_resetjp_684_;
}
v_resetjp_684_:
{
lean_object* v___x_688_; 
if (v_isShared_686_ == 0)
{
v___x_688_ = v___x_685_;
goto v_reusejp_687_;
}
else
{
lean_object* v_reuseFailAlloc_689_; 
v_reuseFailAlloc_689_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_689_, 0, v_val_683_);
v___x_688_ = v_reuseFailAlloc_689_;
goto v_reusejp_687_;
}
v_reusejp_687_:
{
v___y_660_ = v___y_676_;
v___y_661_ = v___y_677_;
v___y_662_ = v___y_679_;
v___y_663_ = v___y_681_;
v___y_664_ = v___y_680_;
v___y_665_ = v___x_688_;
goto v___jp_659_;
}
}
}
else
{
lean_object* v___x_682_; 
v___x_682_ = lean_box(0);
v___y_660_ = v___y_676_;
v___y_661_ = v___y_677_;
v___y_662_ = v___y_679_;
v___y_663_ = v___y_681_;
v___y_664_ = v___y_680_;
v___y_665_ = v___x_682_;
goto v___jp_659_;
}
}
v___jp_691_:
{
if (!lean_is_scalar(v___y_693_))
{
lean_object* v_val_699_; lean_object* v___x_701_; uint8_t v_isShared_702_; uint8_t v_isSharedCheck_706_; 
v_val_699_ = lean_ctor_get(v___y_693_, 0);
v_isSharedCheck_706_ = !lean_is_exclusive(v___y_693_);
if (v_isSharedCheck_706_ == 0)
{
v___x_701_ = v___y_693_;
v_isShared_702_ = v_isSharedCheck_706_;
goto v_resetjp_700_;
}
else
{
lean_inc(v_val_699_);
lean_dec(v___y_693_);
v___x_701_ = lean_box(0);
v_isShared_702_ = v_isSharedCheck_706_;
goto v_resetjp_700_;
}
v_resetjp_700_:
{
lean_object* v___x_704_; 
if (v_isShared_702_ == 0)
{
v___x_704_ = v___x_701_;
goto v_reusejp_703_;
}
else
{
lean_object* v_reuseFailAlloc_705_; 
v_reuseFailAlloc_705_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_705_, 0, v_val_699_);
v___x_704_ = v_reuseFailAlloc_705_;
goto v_reusejp_703_;
}
v_reusejp_703_:
{
v___y_676_ = v_value_x3f_695_;
v___y_677_ = v_colonEq_x3f_694_;
v___y_678_ = v___y_692_;
v___y_679_ = v___y_696_;
v___y_680_ = v___y_697_;
v___y_681_ = v___x_704_;
goto v___jp_675_;
}
}
}
else
{
lean_object* v___x_698_; 
v___x_698_ = lean_box(0);
v___y_676_ = v_value_x3f_695_;
v___y_677_ = v_colonEq_x3f_694_;
v___y_678_ = v___y_692_;
v___y_679_ = v___y_696_;
v___y_680_ = v___y_697_;
v___y_681_ = v___x_698_;
goto v___jp_675_;
}
}
v___jp_708_:
{
lean_object* v___x_713_; lean_object* v___x_714_; uint8_t v___x_715_; 
v___x_713_ = lean_unsigned_to_nat(3u);
v___x_714_ = l_Lean_Syntax_getArg(v_x_630_, v___x_713_);
lean_dec(v_x_630_);
v___x_715_ = l_Lean_Syntax_isNone(v___x_714_);
if (v___x_715_ == 0)
{
uint8_t v___x_716_; 
lean_inc(v___x_714_);
v___x_716_ = l_Lean_Syntax_matchesNull(v___x_714_, v___x_707_);
if (v___x_716_ == 0)
{
lean_object* v___x_717_; lean_object* v___x_718_; 
lean_dec(v___x_714_);
lean_dec(v_type_x3f_710_);
lean_dec(v_colon_x3f_709_);
lean_dec(v___x_640_);
lean_dec(v_guardHypTk_638_);
v___x_717_ = l_Lean_Fmt_Error_partialFormatter;
v___x_718_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_718_, 0, v___x_717_);
lean_ctor_set(v___x_718_, 1, v___y_712_);
return v___x_718_;
}
else
{
lean_object* v_colonEq_x3f_719_; lean_object* v___x_720_; uint8_t v___x_721_; 
v_colonEq_x3f_719_ = l_Lean_Syntax_getArg(v___x_714_, v___x_637_);
v___x_720_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___closed__1));
lean_inc(v_colonEq_x3f_719_);
v___x_721_ = l_Lean_Syntax_isOfKind(v_colonEq_x3f_719_, v___x_720_);
if (v___x_721_ == 0)
{
lean_object* v___x_722_; lean_object* v___x_723_; 
lean_dec(v_colonEq_x3f_719_);
lean_dec(v___x_714_);
lean_dec(v_type_x3f_710_);
lean_dec(v_colon_x3f_709_);
lean_dec(v___x_640_);
lean_dec(v_guardHypTk_638_);
v___x_722_ = l_Lean_Fmt_Error_partialFormatter;
v___x_723_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_723_, 0, v___x_722_);
lean_ctor_set(v___x_723_, 1, v___y_712_);
return v___x_723_;
}
else
{
lean_object* v_value_x3f_724_; lean_object* v___x_725_; lean_object* v___x_726_; 
v_value_x3f_724_ = l_Lean_Syntax_getArg(v___x_714_, v___x_639_);
lean_dec(v___x_714_);
v___x_725_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_725_, 0, v_colonEq_x3f_719_);
v___x_726_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_726_, 0, v_value_x3f_724_);
v___y_692_ = v_type_x3f_710_;
v___y_693_ = v_colon_x3f_709_;
v_colonEq_x3f_694_ = v___x_725_;
v_value_x3f_695_ = v___x_726_;
v___y_696_ = v___y_711_;
v___y_697_ = v___y_712_;
goto v___jp_691_;
}
}
}
else
{
lean_object* v___x_727_; 
lean_dec(v___x_714_);
v___x_727_ = lean_box(0);
v___y_692_ = v_type_x3f_710_;
v___y_693_ = v_colon_x3f_709_;
v_colonEq_x3f_694_ = v___x_727_;
v_value_x3f_695_ = v___x_727_;
v___y_696_ = v___y_711_;
v___y_697_ = v___y_712_;
goto v___jp_691_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardHypConv___boxed(lean_object* v_x_742_, lean_object* v_a_743_, lean_object* v_a_744_){
_start:
{
lean_object* v_res_745_; 
v_res_745_ = l_Lean_Fmt_fmtGuardHypConv(v_x_742_, v_a_743_, v_a_744_);
lean_dec_ref(v_a_743_);
return v_res_745_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHypConv___regBuiltin_Lean_Fmt_fmtGuardHypConv__1(){
_start:
{
lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; 
v___x_752_ = l_Lean_Fmt_fmtAttribute;
v___x_753_ = ((lean_object*)(l_Lean_Fmt_fmtGuardHypConv___closed__1));
v___x_754_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHypConv___regBuiltin_Lean_Fmt_fmtGuardHypConv__1___closed__1));
v___x_755_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGuardHypConv___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_752_, v___x_753_, v___x_754_, v___x_755_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHypConv___regBuiltin_Lean_Fmt_fmtGuardHypConv__1___boxed(lean_object* v_a_758_){
_start:
{
lean_object* v_res_759_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHypConv___regBuiltin_Lean_Fmt_fmtGuardHypConv__1();
v_res_759_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_759_, 0, _res.v0);
}
return v_res_759_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardCmd(lean_object* v_x_766_, lean_object* v_a_767_, lean_object* v_a_768_){
_start:
{
lean_object* v___x_769_; uint8_t v___x_770_; 
v___x_769_ = ((lean_object*)(l_Lean_Fmt_fmtGuardCmd___closed__1));
lean_inc(v_x_766_);
v___x_770_ = l_Lean_Syntax_isOfKind(v_x_766_, v___x_769_);
if (v___x_770_ == 0)
{
lean_object* v___x_771_; lean_object* v___x_772_; 
lean_dec(v_x_766_);
v___x_771_ = l_Lean_Fmt_Error_partialFormatter;
v___x_772_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_772_, 0, v___x_771_);
lean_ctor_set(v___x_772_, 1, v_a_768_);
return v___x_772_;
}
else
{
lean_object* v___x_773_; lean_object* v_guardTk_774_; lean_object* v___x_775_; 
v___x_773_ = lean_unsigned_to_nat(0u);
v_guardTk_774_ = l_Lean_Syntax_getArg(v_x_766_, v___x_773_);
v___x_775_ = l_Lean_Fmt_fmt(v_guardTk_774_, v_a_767_, v_a_768_);
if (lean_ptr_tag(v___x_775_) == 0)
{
lean_object* v_a_776_; lean_object* v_a_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; 
v_a_776_ = lean_ctor_get(v___x_775_, 0);
lean_inc(v_a_776_);
v_a_777_ = lean_ctor_get(v___x_775_, 1);
lean_inc(v_a_777_);
lean_dec_ref_known(v___x_775_, 2);
v___x_778_ = lean_unsigned_to_nat(1u);
v___x_779_ = l_Lean_Syntax_getArg(v_x_766_, v___x_778_);
lean_dec(v_x_766_);
v___x_780_ = l_Lean_Fmt_fmt(v___x_779_, v_a_767_, v_a_777_);
if (lean_ptr_tag(v___x_780_) == 0)
{
lean_object* v_a_781_; lean_object* v_a_782_; lean_object* v___x_784_; uint8_t v_isShared_785_; uint8_t v_isSharedCheck_796_; 
v_a_781_ = lean_ctor_get(v___x_780_, 0);
v_a_782_ = lean_ctor_get(v___x_780_, 1);
v_isSharedCheck_796_ = !lean_is_exclusive(v___x_780_);
if (v_isSharedCheck_796_ == 0)
{
v___x_784_ = v___x_780_;
v_isShared_785_ = v_isSharedCheck_796_;
goto v_resetjp_783_;
}
else
{
lean_inc(v_a_782_);
lean_inc(v_a_781_);
lean_dec(v___x_780_);
v___x_784_ = lean_box(0);
v_isShared_785_ = v_isSharedCheck_796_;
goto v_resetjp_783_;
}
v_resetjp_783_:
{
lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; uint8_t v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_794_; 
v___x_786_ = lean_unsigned_to_nat(2u);
v___x_787_ = lean_mk_empty_array_with_capacity(v___x_786_);
v___x_788_ = lean_array_push(v___x_787_, v_a_776_);
v___x_789_ = lean_array_push(v___x_788_, v_a_781_);
v___x_790_ = 0;
v___x_791_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_791_, 0, v___x_770_);
lean_ctor_set_uint8(v___x_791_, 1, v___x_790_);
lean_ctor_set_uint8(v___x_791_, 2, v___x_790_);
lean_ctor_set_uint8(v___x_791_, 3, v___x_790_);
v___x_792_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_789_, v___x_791_);
if (v_isShared_785_ == 0)
{
lean_ctor_set(v___x_784_, 0, v___x_792_);
v___x_794_ = v___x_784_;
goto v_reusejp_793_;
}
else
{
lean_object* v_reuseFailAlloc_795_; 
v_reuseFailAlloc_795_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_795_, 0, v___x_792_);
lean_ctor_set(v_reuseFailAlloc_795_, 1, v_a_782_);
v___x_794_ = v_reuseFailAlloc_795_;
goto v_reusejp_793_;
}
v_reusejp_793_:
{
return v___x_794_;
}
}
}
else
{
lean_dec(v_a_776_);
return v___x_780_;
}
}
else
{
lean_dec(v_x_766_);
return v___x_775_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGuardCmd___boxed(lean_object* v_x_797_, lean_object* v_a_798_, lean_object* v_a_799_){
_start:
{
lean_object* v_res_800_; 
v_res_800_ = l_Lean_Fmt_fmtGuardCmd(v_x_797_, v_a_798_, v_a_799_);
lean_dec_ref(v_a_798_);
return v_res_800_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardCmd___regBuiltin_Lean_Fmt_fmtGuardCmd__1(){
_start:
{
lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; 
v___x_807_ = l_Lean_Fmt_fmtAttribute;
v___x_808_ = ((lean_object*)(l_Lean_Fmt_fmtGuardCmd___closed__1));
v___x_809_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardCmd___regBuiltin_Lean_Fmt_fmtGuardCmd__1___closed__1));
v___x_810_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGuardCmd___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_807_, v___x_808_, v___x_809_, v___x_810_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardCmd___regBuiltin_Lean_Fmt_fmtGuardCmd__1___boxed(lean_object* v_a_813_){
_start:
{
lean_object* v_res_814_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardCmd___regBuiltin_Lean_Fmt_fmtGuardCmd__1();
v_res_814_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_814_, 0, _res.v0);
}
return v_res_814_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Init_Guard(uint8_t builtin) {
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
res = l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColon___regBuiltin_Lean_Fmt_fmtGuardColon__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardColonEq___regBuiltin_Lean_Fmt_fmtGuardColonEq__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardEqual___regBuiltin_Lean_Fmt_fmtGuardEqual__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExpr___regBuiltin_Lean_Fmt_fmtGuardExpr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprConv___regBuiltin_Lean_Fmt_fmtGuardExprConv__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardExprCmd___regBuiltin_Lean_Fmt_fmtGuardExprCmd__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTarget___regBuiltin_Lean_Fmt_fmtGuardTarget__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardTargetConv___regBuiltin_Lean_Fmt_fmtGuardTargetConv__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHyp___regBuiltin_Lean_Fmt_fmtGuardHyp__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardHypConv___regBuiltin_Lean_Fmt_fmtGuardHypConv__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Guard_0__Lean_Fmt_fmtGuardCmd___regBuiltin_Lean_Fmt_fmtGuardCmd__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_Guard(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Init_Guard(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_Guard(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Init_Guard(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Init_Guard(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Guard(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Init_Guard(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Init_Guard(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Init_Guard(builtin);
}
#ifdef __cplusplus
}
#endif
